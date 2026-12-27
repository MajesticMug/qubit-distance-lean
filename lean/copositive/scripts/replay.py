#!/usr/bin/env python3
"""Record an official Lean checker replay for the complete Copositive library.

The artifact build and the checker replay are separate operations. This
runner expects the project to have been built already, derives the local
source closure from Lean's own --src-deps output, checks that every library
source belongs to that closure, and then invokes the official
leanchecker --fresh command once on the package root. LeanChecker's fresh mode
is transitive, so the root invocation replays every module in the closure into
an empty environment.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from datetime import datetime, timezone
from typing import Any, Iterable


PACKAGE_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_ROOT = PACKAGE_ROOT / "evidence"
REPLAY_ROOT = EVIDENCE_ROOT / "replay"
ROOT_SOURCE = "Copositive.lean"
ROOT_MODULE = "Copositive"
SCRIPT_REL = Path(__file__).resolve().relative_to(PACKAGE_ROOT).as_posix()
CONFIG_REL = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    SCRIPT_REL,
)

EXIT_OK = 0
EXIT_FAILURE = 1
EXIT_INVALIDATED = 3


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds").replace(
        "+00:00", "Z"
    )


def package_relative(path: Path) -> str:
    return path.resolve().relative_to(PACKAGE_ROOT.resolve()).as_posix()


def relative_if_inside(path: Path, root: Path) -> Path | None:
    try:
        return path.resolve().relative_to(root.resolve())
    except ValueError:
        return None


def write_json(path: Path, value: Any) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        json.dump(value, handle, indent=2, sort_keys=True, ensure_ascii=False)
        handle.write("\n")


def decode(data: bytes) -> str:
    return data.decode("utf-8", errors="replace")


def find_git_root() -> Path | None:
    current = PACKAGE_ROOT.resolve()
    for candidate in (current, *current.parents):
        if (candidate / ".git").exists():
            return candidate
    return None


def git_value(arguments: list[str]) -> tuple[int, str, str]:
    git_root = find_git_root()
    if git_root is None:
        return 0, "", "Git repository unavailable; base identity omitted"
    completed = subprocess.run(
        ["git", *arguments],
        cwd=git_root,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    return completed.returncode, decode(completed.stdout).strip(), decode(completed.stderr)


def git_blob(data: bytes) -> str:
    completed = subprocess.run(
        ["git", "hash-object", "--stdin"],
        cwd=PACKAGE_ROOT,
        input=data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if completed.returncode != 0:
        raise RuntimeError(
            "git hash-object failed: " + decode(completed.stderr).strip()
        )
    return decode(completed.stdout).strip()


def identity_for_paths(package_paths: Iterable[str]) -> dict[str, Any]:
    identities: dict[str, Any] = {}
    for package_path in sorted(set(package_paths)):
        path = PACKAGE_ROOT / Path(package_path)
        try:
            data = path.read_bytes()
        except OSError as error:
            identities[package_path] = {
                "exists": False,
                "error": f"{type(error).__name__}: {error}",
            }
            continue
        try:
            blob = git_blob(data)
            identities[package_path] = {"exists": True, "git_blob": blob}
        except RuntimeError as error:
            identities[package_path] = {
                "exists": True,
                "error": str(error),
            }
    return identities


def identity_problems(identity: dict[str, Any]) -> list[str]:
    return sorted(
        path
        for path, entry in identity.items()
        if not entry.get("exists", False) or "git_blob" not in entry
    )


def source_paths() -> list[str]:
    """Return the package's library source set in stable package-relative form."""

    paths = {ROOT_SOURCE}
    source_directory = PACKAGE_ROOT / "Copositive"
    if source_directory.is_dir():
        for path in source_directory.rglob("*.lean"):
            if path.is_file() and relative_if_inside(path, PACKAGE_ROOT) is not None:
                paths.add(package_relative(path))
    return sorted(paths)


def source_identity_paths(sources: Iterable[str]) -> list[str]:
    paths = set(sources)
    paths.update(CONFIG_REL)
    return sorted(paths)


def module_name(source: str) -> str:
    return ".".join(Path(source).with_suffix("").parts)


def artifact_path(source: str) -> Path:
    return PACKAGE_ROOT / ".lake" / "build" / "lib" / "lean" / Path(source).with_suffix(
        ".olean"
    )


def run_logged(
    argv: list[str],
    stdout_path: Path,
    stderr_path: Path,
    env: dict[str, str] | None = None,
) -> dict[str, Any]:
    started = utc_now()
    start_clock = datetime.now(timezone.utc)
    try:
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            completed = subprocess.run(
                argv,
                cwd=PACKAGE_ROOT,
                stdout=stdout,
                stderr=stderr,
                env=env,
                check=False,
            )
        returncode = completed.returncode
    except OSError as error:
        with stderr_path.open("ab") as stderr:
            stderr.write(
                f"{type(error).__name__}: {error}\n".encode("utf-8", errors="replace")
            )
        returncode = 127
    finished = utc_now()
    duration = (datetime.now(timezone.utc) - start_clock).total_seconds()
    return {
        "argv": argv,
        "returncode": returncode,
        "started_utc": started,
        "finished_utc": finished,
        "duration_seconds": duration,
        "stdout_log": stdout_path.name,
        "stderr_log": stderr_path.name,
    }


def parse_source_lines(stdout: str) -> list[str]:
    return sorted(
        {
            line.strip()
            for line in stdout.splitlines()
            if line.strip().lower().endswith(".lean")
        }
    )


def classify_reported_source(line: str) -> tuple[str, str]:
    """Classify a Lean source report without recursing into dependencies."""

    candidate = Path(line)
    if not candidate.is_absolute():
        candidate = PACKAGE_ROOT / candidate
    relative = relative_if_inside(candidate, PACKAGE_ROOT)
    if relative is not None and relative.suffix.lower() == ".lean":
        package_path = relative.as_posix()
        if package_path == ROOT_SOURCE or relative.parts[0] == "Copositive":
            return "project", package_path
        return "dependency", package_path
    return "dependency", line.strip()


def local_source_from_reported(line: str) -> str | None:
    kind, package_path = classify_reported_source(line)
    return package_path if kind == "project" else None


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest().upper()


def allocate_output_directory() -> Path:
    EVIDENCE_ROOT.mkdir(exist_ok=True)
    REPLAY_ROOT.mkdir(exist_ok=True)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    for suffix in range(1000):
        name = stamp if suffix == 0 else f"{stamp}-{suffix:03d}"
        candidate = REPLAY_ROOT / name
        try:
            candidate.mkdir()
            return candidate
        except FileExistsError:
            continue
    raise RuntimeError("could not allocate a unique replay directory")


def command_log_name(prefix: str, index: int, stream: str) -> Path:
    return Path(f"{prefix}-{index:03d}.{stream}.log")


def checker_environment() -> tuple[dict[str, str], str, str]:
    """Copy the caller environment and apply the bounded checker default."""

    environment = os.environ.copy()
    if "LEAN_NUM_THREADS" in environment:
        return environment, environment["LEAN_NUM_THREADS"], "caller"
    environment["LEAN_NUM_THREADS"] = "2"
    return environment, "2", "default"


def main() -> int:
    output_directory = allocate_output_directory()
    output_relative = package_relative(output_directory)
    failures: list[str] = []
    checker_env, checker_threads, checker_threads_source = checker_environment()
    result: dict[str, Any] = {
        "schema": "copositive-lean/replay-v1",
        "status": "RUNNING",
        "started_utc": utc_now(),
        "run_directory": output_relative,
        "package_root": ".",
        "checker_target": ROOT_MODULE,
        "fresh_semantics": (
            "leanchecker --fresh replays the target module's transitive "
            "import environment into an empty environment"
        ),
        "artifact_build_is_separate": True,
        "source_scope": [ROOT_SOURCE, "Copositive/**/*.lean"],
        "checker_environment": {
            "LEAN_NUM_THREADS": checker_threads,
            "source": checker_threads_source,
        },
    }
    # Persist a crash-visible launch record before any tool or dependency work.
    write_json(output_directory / "result.json", result)

    sources_before = source_paths()
    identity_paths_before = source_identity_paths(sources_before)
    result["project_sources_before"] = sources_before
    result["source_identity_before"] = identity_for_paths(identity_paths_before)
    initial_identity_problems = identity_problems(result["source_identity_before"])
    if initial_identity_problems:
        failures.append(
            "missing or unidentified inputs before replay: "
            + ", ".join(initial_identity_problems)
        )

    git_root = find_git_root()
    if git_root is None:
        commit_code = tree_code = None
        commit = tree = ""
        result["git_base_before"] = None
        result["git_status_before"] = {
            "available": False,
            "reason": "no Git worktree contains the standalone package",
        }
    else:
        commit_code, commit, commit_error = git_value(["rev-parse", "HEAD"])
        tree_code, tree, tree_error = git_value(["rev-parse", "HEAD^{tree}"])
        result["git_base_before"] = {
            "head": commit if commit_code == 0 else None,
            "tree": tree if tree_code == 0 else None,
            "errors": [error for error in (commit_error, tree_error) if error.strip()],
        }
        package_git_path = PACKAGE_ROOT.resolve().relative_to(git_root.resolve()).as_posix()
        status_code, status_text, status_error = git_value(
            [
                "status",
                "--short",
                "--untracked-files=all",
                "--",
                package_git_path,
            ]
        )
        result["git_status_before"] = {
            "available": True,
            "returncode": status_code,
            "text": status_text,
            "stderr": status_error,
        }

    tool_commands: list[dict[str, Any]] = []
    command_specs = [
        ("lake-version", ["lake", "--version"]),
        ("lean-version", ["lake", "env", "lean", "--version"]),
        ("lean-prefix", ["lake", "env", "lean", "--print-prefix"]),
    ]
    for index, (label, argv) in enumerate(command_specs):
        tool_commands.append(
            {
                "label": label,
                **run_logged(
                    argv,
                    output_directory / command_log_name("tool", index, "stdout"),
                    output_directory / command_log_name("tool", index, "stderr"),
                ),
            }
        )
    for tool_command in tool_commands:
        if tool_command["returncode"] != 0:
            failures.append(
                f"{tool_command['label']} failed with code "
                + str(tool_command["returncode"])
            )
    result["tool_commands"] = tool_commands

    prefix_output = (
        output_directory / command_log_name("tool", 2, "stdout")
    ).read_bytes()
    prefix_lines = [line.strip() for line in decode(prefix_output).splitlines() if line.strip()]
    prefix_text = prefix_lines[-1] if prefix_lines else ""
    prefix_path = Path(prefix_text) if prefix_text else None
    if prefix_path is not None and not prefix_path.is_absolute():
        prefix_path = PACKAGE_ROOT / prefix_path
    checker_candidates: list[Path] = []
    if prefix_path is not None:
        checker_candidates.extend(
            [
                prefix_path / "bin" / "leanchecker.exe",
                prefix_path / "bin" / "leanchecker",
            ]
        )
    checker_path = next((path for path in checker_candidates if path.is_file()), None)
    tool_identity: dict[str, Any] = {
        "lean_toolchain_file": (PACKAGE_ROOT / "lean-toolchain").read_text(
            encoding="utf-8"
        ).strip()
        if (PACKAGE_ROOT / "lean-toolchain").is_file()
        else None,
        "lean_prefix": str(prefix_path) if prefix_path is not None else None,
        "checker_candidates": [str(path) for path in checker_candidates],
        "checker_binary": str(checker_path.resolve()) if checker_path else None,
    }
    if checker_path is not None:
        tool_identity["checker_binary_size"] = checker_path.stat().st_size
        tool_identity["checker_binary_sha256"] = sha256_file(checker_path)
    else:
        failures.append("could not locate leanchecker below Lean's reported prefix")
    result["tool_identity"] = tool_identity
    manifest_path = PACKAGE_ROOT / "lake-manifest.json"
    if manifest_path.is_file():
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            result["manifest_packages"] = [
                {
                    "name": package.get("name"),
                    "rev": package.get("rev"),
                }
                for package in manifest.get("packages", [])
            ]
        except (OSError, json.JSONDecodeError) as error:
            failures.append(f"could not read lake-manifest.json: {error}")
            result["manifest_packages"] = None
    else:
        failures.append("lake-manifest.json is missing")
        result["manifest_packages"] = None

    closure: set[str] = {ROOT_SOURCE}
    pending: set[str] = {ROOT_SOURCE}
    dependency_queries: list[dict[str, Any]] = []
    while pending:
        source = min(pending)
        pending.remove(source)
        index = len(dependency_queries)
        query = run_logged(
            ["lake", "env", "lean", "--src-deps", source],
            output_directory / command_log_name("dependency", index, "stdout"),
            output_directory / command_log_name("dependency", index, "stderr"),
        )
        stdout = (
            output_directory / query["stdout_log"]
        ).read_bytes()
        reported = parse_source_lines(decode(stdout))
        classified = [classify_reported_source(line) for line in reported]
        local_sources = sorted(
            {
                local_source
                for line in reported
                if (local_source := local_source_from_reported(line)) is not None
            }
        )
        dependency_sources = sorted(
            {
                package_path
                for kind, package_path in classified
                if kind == "dependency"
            }
        )
        query["source"] = source
        query["module"] = module_name(source)
        query["reported_source_lines"] = reported
        query["local_project_sources"] = local_sources
        query["dependency_sources"] = dependency_sources
        dependency_queries.append(query)
        if query["returncode"] != 0:
            failures.append(
                f"--src-deps failed for {source} with code {query['returncode']}"
            )
        for local_source in local_sources:
            if local_source not in closure:
                closure.add(local_source)
                pending.add(local_source)

    closure_sources = sorted(closure)
    expected_sources = sources_before
    unimported = sorted(set(expected_sources) - closure)
    unexpected = sorted(set(closure) - set(expected_sources))
    if unimported:
        failures.append(
            "library sources outside Copositive.lean import closure: "
            + ", ".join(unimported)
        )
    if unexpected:
        failures.append(
            "closure contains sources outside the declared library source set: "
            + ", ".join(unexpected)
        )
    result["dependency_queries"] = dependency_queries
    result["import_closure"] = closure_sources
    result["import_closure_modules"] = [module_name(source) for source in closure_sources]
    result["coverage"] = {
        "expected_source_count": len(expected_sources),
        "closure_source_count": len(closure_sources),
        "unimported_sources": unimported,
        "unexpected_sources": unexpected,
        "complete": not unimported and not unexpected and not any(
            query["returncode"] != 0 for query in dependency_queries
        ),
    }

    artifact_sources = sorted(set(expected_sources) | set(closure_sources))
    artifacts = []
    for source in artifact_sources:
        path = artifact_path(source)
        artifacts.append(
            {
                "source": source,
                "module": module_name(source),
                "artifact": package_relative(path),
                "exists": path.is_file(),
            }
        )
    missing_artifacts = [item["source"] for item in artifacts if not item["exists"]]
    if missing_artifacts:
        failures.append("missing built oleans: " + ", ".join(missing_artifacts))
    result["artifacts"] = artifacts
    result["missing_artifacts"] = missing_artifacts

    # Make the running record available before the potentially long checker call.
    result["status"] = "RUNNING_CHECKER"
    write_json(output_directory / "result.json", result)

    root_artifact_exists = artifact_path(ROOT_SOURCE).is_file()
    if checker_path is not None and root_artifact_exists:
        checker = run_logged(
            ["lake", "env", "leanchecker", "--fresh", ROOT_MODULE],
            output_directory / "checker.stdout.log",
            output_directory / "checker.stderr.log",
            env=checker_env,
        )
        result["checker"] = checker
        if checker["returncode"] != 0:
            failures.append(
                "leanchecker --fresh failed with code "
                + str(checker["returncode"])
            )
    else:
        result["checker"] = {
            "attempted": False,
            "reason": "checker binary or root .olean is unavailable",
        }
        failures.append("fresh checker was not run")

    sources_after = source_paths()
    identity_paths_after = source_identity_paths(sources_after)
    result["project_sources_after"] = sources_after
    result["source_identity_after"] = identity_for_paths(identity_paths_after)
    final_identity_problems = identity_problems(result["source_identity_after"])
    if final_identity_problems:
        failures.append(
            "missing or unidentified inputs after replay: "
            + ", ".join(final_identity_problems)
        )
    before_identity = result["source_identity_before"]
    after_identity = result["source_identity_after"]
    identity_keys = sorted(set(before_identity) | set(after_identity))
    identity_changed = any(
        before_identity.get(key) != after_identity.get(key) for key in identity_keys
    )
    source_set_changed = sources_before != sources_after
    if identity_changed or source_set_changed:
        failures.append("source or build configuration changed during replay")
    result["source_identity_match"] = not identity_changed
    result["project_source_set_match"] = not source_set_changed

    if git_root is None:
        result["git_base_after"] = None
        result["git_status_after"] = {
            "available": False,
            "reason": "no Git worktree contains the standalone package",
        }
    else:
        after_commit_code, after_commit, after_commit_error = git_value(
            ["rev-parse", "HEAD"]
        )
        after_tree_code, after_tree, after_tree_error = git_value(
            ["rev-parse", "HEAD^{tree}"]
        )
        result["git_base_after"] = {
            "head": after_commit if after_commit_code == 0 else None,
            "tree": after_tree if after_tree_code == 0 else None,
            "errors": [
                error
                for error in (after_commit_error, after_tree_error)
                if error.strip()
            ],
        }
        if (
            commit_code != 0
            or tree_code != 0
            or after_commit_code != 0
            or after_tree_code != 0
            or commit != after_commit
            or tree != after_tree
        ):
            failures.append("Git HEAD or tree changed during replay")
        package_git_path = PACKAGE_ROOT.resolve().relative_to(git_root.resolve()).as_posix()
        after_status_code, after_status_text, after_status_error = git_value(
            [
                "status",
                "--short",
                "--untracked-files=all",
                "--",
                package_git_path,
            ]
        )
        result["git_status_after"] = {
            "available": True,
            "returncode": after_status_code,
            "text": after_status_text,
            "stderr": after_status_error,
        }

    result["failures"] = failures
    result["finished_utc"] = utc_now()
    if identity_changed or source_set_changed:
        result["status"] = "INVALIDATED_SOURCE_CHANGED"
        exit_code = EXIT_INVALIDATED
    elif failures:
        result["status"] = "FAILED"
        exit_code = EXIT_FAILURE
    else:
        result["status"] = "PASSED"
        exit_code = EXIT_OK
    result["exit_code"] = exit_code
    write_json(output_directory / "result.json", result)
    print(f"status={result['status']}")
    print(f"run_directory={output_relative}")
    print(f"import_closure_sources={len(closure_sources)}")
    if unimported:
        print("unimported_sources=" + ",".join(unimported))
    return exit_code


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        print(f"replay runner error: {type(error).__name__}: {error}", file=sys.stderr)
        raise

# Fresh checker replay

This package separates the artifact build from the trusted replay check. Build
the library first, then run the replay runner from the package directory:

~~~text
lake build
python -I scripts/replay.py
~~~

The runner does not build or fetch dependencies. It records a unique run
directory below evidence/replay/ inside this package, and exits with failure if
a command, dependency query, project source, or required .olean is missing.
The script resolves its package root from its own location, so the package can
be exported without the surrounding research repository.

The checker receives an explicit copy of the caller's environment. If
LEAN_NUM_THREADS is absent, the runner adds LEAN_NUM_THREADS=2 to bound the
mathlib replay's memory use; an explicitly supplied value is preserved. The
result records only that one effective setting and whether it came from the
caller or the default. It never serializes the process environment.

The source set is Copositive.lean together with every
Copositive/**/*.lean file. Lean itself supplies the dependency information:
the runner recursively invokes

~~~text
lake env lean --src-deps <source>
~~~

for each local source discovered from the root. This avoids reconstructing the
import graph with a source-text parser. The resulting closure is compared with
the complete library source set, so an unimported library module fails the
run. The top-level Verify*.lean files are verification harnesses and are
outside this library source scope.

Lean 4.33.0's built-in checker accepts one target with --fresh. Its
implementation first loads that target with its transitive imports and then
replays the resulting declarations into an empty environment. Therefore the
runner invokes exactly:

~~~text
lake env leanchecker --fresh Copositive
~~~

once, after deriving the complete root closure. This single root invocation
replays every project module in that closure; invoking --fresh separately on
each module would repeat the same transitive work. The explicit target is
required because the package name contains a hyphen, while the checker's
no-argument package-name lookup would otherwise look for Copositive-lean.

Each run records:

- result.json, containing the exact import closure, coverage comparison,
  artifact existence checks, command return codes, Git base identity, and
  before/after source identities;
- dependency-NNN.stdout.log and .stderr.log for every --src-deps query;
- checker.stdout.log and checker.stderr.log for the official fresh replay;
- tool-NNN.stdout.log and .stderr.log for the Lake and Lean identity
  commands.

Source and configuration inputs are identified with Git blob IDs obtained from
their current bytes before and after the replay. This hash-object identity also
works when the exported package is outside a Git worktree; Git HEAD and tree
identity are recorded when a containing worktree is available. The runner
records the exact Lean prefix and the SHA-256 of the leanchecker executable as
an external tool identity. A source, configuration, source-set, Git-base, or
tool-command change invalidates or fails the run rather than producing a
passing record.

The selected released pins are Lean leanprover/lean4:v4.33.0 and mathlib
v4.33.0 at commit
db584cd6d46c92f209a44c0f1c829460d327499d; the package's lake-manifest.json
records the full dependency closure. The release and checker semantics are
documented by the
[Lean 4.33.0 release](https://github.com/leanprover/lean4/releases/tag/v4.33.0),
[mathlib 4.33.0 release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.33.0),
[Lean's proof-validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/),
and the
[official lean4checker repository](https://github.com/leanprover/lean4checker),
which records that the checker is now built into Lean.

The resulting replay record establishes tool and elaboration evidence only. It
does not constitute an independent mathematical audit or a publication
decision.

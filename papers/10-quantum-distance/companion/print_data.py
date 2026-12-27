"""Check or regenerate the two integer tables in the manuscript."""
from argparse import ArgumentParser
from ast import literal_eval
from pathlib import Path
from re import search
from runpy import run_path

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "source" / "data.tex"
LEAN = HERE.parents[2] / "lean" / "copositive" / "Copositive" / "Paper10" / "CertificateData.lean"


def table(label, data, first):
    rows = (len(data) + 1) // 2
    lines = [
        r"\begin{center}\small\renewcommand{\arraystretch}{0.93}",
        r"\begin{tabular}{r@{\quad}r@{\qquad}r@{\quad}r}\toprule",
        r"$j$ & $X_j$ & $j$ & $X_j$\\ \midrule".replace("X", label),
    ]
    for row in range(rows):
        fields = []
        for index in (row, row + rows):
            if index < len(data):
                fields.extend([str(index + first), rf"\texttt{{{data[index]}}}"])
            else:
                fields.extend(["", ""])
        lines.append(" & ".join(fields) + r"\\")
    lines.append(r"\bottomrule\end{tabular}\end{center}")
    return "\n".join(lines)


def check_lean(weights, coefficients):
    source = LEAN.read_text(encoding="utf-8")
    for name, expected in [("weights", weights), ("derivative", coefficients)]:
        match = search(rf"\bdef {name} : List ℤ := (\[[\s,0-9-]+\])", source)
        if not match or literal_eval(match.group(1)) != expected:
            raise ValueError(f"Lean table {name} differs from the certificate inputs")


def render(data, compare_lean):
    weights = data["D_WEIGHTS"]
    coefficients = data["P_DERIVATIVE"]
    if len(weights) != 53 or len(coefficients) != 128:
        raise ValueError("Unexpected dimensions of the integer arrays")
    if compare_lean:
        check_lean(weights, coefficients)
    return "\n".join([
        table("a", weights, 1),
        table("p", coefficients[:32], 0),
        r"\clearpage\subsection*{Derivative coefficients, indices 32 through 127}",
        table("p", coefficients[32:], 32),
        "",
    ])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate data.tex")
    parser.add_argument("--lean", action="store_true", help="also compare both Lean integer arrays")
    args = parser.parse_args()
    tables = render(run_path(str(HERE / "rational_upper.py")), args.lean)
    if args.write:
        TABLE.write_text(tables, encoding="ascii", newline="\n")
    if TABLE.read_text(encoding="ascii") != tables:
        raise SystemExit("The manuscript tables differ from the certificate inputs")
    print("PASS manuscript data: 53 contour and 128 derivative coefficients")
    if args.lean:
        print("PASS Lean arrays match both tables")

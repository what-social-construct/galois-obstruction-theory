"""Check the realization guide and the index of written proofs."""

import argparse
from pathlib import Path
import re


def read_source(name):
    path = Path(__file__).parent / name
    source = path.with_suffix(".tex").read_text(encoding="utf-8")
    source = re.sub(r"(?<!\\)%[^\n]*", "", source)
    return re.sub(r"\\input\{([^}]+)\}", lambda m: read_source(m[1]), source)


def check(source):
    table = re.search(
        r"\\label\{tab:realizations\}.*?\\midrule(.*?)\\bottomrule", source, re.S
    )
    if not table:
        raise SystemExit("Missing realization guide")
    guide = re.sub(r"\\addlinespace(?:\[[^]]*\])?", "", table[1])
    rows = []
    for row in guide.split(r"\\"):
        if not row.strip():
            continue
        match = re.fullmatch(
            r"\s*([^&]+?)\s*&[^&]+&\s*\\ref\{(real:[^}]+)\}\s*"
            r"&\s*\\eqref\{(eq:[^}]+)\}\s*", row
        )
        if not match:
            raise SystemExit(f"Invalid realization row: {row.strip()}")
        rows.append(match.groups())

    entries = source.split(r"\begin{realization}")[1:]
    if not entries or len(entries) != len(rows):
        raise SystemExit(f"Found {len(entries)} realizations and {len(rows)} guide rows")
    seen = set()
    for (title, label, square), entry in zip(rows, entries):
        body, _, following = entry.partition(r"\end{realization}")
        if not body.startswith(f"[{title}]") or label in seen or square in seen:
            raise SystemExit(f"Out of order, misnamed or repeated realization: {title}")
        seen.update((label, square))
        markers = [
            rf"\label{{{label}}}", r"\begin{diagramreading}", r"\begin{equation}",
            r"\ProjectorSquare", rf"\label{{{square}}}", r"\end{equation}",
            r"\end{diagramreading}", r"\Constituents",
        ]
        position = 0
        for marker in markers:
            start = body.find(marker)
            if start < position or body.count(marker) != 1:
                raise SystemExit(f"{title} needs exactly one {marker} in order")
            if marker == r"\begin{diagramreading}":
                setup = re.sub(r"\\label\{[^}]+\}", "", body[position:start])
                if not setup.strip():
                    raise SystemExit(f"{title} needs a setup before the square")
            position = start + len(marker)
        proof = re.match(r"\s*\\begin\{proof\}(.*?)\\end\{proof\}", following, re.S)
        if not proof or not proof[1].strip():
            raise SystemExit(f"{title} needs a proof immediately after the statement")
    print(f"Checked {len(rows)} realizations and their table links.")
    return rows


def check_parity(source, rows, ledger, aux):
    """Compare the two index tables with the labels from the finished build."""
    numbers = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux))

    def number(label):
        if label not in numbers:
            raise SystemExit(f"Rebuild the manuscript. Missing number for {label}")
        return numbers[label]

    def verify_table(heading, expected):
        section = ledger.partition(f"### {heading}\n")[2].split("\n##", 1)[0]
        lines = [line for line in section.splitlines() if line.startswith("|")]
        if len(lines) != len(expected) + 2:
            raise SystemExit(f"Expected {len(expected)} rows under {heading}")
        for line, keys in zip(lines[2:], expected):
            columns = [cell.strip() for cell in line.strip("|").split("|")]
            if columns[:len(keys)] != keys or len(columns) != len(keys) + 2 or not all(columns):
                raise SystemExit(f"Check SEMANTIC-PARITY.md row for {' '.join(keys)}")

    verify_table("Table 1 realizations", [
        [number(label), title.replace("--", "–"), f"({number(square)})"]
        for title, label, square in rows
    ])
    statements = []
    for match in re.finditer(r"\\begin\{(theorem|proposition)\}", source):
        kind = match[1]
        body, _, rest = source[match.end():].partition(rf"\end{{{kind}}}")
        header = re.match(r"\[([^]]+)\]\s*\\label\{([^}]+)\}", body)
        proof = re.match(r"\s*\\begin\{proof\}(.*?)\\end\{proof\}", rest, re.S)
        if not header or not proof or not proof[1].strip():
            raise SystemExit(f"Expected a title, label and proof for {body[:60]}")
        statements.append([f"{kind.title()} {number(header[2])}", header[1].replace(r"\'e", "é")])
    verify_table("Theorems and proposition", statements)
    print(f"Checked {len(rows) + len(statements)} numbered results against SEMANTIC-PARITY.md.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aux", type=Path, help="Also check the parity index using main.aux")
    args = parser.parse_args()
    source = read_source("main")
    rows = check(source)
    if args.aux:
        ledger = Path(__file__).resolve().parents[1] / "SEMANTIC-PARITY.md"
        check_parity(source, rows, ledger.read_text(encoding="utf-8"),
                     args.aux.read_text(encoding="utf-8"))

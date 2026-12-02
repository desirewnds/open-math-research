"""Check distributable files, internal references and the candidate's content digests."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "verification/SHA256SUMS"
IGNORE_DIRS = {".git", ".build", ".lake", "__pycache__"}
DISALLOWED = {".aws", ".codex", "attachments", "node_modules", "openai-math"}
FORBIDDEN_SUFFIX = {".olean", ".ilean", ".pyc", ".pem", ".pfx", ".zip", ".sqlite", ".dll", ".exe"}
PRIVATE = re.compile(r"(?i)(?:[a-z]:[\\/](?:users|documents and settings|claude_code)[\\/]"
                     r"|/(?:users|home)/[a-z0-9_.-]+/|/mnt/" r"data/)")
CREDENTIAL = re.compile(r"(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{35,}"
                        r"|sk-[A-Za-z0-9_-]{28,}|(?:AKIA|ASIA)[A-Z0-9]{16}"
                        r"|-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----)")
TEXT = {".md", ".tex", ".lean", ".toml", ".yml", ".yaml", ".cff", ".py", ".ps1",
        ".json", ".log", ".csv", ".txt", ".svg", ".gitignore", ".gitattributes"}


def files():
    if shutil.which("git") and (ROOT / ".git").exists():
        data = subprocess.check_output(["git", "ls-files", "-cz", "--others", "--exclude-standard"], cwd=ROOT)
        return sorted({p.decode("utf-8") for p in data.split(b"\0") if p})
    return sorted(p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file()
                  and not (set(p.relative_to(ROOT).parts) & IGNORE_DIRS))


def anchors(doc):
    found = set(re.findall(r'<a\s+(?:name|id)="([^"]+)"', doc))
    seen = {}
    for line in doc.splitlines():
        h = re.match(r"^#{1,6}\s+(.+?)\s*$", line)
        if h:
            key = re.sub(r"[^\w -]", "", h[1].lower()).replace(" ", "-")
            n = seen.get(key, 0)
            found.add(key + (f"-{n}" if n else ""))
            seen[key] = n + 1
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true", help="record a reviewed candidate file set")
    args = parser.parse_args()
    names = files()
    checksums, texts = {}, {}
    for name in names:
        p = ROOT / name
        if p.is_symlink() or not p.is_file() or set(p.parts[len(ROOT.parts):]) & (DISALLOWED | IGNORE_DIRS):
            raise ValueError(f"Unexpected distribution path: {name}")
        if p.suffix.lower() in FORBIDDEN_SUFFIX or p.name.startswith(".env") or p.stat().st_size > 5_000_000:
            raise ValueError(f"Unexpected distribution file: {name}")
        if (name.startswith("sources/") or name.startswith("history/")) and p.suffix==".pdf":
            if not name.startswith("history/reviewed/papers/"):
                raise ValueError(f"Unexpected third-party PDF: {name}")
        if p.suffix.lower() in TEXT or p.name in (".gitignore",".gitattributes","lean-toolchain"):
            s = p.read_text(encoding="utf-8-sig")
            if PRIVATE.search(s) or CREDENTIAL.search(s):
                raise ValueError(f"Potential private data in {name}; inspect locally")
            if p.suffix == ".md":
                texts[name] = s
        if name != MANIFEST:
            checksums[name] = hashlib.sha256(p.read_bytes()).hexdigest()
    count = 0
    for name, doc in texts.items():
        here = ROOT / name
        for raw in re.findall(r"\]\(([^()\n]+)\)", doc):
            raw = unquote(raw.strip("<>"))
            if re.match(r"^[a-z][a-z+.-]*:", raw, re.I):
                continue
            target, sep, frag = raw.partition("#")
            dest = (here.parent / target).resolve() if target else here
            key = dest.relative_to(ROOT).as_posix()
            if key not in checksums and key != MANIFEST:
                raise ValueError(f"{name} refers to missing file {raw}")
            if sep and frag and dest.suffix == ".md" and frag not in anchors(texts[key]):
                raise ValueError(f"{name} refers to missing section {raw}")
            if sep and re.fullmatch(r"L\d+", frag):
                if int(frag[1:]) > len(dest.read_text(encoding="utf-8-sig").splitlines()):
                    raise ValueError(f"{name} refers beyond end of {raw}")
            count += 1
    historical = ROOT / "history/reviewed/SHA256SUMS"
    for row in historical.read_text().splitlines():
        digest,name=row.split("  ",1)
        if checksums.get("history/reviewed/"+name) != digest:
            raise ValueError(f"Historical evidence digest differs: {name}")
    manifest = "".join(f"{digest}  {name}\n" for name, digest in sorted(checksums.items())).encode()
    if args.write_manifest:
        (ROOT / MANIFEST).write_bytes(manifest)
    elif (ROOT / MANIFEST).read_bytes() != manifest:
        raise ValueError("Candidate content differs from verification/SHA256SUMS.")
    print(f"PASS: {len(checksums)} file digests; {count} internal links; historical bytes and public-tree scan")


if __name__ == "__main__":
    main()

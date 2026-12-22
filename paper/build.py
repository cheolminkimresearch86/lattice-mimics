"""Rebuild the manuscript in the directory containing this script.
The TeX file can also be compiled directly three times with pdfLaTeX.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import re

stem = "Lattice_Mimics_Paper_I_v1.0.1"
root = Path(__file__).resolve().parent
source = root / (stem + ".tex")
doc_id = hashlib.sha256(source.read_bytes()).hexdigest()[:32].upper()
env = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1797897600", FORCE_SOURCE_DATE="1")
# All figures are native TikZ. No external EPS conversion is needed.
texinput = r"\def\DoNotLoadEpstopdf{}\pdftrailerid{<%s><%s>}\input{%s.tex}" % (doc_id, doc_id, stem)
for n in (1,2,3):
    print("pdfLaTeX pass", n, flush=True)
    with (root / (stem + ".pass" + str(n))).open("wb") as log:
        subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                        "-file-line-error", "-interaction=nonstopmode", "-jobname="+stem, texinput],
                       cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
log = (root / (stem + ".log")).read_text(encoding="utf-8", errors="replace")
if re.search(r"Overfull|Underfull|LaTeX Warning|Package \S+ Warning|pdfTeX warning|Missing character|undefined references|Rerun to get", log, re.I):
    raise RuntimeError("Examine the final TeX log for layout or reference diagnostics.")
pdf = root / (stem + ".pdf")
print(hashlib.sha256(pdf.read_bytes()).hexdigest(), pdf.name)


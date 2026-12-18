# Paper draft

"qedsweeper: Exhaustive State Sweeps on the GPU, Confirmed by a Checker Proven in Isabelle". Draft: comments are welcome as GitHub issues.

- `main.pdf`: the current draft.
- `main.tex`: the source. The PDF figures in `figures/` are made from `docs/images/*.svg` with `sh paper/svg2pdf.sh` (headless Microsoft Edge on Windows); the charts and the other figures are drawn in the .tex.

Build: `tectonic -X compile main.tex` ([Tectonic](https://tectonic-typesetting.github.io/) 0.15), or any LaTeX installation with pgfplots and TikZ.

# Typesetting the reading editions

Use Python 3.10+, Tectonic and ReportLab. The supplied PDFs were built with Python 3.12, Tectonic 0.17 and ReportLab 4.4.10. The LaTeX files use Latin Modern. For the illustrated guide, [why-twelve.py](why-twelve.py) looks under `/usr/share/fonts/truetype` or the font root given by `PROOF_FONTS`. It expects the following TrueType files.

- `noto/NotoSerif-` and `noto/NotoSans-` with Regular, Italic, Bold and BoldItalic styles
- `liberation/LiberationSerif-` with the same four styles
- `dejavu/DejaVuSans.ttf`

From this folder choose an unused destination.

```sh
python3 -B rebuild.py ../../new-reading-pdfs
```

For a machine with a populated Tectonic cache, add `--cached` for an offline build. The [builder](rebuild.py) uses temporary working directories. It reads the section and equation numbers from the detailed article, regenerates the detached supplement’s cross-references, and checks the logs before copying out any PDF. PDF metadata and font versions can change file hashes across builds.

| Source | Purpose |
|---|---|
| [mean-short.tex](mean-short.tex) | Short proof in six parts plus the scope of verification |
| [why-twelve.py](why-twelve.py) | Five-page illustrated introduction |
| [examples.tex](examples.tex) | [Three split curves](three-sizes.tex) followed by [a cubic-field example](one-curve.tex) |
| [two-marked.tex](two-marked.tex) | Detailed article |
| [geometric.tex](geometric.tex) | Replacement for §4.3, with its own bibliography |
| [referee.tex](referee.tex) | Detailed article and supplement with linked references |

The split and combined formats reuse [article.tex](article.tex) and [appendices.tex](appendices.tex). [design.tex](design.tex) and [references.tex](references.tex) are shared. The archive under [formal](../formal/two-marked/README.md) has its own sources and reproduction instructions.

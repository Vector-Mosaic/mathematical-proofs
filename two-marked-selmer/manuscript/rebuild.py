"""Build the reading editions in a new folder without touching the originals."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def numbers(aux, source):
    """Carry section and equation numbers into the detached supplement."""
    by_name = dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]+)\}', aux.read_text()))
    parts = re.findall(r'\\input\{([^}]+)\}', (source/'appendices.tex').read_text())
    refs = set()
    for part in parts:
        refs.update(re.findall(r'\\paper(?:eq)?ref\{([^}]+)\}', (source/(part+'.tex')).read_text()))
    if not refs:
        raise RuntimeError('No cross-references found in the supplement')
    header = '% Article numbers for the standalone supplement. Generated from the article aux file.\n'
    contents = ''.join(r'\expandafter\def\csname paper@' + name
                       + r'\endcsname{' + by_name[name] + '}\n' for name in sorted(refs))
    return header + contents


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('destination', type=Path, help='New directory for the six PDFs')
    cli.add_argument('--cached', action='store_true', help='Use only resources already cached by Tectonic')
    args = cli.parse_args()
    out = args.destination.resolve()
    if out.exists():
        cli.error('Please choose a fresh output directory')
    with tempfile.TemporaryDirectory(prefix='two-marked-') as work:
        stage = Path(work)
        src = stage / 'source'
        src.mkdir()
        for p in HERE.glob('*.tex'):
            shutil.copyfile(p, src/p.name)

        def tex(stem):
            folder = stage/stem
            folder.mkdir()
            cmd = ['tectonic', '--untrusted', '-k', '--keep-logs', '-o', str(folder)]
            if args.cached:
                cmd.append('-C')
            run = subprocess.run(cmd+[stem+'.tex'], cwd=src, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            if run.returncode:
                raise RuntimeError(run.stdout)
            log = (folder/(stem+'.log')).read_text(errors='replace')
            diagnostics = [s for s in log.splitlines() if re.search(
                r'Overfull |Missing character|Warning:.*(?:undefined|multiply defined)', s)]
            if diagnostics:
                raise RuntimeError(stem+'\n'+'\n'.join(diagnostics))
            return folder/(stem+'.pdf')

        def attached():
            article = tex('two-marked')
            generated = numbers(article.with_suffix('.aux'), src)
            if generated != (src/'article-numbers.tex').read_text():
                print('Standalone supplement uses regenerated article numbers.')
            (src/'article-numbers.tex').write_text(generated)
            return [article, tex('geometric')]

        def guide():
            pdf = stage/'why-twelve.pdf'
            subprocess.run([sys.executable, '-B', str(HERE/'why-twelve.py'), str(pdf)], check=True)
            return pdf

        with ThreadPoolExecutor() as pool:
            articles = pool.submit(attached)
            drawings = pool.submit(guide)
            short = pool.submit(tex, 'mean-short')
            example = pool.submit(tex, 'examples')
            joined = pool.submit(tex, 'referee')
            ready = [short.result(), *articles.result(), joined.result(), drawings.result(), example.result()]
        out.mkdir(parents=True)
        for pdf in ready:
            shutil.copyfile(pdf, out/pdf.name)
            print(out/pdf.name)


if __name__ == '__main__':
    main()

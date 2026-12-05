"""Build the GitHub reading edition with Pandoc, using the checked TeX and bibliography."""
from pathlib import Path
import subprocess,re,json
root=Path(__file__).resolve().parents[1]; paper=root/'paper'; here=root/'presentation'
main=(paper/'main.tex').read_text()
mods=['frontmatter/abstract','frontmatter/notation']+re.findall(r'\\input\{((?:sections|appendices)/[^}]+)\}',main)
source=r'\section*{Abstract}'+'\n'+'\n\n'.join((paper/(k+'.tex')).read_text() for k in mods)
numbers=json.loads((here/'reference-numbers.json').read_text())
source=re.sub(r'\\(eqref|ref)\{([^}]+)\}',lambda m:('('+numbers[m[2]]+')' if m[1]=='eqref' else numbers[m[2]]),source)
source=source.replace(r'\input{figures/spatial-orbit}',r'\paragraph{Figure 1. A spatial four-cycle.} $(0,0):1\to(8,0):i\to(8,8):-1\to(0,8):-i\to(0,0):1$. Opposite corners have the same deck-quotient reading.')
source=re.sub(r'\\begin\{theorem\}\[([^\]]+)\]',lambda m:r'\paragraph{Theorem. '+m[1]+'}',source).replace(r'\end{theorem}','').replace(r'\begin{proof}',r'\paragraph{Proof.}').replace(r'\end{proof}','')
source=re.sub(r'\\label\{[^}]+\}','',source)
source=source.replace(r'\begin{align}',r'\[\begin{aligned}').replace(r'\end{align}',r'\end{aligned}\]').replace(r'\begin{align*}',r'\[\begin{aligned}').replace(r'\end{align*}',r'\end{aligned}\]')
text=subprocess.run(['pandoc','-f','latex','-t','gfm+tex_math_dollars','--wrap=none','--citeproc','-M','link-citations=true','--bibliography=refs.bib','-M','reference-section-title=References'],cwd=paper,input=source,text=True,capture_output=True,check=True).stdout
text=re.sub(r'\$\$(.*?)\$\$',lambda m:'\n\n```math\n'+m[1].strip()+'\n```\n\n',text,flags=re.S)
text=text.replace('figures/slit_screen.png','../paper/figures/slit_screen.png')
(here/'ARGUMENT.md').write_text('# Frame Dragging, Spin, and the Conditions of Observation\n\n**Transport, Registered History, and Observable Correlations in the Thalion**  \nScott Allen Cave · Center of Recursive Inquiry · December 5, 2026\n\nReserved Zenodo DOI: [10.5281/zenodo.24868800](https://doi.org/10.5281/zenodo.24868800).\n\nGitHub reading edition. The [typesetting sources](../paper/main.tex) and [Overleaf archive](../dist/frame-dragging-spin-observation-overleaf.zip) are authoritative for equation layout and numbering. Copyright © 2026 Rook Services Inc. All rights reserved.\n\n'+text)

# Demand-blind local tolls for parallel routing

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

For finite networks of parallel links with affine latency, the paper gives a
demand-independent toll rule with a toll-inclusive ratio at most 1.27.
The rule uses local nonnegative, nondecreasing step tolls. In the broader
class allowing a temporary toll (but keeping modified latency nondecreasing),
the ratio is at most 200/159. The guarantees apply to all demands and all
user equilibria in the model. Both ratios compare total latency plus tolls with the untolled optimum.

[Zenodo preprint · DOI 10.5281/zenodo.25373891](https://doi.org/10.5281/zenodo.25373891)

## Read and reproduce

- [Manuscript PDF](paper/Denktas%20-%20Demand-blind%20local%20tolls%20for%20parallel%20routing.pdf).
- [LaTeX source](paper/paper.tex) and [bibliography](paper/references.bib).
- `lean/Scalar.lean`: verifies universal completed-square and affine
  lemmas, both exact rational parameter tables, and each of the five
  selected denominator-cleared middle polynomials for every rational
  argument. The [axiom audit](AXIOMS.txt) covers eleven declarations, with both rational tables axiom-free. The network theorem and bit-complexity proof are in the paper.
- `tests/check_constants.py`: independent checks with exact rational
  arithmetic for both sets of margins and the dyadic quadratic-root floor.

Rebuild the PDF with `latexmk -pdf -cd paper/paper.tex` (complete TeX installation)
or `(cd paper && tectonic paper.tex)`. Run
`python3 tests/check_constants.py` for arithmetic checks and `./check.sh`
with Lean 4.36.0 for the formal proofs. With
[elan](https://github.com/leanprover/elan), the included
`lean-toolchain` pins the Lean version. To select a separate binary,
run `LEAN=/path/to/lean ./check.sh`.

See the [2010 slides](https://people.mpi-inf.mpg.de/~mehlhorn/ftp/SelfishRoutingTalk.pdf#page=21),
the [Algorithmica paper](https://doi.org/10.1007/s00453-013-9753-8),
and [Wang–Yeh–Chen, §7](https://doi.org/10.4230/LIPIcs.ISAAC.2016.61)
for the precise modeling history.

The manuscript and source package are licensed under [CC BY 4.0](LICENSE).
Use [CITATION.cff](CITATION.cff) for citation details.

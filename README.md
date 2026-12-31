# Counting full pressing sequences on paths by forbidden visibility

[Zenodo archive](https://doi.org/10.5281/zenodo.25834086)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Another proof of the known polynomial-time answer to [István Miklós, Dagstuhl Seminar 23121, §4.8, p. 71, first question](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume13/issue03/23121/DagRep.13.3.49/DagRep.13.3.49.pdf#page=23). Count all permutations that legally press every site of an arbitrary black-and-white path, including the final singleton. [Ferudun, Proposition 4](https://eulersolve.org/papers/amr-030-0046/paper.pdf?v=dc3ebc75fe08#page=3) uses a determinant test, a last vertex and shuffles. Here tied heights, subtraction at the first forbidden visible pair and global cancellation give O(n^5) arithmetic operations also for arbitrary forbidden pairs. The three-color endpoint test alone is equivalent to the old determinant gate. No speedup, priority, shorter-sequence, cycle or mixing claim.

[István Miklós，Dagstuhl 23121 §4.8 第71页第一问](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume13/issue03/23121/DagRep.13.3.49/DagRep.13.3.49.pdf#page=23)已知多项式时间答案的另一证明。对任意黑白路径精确计数每个顶点都能合法按压的排列，包括最后的单点。[Ferudun 命题4](https://eulersolve.org/papers/amr-030-0046/paper.pdf?v=dc3ebc75fe08#page=3)用行列式、末点和交织计数。三色端点判据本身与行列式等价；这里改为允许同刻、按首条违规可见边扣除失败、全局消去未用时刻。任意禁对的扩展也只需 O(n^5) 次整数运算。不主张加速或首创，不包括非全长、环或混合时间。

## Verification

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. 24 axiom checks. Clocks.play, fullCount, recurrence, gate, consistent, correct and algorithm verify the full input-to-count identity and finite table specification. Loop implementation, complexity and determinant comparison are on paper. Independent direct-deletion and tied-clock regressions; separate cached TeX build.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [I. Miklós · Dagstuhl Reports 13(3) (2023), 49–73 · §4.8, p. 71](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume13/issue03/23121/DagRep.13.3.49/DagRep.13.3.49.pdf#page=23)
- [Seminar 23121 · report record](https://doi.org/10.4230/DagRep.13.3.49)
- [A. Ferudun · known solution, preprint, §§2–3](https://eulersolve.org/papers/amr-030-0046/)
- [Bixby–Flint–Miklós · earlier stopping convention](https://doi.org/10.2140/involve.2016.9.41)
- [Gutin–Mansour–Severini · horizontal visibility, Corollary 5](https://arxiv.org/pdf/1010.1850#page=2)
- [Holroyd–Liggett · proper buildings before Lemma 9](https://arxiv.org/pdf/1403.2448#page=11)
- [Cooper–Davis · binary matrix characterizations](https://arxiv.org/abs/1502.07450)
- [Cooper–Liming–Whitlatch · prescribed sequences and colorings](https://arxiv.org/abs/2612.12450)
- [Ziegler · connectivity, not enumeration](https://hexagonmath.org/2612.09924v1)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.

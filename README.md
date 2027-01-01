# Konyagin's least represented sum in a prime cyclic group

Mark Watson · [doi:10.5281/zenodo.25857936](https://doi.org/10.5281/zenodo.25857936) (all versions)

Konyagin asked (Lev, Problem 5) whether every set $A$ of $n<\sqrt p$ residues modulo a prime $p$ has a sum $a+b$ with at most $Cn^{1-\varepsilon}$ ordered representations. This paper collects five results, each proved in Lean, and Lean-checked limits of the method.

| Range | Bound on the least represented sum |
|:--|:--|
| $n\le(\log p)^d$, $2\le d\le\frac1{1000}\log\log\log\log p$ | $\binom{2d}{d}$, uniformly in $d$ |
| $e^{1024}\le n\le\exp(\frac14\sqrt{\log p})$ | $n\exp(-\log n/(1024\log\log n))$ |
| $\log n\le(\log p)^\alpha$, $\alpha<1/2$ | $C_\alpha n^{1-\varepsilon_\alpha}$, $\varepsilon_\alpha=(1-2\alpha)/(4\cdot10^7)$ |
| $\log n\le c\sqrt{\log p}$ | $e^{10^{20}}n^{1-1/(10^9(1+c^2))}$ |
| $n_0\le n<\sqrt p$ | $n\exp(-c\min\{\log n/\log\log n,\sqrt{\log p/\log\log p}\})$ |

The last section shows that the gap method cannot be pushed past $\log n\asymp\sqrt{\log p}$ by small doubling alone: for every $\varepsilon>0$ there are sets with $|A+A|\le n^{1+\varepsilon}$ in which, under every dilation, only $n^{o(1)}$ points fit even the largest gap of the sumset. This corrects the route suggested in the first version of the paper. Konyagin's question remains open. The paper is [PAPER.md](PAPER.md) ([PDF](konyagin-problem.pdf)).

## Lean

The five results are in [konyagin-least-sum](https://github.com/mkwatson/konyagin-least-sum), [least-sum-entropy](https://github.com/mkwatson/least-sum-entropy), [konyagin-power](https://github.com/mkwatson/konyagin-power), [konyagin-endpoint](https://github.com/mkwatson/konyagin-endpoint) and [konyagin-range](https://github.com/mkwatson/konyagin-range). This repository holds the finite results of the last section: the estimates for boxes in [KonyObs](KonyObs) and the largest-gap obstruction in [KonyGap](KonyGap), whose main theorem is `KonyGap.Proved.exists_largest_gap_obstruction`. Each theorem has the type of its statement in [KonyObs/Statement.lean](KonyObs/Statement.lean) or [KonyGap/Statement.lean](KonyGap/Statement.lean) by definitional equality and depends only on `propext`, `Classical.choice` and `Quot.sound`; [Check.lean](Check.lean) checks this. The asymptotic deductions from them in the last section are on paper.

```
lake exe cache get
lake build
lake env lean Check.lean
```

Lean 4 v4.35.0 with Mathlib. License: Apache 2.0.

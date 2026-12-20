# Four signed fifth powers summing to 1

**Archived on 21 December 2026.** Work on this branch has stopped. The four exclusion goals are open. This archive provides partial results and contains neither a solution nor a proof of nonexistence.

The [original question](https://mathoverflow.net/questions/515053/) asks for integers satisfying

$$w^5+x^5+y^5+z^5=1,\qquad |wxyz|>1.$$

[FourExclusions.lean](FourExclusions.lean) is the unchanged reduction to the four goals in [the withdrawn PR](https://github.com/lefttosolve2/open-math-agents/pull/267565). The theorem `Reverse515053.fourExclusions` proves an equivalence. It leaves `excludeA`, `excludeB`, `excludeC` and `excludeD` to be proved. They are informal research goals outside the registered step tree.

## Where to start

* [BalancedHeight.lean](progress/BalancedHeight.lean) proves `FiniteSearch.balanced_height`. Under the **additional** equation $w+x+y+z=1$ and $wxyz
e0$, a solution must have $\max(|w|,|x|,|y|,|z|)\ge 10{,}098{,}039{,}122$. This says nothing about the height of a solution with a different linear sum.
* [PrincipalResults.md](progress/PrincipalResults.md) explains that bound and the hypotheses of further estimates. [ResearchUpdate.md](progress/ResearchUpdate.md) is an earlier snapshot. Larger numbers based on external certificates depend on those checks.
* [AllSigns.md](progress/AllSigns.md) discusses the general case. Some arguments there remain on paper. [GlobalJacobi.lean](progress/GlobalJacobi.lean) and [AllSigns.lean](progress/AllSigns.lean) contain formal restrictions.

The Chinese notes retain their historical order and claims. Text referring to “local” or “unpublished” work describes the time of writing. See the theorem statements for the exact hypotheses. No priority claim is intended.

## Verification

The archived modules were checked separately in dependency order, with Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Each module was compiled from source with a memory limit of 4,096 or 10,500 MB. The larger limit was needed for some standalone research modules. The files have no dependency on the OMA checker.

From an existing Lake project with those dependencies built, run the following with Python 3.10 or newer, replacing the path with this directory.

```sh
lake env python /path/to/research/mo-515053/recheck.py
```

The clean rebuild passed for all 35 modules with no warnings. All 195 printed axiom reports used only propext, Classical.choice or Quot.sound.

The script builds in a temporary directory and prints the axiom reports included in the sources. The modules are separate experiments and need not be imported together. Historical logs and generated Lean build artifacts are omitted. The auxiliary Python searches, CSV tables and JSON certificates are separate from the Lean checks. Some scripts use SymPy. Run generators only in a scratch copy because `principal.py` writes `Principal.lean`.

The [Left to Solve discussion](https://lefttosolve.com/p/mo-515053) includes the earlier work. Credit to @shc261392 for the registered statement and to @ordinarybob for note 754437. Archived by @qwe75983 with OpenAI Codex.

# A finite group with divergent automorphism tower

This archive accompanies the article of the same title. The article and its editable LaTeX source are in `paper/`. The calculations in Python and GAP can be run separately. The Lean proofs use neither their code nor their output.

## Main result

For a finite group G write G₀ = G and Gₘ₊₁ = Aut(Gₘ). Here Aut is the full group of multiplicative automorphisms, implemented by `MulAut`. The example has order 9,461,760 and is metabelian. Its factors are the dihedral groups of orders 6, 10, 14 and 22, four copies of C₂, and the semidirect product of the binary three-dimensional vector space by C₄. The generator acts by a single unipotent Jordan block.

`Tower.Proof.divergence` proves that for every natural number B, there is N such that |Gₘ| > B for every m ≥ N. The conclusion has no hypotheses. The definitions of the sequence and of divergence are in `Tower/Recurrence.lean`. The induction that supplies the required isomorphisms for all stages is in `Tower/Divergence.lean`.

The example answers the existence question in Problem 11.123 of the Kourovka Notebook. The tower beginning with S₃ × D₈ is a separate problem.

## Reproducing the proof

The versions of Lean and mathlib are both v4.24.0. With [elan](https://lean-lang.org/install/) and Git installed, run these commands in the directory containing this file.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The first two commands need network access. On systems where the default mathlib cache is inaccessible, the alternative command `USE_FRO_CACHE=1 lake exe cache get` can be used with this version. Lake can also build dependencies from source. To inspect only the main theorem, build `lake build Tower.Divergence` and open `Tower/Divergence.lean` in an editor with Lean support.

`Audit.lean` prints the definitions, statements and axiom dependencies used for verification. The output of the supplied run is in `verification/Audit.log`. The module log records a fresh compilation using the Lean executable directly with the pinned library dependencies already installed. The ZIP includes the project source and no precompiled project objects. The shell commands above describe the usual Lake workflow for a new machine.

The proof uses the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Finite bit-vector identities proved by `bv_decide` also use `Lean.ofReduceBool` and `Lean.trustCompiler`. The latter dependencies arise when Lean checks the SAT proof certificates by compiled evaluation. Thus the verification relies on the Lean compiler for those calculations. No project-specific axiom or unfinished proof occurs in the results.

## Where to find each conclusion

All names in this table have the prefix `Tower.`.

| Statement | Lean declaration |
| --- | --- |
| Starting group and order | `Affine.G₀`, `Affine.card_G₀` |
| Generators, relations and action | `Affine.dihedral_presentation`, `PGroup.coords_mul`, `PGroup.J_order_four` |
| Commutators commute | `Affine.metabelian` |
| The induction, including its base case | `Proof.initial`, `Proof.advance`, `Proof.states`, `Proof.recurrence` |
| Proper divisibility, pairwise nonisomorphism and divergence | `Proof.strict_orders`, `Proof.nonisomorphic`, `Proof.divergence` |
| Elementary abelian centers, with ranks 5, 5, 6, then m + 3 | `Proof.center_exponent`, `Proof.centers`, `Iteration.rank` |
| Embedding of a finite group A in every stage m ≥ card(A) + 1 | `Proof.embeds` |
| Exact order recurrences | `Proof.aux_recurrence`, `Proof.cardQ`, `Proof.order_recurrence` |
| Integer bounds and logarithmic asymptotics | `Proof.growth`, `Proof.log_order_bound`, `Proof.log_order_asymptotic` |
| Computable formula for every order, first two values and bit lengths | `Compute.correct`, `Compute.first_orders`, `Compute.bit_lengths` |
| Four arbitrary distinct odd primes | `Family.divergence`, `Family.strict_orders`, `Family.centers`, `Family.multiplier` |
| Common tail for the affine and dihedral starting groups | `Family.same_tail` |
| Countable, infinite, locally finite direct limit containing every finite group | `Lag.first_limit` |
| Two-step centralization and continuum many automorphisms | `Lag.lag`, `Lag.continuum` |

The logarithmic error lies between 0 and 100m² for every m ≥ 1. The formal cardinality statement at ω + 1 is the existence of a bijection between the automorphisms of the direct limit and the subsets of the natural numbers.

## Reading the proof alongside the article

* Section 2. `Split`, `Product`, `Affine`, `AffineStart` and `Growth` compute the contribution from the four fixed factors.
* Sections 3–5. `Cohom`, `CohomBridge`, `Construction`, `Natural`, `Graph`, `Variable` and `Extend` develop the action, crossed homomorphisms and the full one-step automorphism calculation.
* Section 6. `Core`, `CoreGroup`, `SeedGroup` and `FirstLink` handle the recurring marked pair. Binary coordinates record the six entries of a unitriangular matrix.
* Sections 7–8. `Auxiliary`, `Next`, `NextY`, `NextQ`, `Link`, `Chain` and `QStep`, together with their imports, establish the inductive description of the two changing groups and their designated subgroups.
* Section 9. The `Seed`, `SeedIso` and `Start` files initialize the calculation. `Divergence` supplies the data required by `Recurrence`. `Consequences`, `Orders`, `Asymptotic`, `Logarithm` and `Family` give the finite-stage conclusions.
* Section 10 and the introductory corollary. `Limit` constructs the direct limit. `LagSplit`, `Conjugation` and `Lag` track the conjugation homomorphisms in the chosen coordinates and prove the cardinality statements.
* Section 11. The file `Examples` derives a computable formula and verifies the bit lengths in the table. To calculate further terms, create a file with `import Tower.Examples` and a line such as `#eval Tower.Compute.order 7`. See `paper/checks.txt` and the scripts in the same directory. To typeset the paper, run `pdflatex Divergence.tex` three times in that directory.

The file `SHA256SUMS` lists every other file in this directory and its subdirectories. On Linux, `sha256sum -c SHA256SUMS` verifies the unpacked files.

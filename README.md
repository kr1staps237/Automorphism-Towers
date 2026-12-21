# A finite group with divergent automorphism tower

[Read the paper](Divergence.pdf) · [Read the statement in Lean](Challenge.lean) · [See the proof](Solution.lean) · [View the formalization metadata](formalization.yaml)

Kristaps John Balodis guided the AI tools that produced most of this formalization. He plans to review the proof on YouTube livestreams. Human review of the correspondence between the paper and the Lean statements is pending.

The [paper directory](paper/) contains the LaTeX source and supplementary Python and GAP calculations. The Lean proofs are independent of those calculations.

## Main result

For a finite group G write G₀ = G and Gₘ₊₁ = Aut(Gₘ). Here Aut is the full group of multiplicative automorphisms, implemented by `MulAut`. The example has order 9,461,760 and is metabelian. Its factors are the dihedral groups of orders 6, 10, 14 and 22, four copies of C₂, and the semidirect product of the binary three-dimensional vector space by C₄. The generator acts by a single unipotent Jordan block.

`Tower.Proof.divergence` proves that for every natural number B, there is N such that |Gₘ| > B for every m ≥ N. The conclusion has no hypotheses. The definitions of the sequence and of divergence are in `Tower/Recurrence.lean`. The induction that supplies the required isomorphisms for all stages is in `Tower/Divergence.lean`.

The example answers the existence question in Problem 11.123 of the Kourovka Notebook. The tower beginning with S₃ × D₈ is a separate problem.

## Building the project

Install [Elan](https://lean-lang.org/install/) and Git. Open the repository root in VS Code, where `lean-toolchain` and `lakefile.toml` live. Lean and Mathlib are pinned to **v4.37.1**. From a terminal in that folder, run

```sh
lake exe cache get Tower.lean Challenge.lean Solution.lean
lake build
lake env lean Audit.lean
```

The first command downloads dependencies and precompiled Mathlib files. Keep the checked-in `lake-manifest.json` for reproducibility. The default build checks the full library and the solution. [Audit.lean](Audit.lean) prints definitions, statements and axiom dependencies for 20 results. The expected axiom list is `[propext, Classical.choice, Quot.sound]`.

## Checking the main result with Comparator

Start by reading [Challenge.lean](Challenge.lean). It imports only Mathlib. It asks for a sequence of finite groups starting with a metabelian group of order 9,461,760. Each next group must be isomorphic to the full automorphism group of the previous one, and the orders must tend to infinity. The single `sorry` here is the deliberate placeholder for Comparator's question. Building this file produces an expected warning.

[Solution.lean](Solution.lean) proves the statement independently using the construction in [Tower/](Tower/). It does not import the challenge. [comparator.json](comparator.json) asks Comparator to check that the two declarations named `divergent_automorphism_tower` agree, that the solution uses only the three axioms listed above, and that Lean's kernel accepts the proof. This check covers the main theorem. Reviewing how the statement captures the question in the paper remains a human task.

The [GitHub Actions workflow](.github/workflows/lean.yml) runs on Linux on pushes and pull requests. It starts with a fresh checkout and downloads the trusted Mathlib cache before running Comparator. Windows users can see the result in the repository’s **Actions** tab.

For an independent check, use a fresh clone on Linux with Git, Elan, `bubblewrap` and working unprivileged user namespaces. Review the challenge, its imports, the build configuration and the pinned dependencies. As a regular user, before running any build or cache commands and with no existing `.lake` directory, run

```sh
lake comparator
```

Comparator is bundled with this Lean toolchain. See `lake help comparator` for trust assumptions and options. Fetching and building dependencies from scratch may take considerable time.

## Changes from the original archive

The original `Lean.zip` preserves the Lean 4.24.0 version. Use the source files at the repository root for the current version. The upgrade includes Mathlib compatibility changes and replaces `bv_decide` calls with Boolean proofs that Lean's kernel can check directly. See [Tower/Bits.lean](Tower/Bits.lean) and [Tower/Boolean.lean](Tower/Boolean.lean).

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

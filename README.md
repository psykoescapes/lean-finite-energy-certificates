# Finite energy certificates in Lean 4

This library shows when a separate weight certificate for each test vector can be replaced by one certificate that works for the entire vector space.

Let \(f_i:V\to W\) be finitely many linear maps over an infinite field. A single vector \(v_*\) detects every nonzero map: \(f_i(v_*)=0\) exactly when \(f_i=0\). Apply Mathlib's finite submodule avoidance theorem to the kernels of the nonzero maps.

Now let \(\rho:W\to\mathbb R\) be nonnegative with \(\rho(y)=0\) exactly when \(y=0\). Suppose every \(v\) has admissible, nonnegative weights \(w_i\) with \(\sum_i w_i\rho(f_i(v))\le0\). At the detecting vector each summand must be zero, so the chosen weights can be positive only on zero maps. Those same weights then work at every vector. The reverse implication follows by summing zero terms. Admissibility is a parameter and may include normalization or linear constraints.

## Install and verify

Use Git, Python 3 and the Lean 4.33.1 toolchain pinned in `lean-toolchain`. On x86_64 Linux the bundled installer uses Bash, curl, GNU tar and zstd and checks the official Lean release SHA-256:

~~~bash
bash scripts/install-lean-linux.sh "$PWD/.lean"
export PATH="$PWD/.lean/bin:$PATH"
~~~

Alternatively, use the pinned toolchain through [Elan](https://github.com/leanprover/elan). From the repository root run:

~~~bash
lake exe cache get Mathlib.Algebra.Module.Submodule.Union Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Real.Basic
lake build PinnedStress
python3 scripts/check_proofs.py
~~~

Lake uses the checked-in dependency manifest, including transitive revisions. `Audit.lean` checks the statement types and two concrete examples. The audit requires the exact core axiom list `propext`, `Classical.choice`, and `Quot.sound` for both declarations. The Linux workflow runs the same commands.

## Example

The positive example uses two real observations. The `true` observation is the identity map and the `false` observation is zero. Energy is the square. Require the weight on the zero map to be one. Using weights \(w(\mathrm{false})=1\) and \(w(\mathrm{true})=0\) gives a pointwise certificate, and the theorem supplies uniform weights with \(w(\mathrm{true})=0\). The negative example shows why a forced weight of one on a sole identity map cannot work. Both examples are in [Audit.lean](Audit.lean).

## Provenance and license

Vasily Psykovsky ([@psykoescapes](https://github.com/psykoescapes)). OpenAI Codex assisted with the mathematical formulation, Lean proof, examples, and verification. The code reuses Mathlib's finite submodule avoidance and nonnegative finite-sum lemmas. The motivating application is the frozen-contact condition for equilibrium stresses. This library formalizes the abstract weight argument with pointwise admissibility as input. [Das, adapted equilibrium stress](https://doi.org/10.5281/zenodo.22768362) · [Formalization metadata](formalization.yaml)

Copyright 2026 Vasily Psykovsky. Licensed under [Apache-2.0](LICENSE). [Attribution](NOTICE)

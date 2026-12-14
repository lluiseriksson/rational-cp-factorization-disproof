# Disproof of the Rational Completely Positive Factorization Conjecture

Author: **Lluis Eriksson**

This repository contains the complete verification artifact, exact certificate data, high-precision checks, adversarial test suite, Lean 4.36.0 formalization, and manuscript for:

> **Disproof of the Rational Completely Positive Factorization Conjecture, Cubic-Field Galois Obstruction, and Positive Resolution for Rank at Most Three**

## Main Results

1. **Theorem 1 (Disproof of Berman, Dur, and Shaked-Monderer 2015 / Shaked-Monderer, Dur, and Berman 2018 Conjecture 1; Exact Field Criterion):** We construct an explicit entrywise strictly positive integer matrix $A = R R^T \in \mathbb{Z}_{>0}^{35 \times 35}$ of rank $7$ and cp-rank $7$ on the boundary of $\mathcal{CP}_{35}$ such that, for every subfield $F \subseteq \mathbb{R}$, $A$ admits a completely positive factorization over $F$ (or even a positive real-weighted decomposition with vectors in $F_{\ge 0}^{35}$) if and only if $2^{1/3} \in F$. In particular, $A$ has no rational cp-factorization and no cp-factorization over any totally real number field.
2. **Theorem 2 (Galois-Trace Obstruction for Totally Real Fields):** No totally real number field (in particular no real quadratic field $\mathbb{Q}(\sqrt{D})$) can realize non-degenerate exposed-face rigidity of this type, showing that non-totally-real cubic degree $3$ is minimal.
3. **Theorem 3 (Positive Resolution for All Rank $\le 3$ Matrices):** Every rational completely positive matrix $A \in \mathcal{CP}_n \cap \mathbb{Q}^{n \times n}$ of rank at most $3$ (for arbitrary order $n \ge 1$) admits a rational cp-factorization.

## Verification Tiers

- **Theorem 1:** Tier L2 (standalone zero-float exact $\mathbb{Q}(2^{1/3})$ and rational-interval certificate `verify/verify_zero_float.py`, AST `(0, 0, 0)`) + Tier L3 auxiliary kernel proofs (`lean/RationalCP.lean`, 16 `Init`-only Lean 4.36.0 theorems).
- **Theorems 2 and 3:** Tier L1 (complete self-contained proofs + Lean 4.36.0 auxiliary algebraic/combinatorial lemmas + `pytest` checks).

## Reproducing All Checks

```bash
# Layer 1: Standalone zero-float exact Q(2^{1/3}) & rational-interval certificate (AST (0,0,0))
python3 verify/verify_zero_float.py

# Layer 2: Independent 50-digit mpmath verification
python3 verify/hp_check.py

# Layer 3: Pytest suite with adversarial negative controls
pytest -W error -v

# Layer 4: Lean 4.36.0 Init-only formalization and axiom audit
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```

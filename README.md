# The Exact Best Constant and Geometric Variation of a Poincare-Type Inequality in BV and BD Spaces (MathOverflow 212234)

This repository provides a complete, self-contained Lean 4 resolution of [MathOverflow question 212234](https://mathoverflow.net/questions/212234) (posed by JumpJump on July 24, 2015), together with the companion AMS paper in [`paper/mathoverflow_212234.pdf`](paper/mathoverflow_212234.pdf) ([LaTeX source](paper/mathoverflow_212234.tex)).

## Mathematical summary

For a bounded connected open domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), let $C_*(\Omega)$ be the least constant $C \ge 0$ in the second-order total generalized variation ($\mathrm{TGV}^2$) Poincare-type inequality
$$\|Du\|_{\mathcal{M}(\Omega)} \le C\bigl(\|Du - w\|_{\mathcal{M}(\Omega)} + \|u\|_{L^1(\Omega)}\bigr)$$
over all $u \in BV(\Omega)$ and all $w \in \ker \mathcal{E}(\Omega)$, where $\|\cdot\|_{\mathcal{M}(\Omega)}$ is the isotropic Radon total-variation norm and $\mathcal{E}w = \frac{1}{2}(\nabla w + \nabla w^{\mathsf{T}})$ is the distributional symmetric gradient (Bredies and Valkonen, 2011, Theorem 3.3, equation (4)). Question 212234 asks for the exact best constant $C_*((0, 1)^2)$ on the planar unit square and a precise description of how $C_*(\Omega)$ depends on $\Omega$.

We prove:

1. **Exact best constant, decoupled inequality, and complete extremizer rigidity on $(0, 1)^2$** (`centeredSquare_rotation_bound`, `centeredSquare_translation_bound`, `unitSquare_decoupled_inequality`, `isLeast_unitSquare`, `bestConstant_unitSquare`, `unitSquare_equality_iff`, `isLeast_unitSquare_smooth`, `bestConstant_scaledSquare`): Constructing an even quintic-bubble divergence-free dual calibration family $\Psi^{(s)}$ of global Euclidean norm at most $2$ together with an $L^1$-free rotational pyramid estimate yields $\|Du\|_{\mathcal{M}((0, 1)^2)} \le (3 + \frac{1}{2}\sqrt{6})\|Du - w\|_{\mathcal{M}((0, 1)^2)} + 3\sqrt{2}\,\|u\|_{L^1((0, 1)^2)}$ with $3 + \frac{1}{2}\sqrt{6} < 3\sqrt{2}$, the exact optimal constant $C_*((0, 1)^2) = 3\sqrt{2}$ (unchanged when restricted to $u \in C^\infty(\mathbb{R}^2)$), $C_*((0, L)^2) = 3\sqrt{2}/L$ for all $0 < L \le 1$, and equality on $(0, 1)^2$ if and only if $(u, w) = 0$ a.e. or $u(x) = \alpha(x_1 + x_2 - 1)$, $w = (\alpha, \alpha)$ or $u(x) = \alpha(x_1 - x_2)$, $w = (\alpha, -\alpha)$ a.e. ($\alpha \ne 0$).
2. **Distributional Killing characterization and general-$N$ domain-variation theory** (`mem_kerSymGrad_iff`, `admissibleConstants_isometry_eq`, `bestConstant_isometry_invariant`, `mem_admissibleConstants_smul_iff`, `forall_gt_two_exists_decoupled`, `isLeast_bestConstant`, `bestConstant_smul_antitone`, `bestConstant_smul_le_mul`, `continuousOn_bestConstant_smul`, `two_lt_bestConstant`, `tendsto_bestConstant_smul_atTop`, `affineConstant_le_mul_bestConstant_smul`, `bestConstant_ball_sandwich_le`, `range_bestConstant_ball`, `range_bestConstant_smoothDomain`, `fixedArea_smoothDomains_unbounded`): On connected open $\Omega \subset \mathbb{R}^N$, $w \in \ker \mathcal{E}(\Omega)$ iff $w(x) = Ax + b$ a.e. with $A^{\mathsf{T}} = -A$; for $N \ge 1$, every bounded connected open $\Omega$ satisfies $C_*(\Omega) = \min \mathcal{A}(\Omega) > 2$, $\lim_{r \to \infty} C_*(r\Omega) = 2$, $0 < \Lambda_1(\Omega) \le r\,C_*(r\Omega)$, and $C_*(\Omega) \le 1 + \kappa_N (R/r)^{N+1}\max(1, 1/r)$ whenever $B(x_0, r) \subset \Omega \subset B(x_0, R)$; the exact range of $C_*(\Omega)$ over both Euclidean balls and smooth bounded domains in $\mathbb{R}^N$ is $(2, \infty)$; and $\sup_{|\Omega| = 1} C_*(\Omega) = \infty$ among smooth planar ellipses.
3. **Exact one-dimensional closed form and phase transition at $L = 4/3$** (`isLeast_interval`, `bestConstant_interval`): For every $L > 0$, $C_*((0, L)) = 4/L$ when $0 < L \le 4/3$ and $C_*((0, L)) = 1 + \sqrt{L/(L - 1)}$ when $L > 4/3$, transitioning with $C^1$ regularity from affine-dominated to sawtooth-oscillation behavior.

## Repository layout

- `Mathoverflow212234.lean` (8,544 lines): Complete, self-contained formalization (namespace `Mathoverflow212234`, 26 exported theorems) over Mathlib, with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (364 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all 26 exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_212234.tex`, `paper/mathoverflow_212234.pdf`: Self-contained 11-page AMS mathematical paper aligned declaration-by-declaration with `Mathoverflow212234.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib build configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace Mathoverflow212234

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Pointwise

/-! ### Section 1: Canonical `BV`, `ker ℰ`, and Best-Constant Definitions -/

/-- Standard `N`-dimensional Euclidean space `ℝ^N` endowed with the `ℓ^2` norm. -/
abbrev Eucl (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

noncomputable abbrev toE (N : ℕ) := (WithLp.equiv 2 (Fin N → ℝ)).symm

/-- The `i`-th standard orthonormal basis vector of `ℝ^N`. -/
noncomputable def stdBasis (N : ℕ) (i : Fin N) : Eucl N :=
  EuclideanSpace.single i (1 : ℝ)

/-- Divergence `∑ i, ∂_i φ_i(x)` of a vector field `φ : ℝ^N → ℝ^N`. -/
noncomputable def divergence (N : ℕ) (φ : Eucl N → Eucl N) (x : Eucl N) : ℝ :=
  ∑ i : Fin N, fderiv ℝ (fun y : Eucl N => φ y i) x (stdBasis N i)

/-- Row-wise divergence `(div Φ)_i(x) = ∑ j, ∂_j Φ_{i,j}(x)` of a matrix field `Φ`. -/
noncomputable def matrixDivergence (N : ℕ) (Φ : Eucl N → Matrix (Fin N) (Fin N) ℝ)
    (x : Eucl N) (i : Fin N) : ℝ :=
  ∑ j : Fin N, fderiv ℝ (fun y : Eucl N => Φ y i j) x (stdBasis N j)

/-- Admissible `C^1_c(Ω; ℝ^N)` test fields with pointwise Euclidean norm at most `1`. -/
def IsAdmissibleTest (N : ℕ) (Ω : Set (Eucl N)) (φ : Eucl N → Eucl N) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x ∈ Ω, ‖φ x‖ ≤ 1

/-- The set of dual pairings `∫_Ω u div φ` over admissible test fields `φ`. -/
def tvGradSet (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : Set ℝ :=
  {r : ℝ | ∃ φ : Eucl N → Eucl N,
    IsAdmissibleTest N Ω φ ∧ r = ∫ x in Ω, u x * divergence N φ x}

/-- The set of dual pairings `∫_Ω (u div φ + ⟨w, φ⟩)` over admissible test fields `φ`. -/
def tvGradSubSet (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ)
    (w : Eucl N → Eucl N) : Set ℝ :=
  {r : ℝ | ∃ φ : Eucl N → Eucl N,
    IsAdmissibleTest N Ω φ ∧ r = ∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x))}

/-- Isotropic total-variation Radon norm `‖Du‖_{M(Ω)}` of the distributional gradient `Du`. -/
noncomputable def tvGrad (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : ℝ :=
  sSup (tvGradSet N Ω u)

/-- Isotropic total-variation Radon norm `‖Du - w‖_{M(Ω)}` of `Du - w`. -/
noncomputable def tvGradSub (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ)
    (w : Eucl N → Eucl N) : ℝ :=
  sSup (tvGradSubSet N Ω u w)

/-- The `L^1(Ω)` norm `∫_Ω |u(x)| dx`. -/
noncomputable def l1Norm (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : ℝ :=
  ∫ x in Ω, |u x|

/-- Membership in `BV(Ω)`: `u ∈ L^1(Ω)` and `Du` has finite total variation on `Ω`. -/
def IsBV (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : Prop :=
  IntegrableOn u Ω volume ∧ BddAbove (tvGradSet N Ω u)

/-- Membership in `ker ℰ(Ω)`, the distributional kernel of the symmetric gradient
`ℰ w = (∇w + ∇w^T) / 2` on `Ω`: `w ∈ L^1_loc(Ω; ℝ^N)` and `∫_Ω ⟨w, div Φ⟩ = 0` for every
symmetric matrix field `Φ ∈ C^∞_c(Ω; ℝ^{N × N})`. -/
def IsInKerSymGrad (N : ℕ) (Ω : Set (Eucl N)) (w : Eucl N → Eucl N) : Prop :=
  LocallyIntegrableOn w Ω volume ∧
    ∀ Φ : Eucl N → Matrix (Fin N) (Fin N) ℝ,
      (∀ i j : Fin N, ContDiff ℝ ∞ (fun x => Φ x i j)) →
        (∀ i j : Fin N, HasCompactSupport (fun x => Φ x i j)) →
          (∀ i j : Fin N, tsupport (fun x => Φ x i j) ⊆ Ω) →
            (∀ x : Eucl N, (Φ x).transpose = Φ x) →
              ∫ x in Ω, ∑ i : Fin N, w x i * matrixDivergence N Φ x i = 0

/-- The set of valid nonnegative constants `C` in the `BV`-`ker ℰ` Poincare-type inequality
`‖Du‖_{M(Ω)} ≤ C * (‖Du - w‖_{M(Ω)} + ‖u‖_{L^1(Ω)})` on `Ω`. -/
def admissibleConstants (N : ℕ) (Ω : Set (Eucl N)) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ ∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N),
    IsBV N Ω u → IsInKerSymGrad N Ω w →
      tvGrad N Ω u ≤ C * (tvGradSub N Ω u w + l1Norm N Ω u)}

/-- The best (least) constant `C*(Ω)` in the `BV`-`ker ℰ` Poincare-type inequality on `Ω`. -/
noncomputable def bestConstant (N : ℕ) (Ω : Set (Eucl N)) : ℝ :=
  sInf (admissibleConstants N Ω)

/-- An affine Killing vector field `x ↦ A x + b` on `ℝ^N`. -/
noncomputable def killingField (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (b : Eucl N)
    (x : Eucl N) : Eucl N :=
  (toE N) (fun i : Fin N => A.mulVec (fun j => x j) i + b i)

/-- The open planar unit square `(0, 1) × (0, 1) ⊂ ℝ^2`. -/
def unitSquare : Set (Eucl 2) :=
  {x : Eucl 2 | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}

/-- The centered open planar unit square `(-1/2, 1/2) × (-1/2, 1/2) ⊂ ℝ^2`. -/
def centeredSquare : Set (Eucl 2) :=
  {x : Eucl 2 | ∀ i : Fin 2, x i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)}

/-- The open interval `(0, L) ⊂ ℝ^1`. -/
def openInterval1D (L : ℝ) : Set (Eucl 1) :=
  {x : Eucl 1 | x 0 ∈ Ioo (0 : ℝ) L}

/-- A nonempty bounded connected open domain `Ω ⊂ ℝ^N` with `C^∞` smooth boundary. -/
def IsSmoothBoundedDomain (N : ℕ) (Ω : Set (Eucl N)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ (U : Set (Eucl N)) (g : Eucl N → ℝ),
      IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
        Ω ∩ U = {x ∈ U | g x < 0}

/-- The sharp pure-gradient (`Du = w`, `w ≡ b`) affine constant
`Λ_1(Ω) = sup_{‖e‖ = 1} |Ω| / inf_{c ∈ ℝ} ∫_Ω |⟨e, x⟩ - c| dx`. -/
noncomputable def affineConstant (N : ℕ) (Ω : Set (Eucl N)) : ℝ :=
  sSup {r : ℝ | ∃ (e : Eucl N) (c : ℝ), ‖e‖ = 1 ∧
    r = volume.real Ω / ∫ x in Ω, |inner ℝ e x - c|}


/-- Two-coordinate constructor for `Eucl 2 = ℝ^2`. -/
noncomputable def vec2 (x y : ℝ) : Eucl 2 :=
  (toE 2) ![x, y]

/-- Planar Killing vector field `z ↦ (b_0 - a * z_1, b_1 + a * z_0)`. -/
noncomputable def pKill (b : Eucl 2) (a : ℝ) (z : Eucl 2) : Eucl 2 :=
  vec2 (b 0 - a * z 1) (b 1 + a * z 0)

/-- Exact closed-form optimal constant `C*((0, L))` on the 1D open interval `(0, L)` (`L > 0`):
`4 / L` in the subcritical/critical affine regime `0 < L ≤ 4 / 3`, and `1 + √(L / (L - 1))` in
the supercritical micro-oscillation regime `L > 4 / 3` (with `C^1` match `3` at `L = 4 / 3` and
universal limit `2` as `L → ∞`). -/
noncomputable def intervalBestConst (L : ℝ) : ℝ :=
  if L ≤ 4 / 3 then 4 / L else 1 + Real.sqrt (L / (L - 1))

/-- **Theorem 1 (Distributional Killing-field characterization of `ker ℰ(Ω)`)**:
On any connected open set `Ω ⊂ ℝ^N`, a vector field `w` belongs to `ker ℰ(Ω)` if and only if
there exist a skew-symmetric matrix `A ∈ ℝ^{N × N}` (`A^T = -A`) and a vector `b ∈ ℝ^N` such that
`w(x) = A x + b` for Lebesgue-almost every `x ∈ Ω`. -/
theorem mem_kerSymGrad_iff {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (w : Eucl N → Eucl N) :
    IsInKerSymGrad N Ω w ↔
      ∃ (A : Matrix (Fin N) (Fin N) ℝ) (b : Eucl N),
        A.transpose = -A ∧
          ∀ᵐ x ∂(volume.restrict Ω), w x = killingField N A b x := by
  sorry

/-- Euclidean rigid-motion invariance of `admissibleConstants N Ω` on any open set `Ω`. -/
theorem admissibleConstants_isometry_eq {N : ℕ} (R : Eucl N ≃ₗᵢ[ℝ] Eucl N) (x₀ : Eucl N)
    (Ω : Set (Eucl N)) (hΩ : IsOpen Ω) :
    admissibleConstants N ((fun x => R x + x₀) '' Ω) = admissibleConstants N Ω := by
  sorry

/-- **Theorem 2a (Euclidean rigid-motion invariance of `bestConstant`)**:
`C*(R(Ω) + x₀) = C*(Ω)` for every orthogonal map `R ∈ O(N)` and translation `x₀ ∈ ℝ^N`. -/
theorem bestConstant_isometry_invariant {N : ℕ} (R : Eucl N ≃ₗᵢ[ℝ] Eucl N) (x₀ : Eucl N)
    (Ω : Set (Eucl N)) (hΩ : IsOpen Ω) :
    bestConstant N ((fun x => R x + x₀) '' Ω) = bestConstant N Ω := by
  sorry

/-- **Sharp Divergence-Free Rotation Estimate on `(-1/2, 1/2)^2`**:
`|a| ≤ 3 * ‖Du - w‖_{M((-1/2, 1/2)^2)}` for all `u ∈ BV((-1/2, 1/2)^2)` and
`w(z) = (b_0 - a z_1, b_1 + a z_0)`. -/
theorem centeredSquare_rotation_bound {u : Eucl 2 → ℝ} (hu : IsBV 2 centeredSquare u)
    (b : Eucl 2) (a : ℝ) :
    |a| ≤ 3 * tvGradSub 2 centeredSquare u (pKill b a) := by
  sorry

/-- **Sharp Translation Estimate on `(-1/2, 1/2)^2`**:
`‖b‖ ≤ 2 * ‖Du - w‖_{M(Q)} + 3√2 * ‖u‖_{L^1(Q)}` for every `u ∈ BV(Q)` and
`w(z) = (b_0 - a z_1, b_1 + a z_0)`. -/
theorem centeredSquare_translation_bound {u : Eucl 2 → ℝ} (hu : IsBV 2 centeredSquare u)
    (b : Eucl 2) (a : ℝ) :
    ‖b‖ ≤ 2 * tvGradSub 2 centeredSquare u (pKill b a) +
      3 * Real.sqrt 2 * l1Norm 2 centeredSquare u := by
  sorry

/-- **Theorem 3 (Sharp Decoupled Inequality on the Unit Square `(0, 1)^2`)**:
For every `u ∈ BV((0, 1)^2)` and every `w ∈ ker ℰ((0, 1)^2)`,
`‖Du‖_{M((0, 1)^2)} ≤ (3 + √6 / 2) * ‖Du - w‖_{M((0, 1)^2)} + 3√2 * ‖u‖_{L^1((0, 1)^2)}`,
where `3 + √6 / 2 < 3√2`. -/
theorem unitSquare_decoupled_inequality {u : Eucl 2 → ℝ} {w : Eucl 2 → Eucl 2}
    (hu : IsBV 2 unitSquare u) (hw : IsInKerSymGrad 2 unitSquare w) :
    tvGrad 2 unitSquare u ≤
      (3 + Real.sqrt 6 / 2) * tvGradSub 2 unitSquare u w +
        3 * Real.sqrt 2 * l1Norm 2 unitSquare u := by
  sorry

/-- **Theorem 4 (Exact Sharp Constant on the Unit Square `(0, 1)^2`)**:
`3 * √2` is the least element of `admissibleConstants 2 unitSquare`. -/
theorem isLeast_unitSquare :
    IsLeast (admissibleConstants 2 unitSquare) (3 * Real.sqrt 2) := by
  sorry

/-- Exact value of `bestConstant` on the unit square `(0, 1)^2`: `C*((0, 1)^2) = 3√2`. -/
theorem bestConstant_unitSquare : bestConstant 2 unitSquare = 3 * Real.sqrt 2 := by
  sorry

/-- **Theorem 5 (Complete Classification of All Extremizers on the Unit Square `(0, 1)^2`)**:
Equality `‖Du‖_{M((0, 1)^2)} = 3√2 * (‖Du - w‖_{M((0, 1)^2)} + ‖u‖_{L^1((0, 1)^2)})` holds for
`(u, w) ∈ BV((0, 1)^2) × ker ℰ((0, 1)^2)` if and only if either `(u, w) = (0, 0)` a.e., or there
exists `α ∈ ℝ \ {0}` such that `(u(x), w(x)) = (α (x_0 + x_1 - 1), (α, α))` a.e. or
`(u(x), w(x)) = (α (x_0 - x_1), (α, -α))` a.e. on `(0, 1)^2`. -/
theorem unitSquare_equality_iff {u : Eucl 2 → ℝ} {w : Eucl 2 → Eucl 2}
    (hu : IsBV 2 unitSquare u) (hw : IsInKerSymGrad 2 unitSquare w) :
    tvGrad 2 unitSquare u =
      3 * Real.sqrt 2 * (tvGradSub 2 unitSquare u w + l1Norm 2 unitSquare u) ↔
      ((∀ᵐ x ∂(volume.restrict unitSquare), u x = 0) ∧
        (∀ᵐ x ∂(volume.restrict unitSquare), w x = 0)) ∨
      ∃ α : ℝ, α ≠ 0 ∧
        (((∀ᵐ x ∂(volume.restrict unitSquare), u x = α * (x 0 + x 1 - 1)) ∧
          (∀ᵐ x ∂(volume.restrict unitSquare), w x = vec2 α α)) ∨
        ((∀ᵐ x ∂(volume.restrict unitSquare), u x = α * (x 0 - x 1)) ∧
          (∀ᵐ x ∂(volume.restrict unitSquare), w x = vec2 α (-α)))) := by
  sorry

/-- Smooth-function (`C^∞((0, 1)^2)`) coincidence of the best constant on `(0, 1)^2`:
restricting `u` to smooth functions `C^∞(ℝ^2) ∩ BV((0, 1)^2)` yields the identical optimal
constant `3√2`. -/
theorem isLeast_unitSquare_smooth :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ (u : Eucl 2 → ℝ) (w : Eucl 2 → Eucl 2),
      ContDiff ℝ ∞ u → IsBV 2 unitSquare u → IsInKerSymGrad 2 unitSquare w →
        tvGrad 2 unitSquare u ≤ C * (tvGradSub 2 unitSquare u w + l1Norm 2 unitSquare u)}
      (3 * Real.sqrt 2) := by
  sorry

/-- Exact dilation scaling of `admissibleConstants N (r • Ω)` for `r > 0`:
`C ∈ admissibleConstants N (r • Ω)` iff `0 ≤ C` and
`‖Du‖_{M(Ω)} ≤ C * (‖Du - w‖_{M(Ω)} + r * ‖u‖_{L^1(Ω)})` for all `(u, w) ∈ BV(Ω) × ker ℰ(Ω)`. -/
theorem mem_admissibleConstants_smul_iff {N : ℕ} {Ω : Set (Eucl N)} (hΩ : IsOpen Ω)
    {r : ℝ} (hr : 0 < r) (C : ℝ) :
    C ∈ admissibleConstants N (r • Ω) ↔
      0 ≤ C ∧ ∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N),
        IsBV N Ω u → IsInKerSymGrad N Ω w →
          tvGrad N Ω u ≤ C * (tvGradSub N Ω u w + r * l1Norm N Ω u) := by
  sorry

/-- Exact best constant on every scaled open square `(0, L)^2` with `0 < L ≤ 1`:
`C*((0, L)^2) = 3√2 / L`. -/
theorem bestConstant_scaledSquare {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    bestConstant 2 {x : Eucl 2 | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) L} = 3 * Real.sqrt 2 / L := by
  sorry

/-- **Universal Near-Optimal Decoupled Inequality on Every Bounded Connected Open `Ω ⊂ ℝ^N`**:
for every `ε > 0`, there exists `M ≥ 0` such that
`‖Du‖_{M(Ω)} ≤ (2 + ε) * ‖Du - w‖_{M(Ω)} + M * ‖u‖_{L^1(Ω)}`
for all `u ∈ BV(Ω)` and all `w ∈ ker ℰ(Ω)`. -/
theorem forall_gt_two_exists_decoupled {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N),
      IsBV N Ω u → IsInKerSymGrad N Ω w →
        tvGrad N Ω u ≤ (2 + ε) * tvGradSub N Ω u w + M * l1Norm N Ω u := by
  sorry

/-- **Existence and Attainment of the Finite Best Constant `C*(Ω)`**:
for every bounded connected open `Ω ⊂ ℝ^N`, `admissibleConstants N Ω` is nonempty, closed, and
has least element `bestConstant N Ω`. -/
theorem isLeast_bestConstant {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) :
    IsLeast (admissibleConstants N Ω) (bestConstant N Ω) := by
  sorry

/-- **Domain-Dilation Monotonicity**: `r ↦ C*(r • Ω)` is antitone on `(0, ∞)`. -/
theorem bestConstant_smul_antitone {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    bestConstant N (r₂ • Ω) ≤ bestConstant N (r₁ • Ω) := by
  sorry

/-- **Domain-Dilation Sub-Homogeneity**: for `0 < r₁ ≤ r₂`,
`C*(r₁ • Ω) ≤ (r₂ / r₁) * C*(r₂ • Ω)`. -/
theorem bestConstant_smul_le_mul {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    bestConstant N (r₁ • Ω) ≤ (r₂ / r₁) * bestConstant N (r₂ • Ω) := by
  sorry

/-- **Continuity of `r ↦ C*(r • Ω)` on `(0, ∞)`** for every bounded connected open `Ω ⊂ ℝ^N`. -/
theorem continuousOn_bestConstant_smul {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) :
    ContinuousOn (fun r : ℝ => bestConstant N (r • Ω)) (Ioi 0) := by
  sorry

/-- **Theorem 6a (Universal Strict Lower Bound `C*(Ω) > 2`)**:
In every dimension `N ≥ 1`, every nonempty bounded open set `Ω ⊂ ℝ^N` satisfies `2 < C*(Ω)`
(without convexity, smoothness, or connectedness assumptions). -/
theorem two_lt_bestConstant {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Eucl N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hadm : (admissibleConstants N Ω).Nonempty) :
    2 < bestConstant N Ω := by
  sorry

/-- **Theorem 6a (Universal Large-Scale Limit)**:
For every `N ≥ 1` and every bounded connected open domain `Ω ⊂ ℝ^N`,
`lim_{r → ∞} C*(r • Ω) = 2`. -/
theorem tendsto_bestConstant_smul_atTop {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Eucl N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) :
    Tendsto (fun r : ℝ => bestConstant N (r • Ω)) atTop (𝓝 2) := by
  sorry

/-- Universal pure-gradient lower bound `Λ_1(Ω) ≤ r * C*(r • Ω)` for every `r > 0`, `N ≥ 1`, and
nonempty bounded open set `Ω ⊂ ℝ^N`. -/
theorem affineConstant_le_mul_bestConstant_smul {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Eucl N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {r : ℝ} (hr : 0 < r) :
    0 < affineConstant N Ω ∧ affineConstant N Ω ≤ r * bestConstant N (r • Ω) := by
  sorry

/-- **Theorem 6c (Explicit Quantitative Geometric Upper Bound)**:
For every dimension `N ≥ 1`, there exists a purely dimensional constant `κ > 0` such that every
connected open domain `Ω ⊂ ℝ^N` satisfying `ball x₀ r ⊆ Ω ⊆ ball x₀ R` with `0 < r ≤ R` obeys
`C*(Ω) ≤ 1 + κ * (R / r) ^ (N + 1) * max 1 (1 / r)`. This simultaneously captures the optimal
`O(1 / r)` small-scale rate, `O(1)` large-scale boundedness, and polynomial aspect-ratio control. -/
theorem bestConstant_ball_sandwich_le (N : ℕ) (hN : 1 ≤ N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (Ω : Set (Eucl N)) (x₀ : Eucl N) (r R : ℝ),
      IsOpen Ω → IsConnected Ω → 0 < r → r ≤ R →
      ball x₀ r ⊆ Ω → Ω ⊆ ball x₀ R →
      bestConstant N Ω ≤ 1 + κ * (R / r) ^ (N + 1) * max 1 (1 / r) := by
  sorry

/-- **Theorem 6d (Exact Range of `C*(Ω)` Across Euclidean Balls and Smooth Bounded Domains)**:
In every dimension `N ≥ 1`, as `r` ranges over `(0, ∞)`, `{C*(B(0, r)) : r > 0} = (2, ∞)`, and as
`Ω` ranges over all smooth bounded connected open domains in `ℝ^N`, `{C*(Ω)} = (2, ∞)`. -/
theorem range_bestConstant_ball {N : ℕ} (hN : 1 ≤ N) :
    {C : ℝ | ∃ r : ℝ, 0 < r ∧ C = bestConstant N (ball (0 : Eucl N) r)} = Ioi 2 := by
  sorry

/-- Exact range `{C*(Ω) : Ω smooth bounded domain in ℝ^N} = (2, ∞)` for every `N ≥ 1`. -/
theorem range_bestConstant_smoothDomain {N : ℕ} (hN : 1 ≤ N) :
    {C : ℝ | ∃ Ω : Set (Eucl N), IsSmoothBoundedDomain N Ω ∧ C = bestConstant N Ω} = Ioi 2 := by
  sorry

/-- **Theorem 8e (Fixed-Area Unboundedness Across Smooth Planar Domains)**:
For every `M ∈ ℝ`, there exists a smooth bounded connected open domain `Ω ⊂ ℝ^2` (an explicit
area-preserving smooth ellipse) with `volume.real Ω = 1` and `bestConstant 2 Ω > M`. Thus fixing
Lebesgue area does not bound `C*(Ω)` from above: aspect-ratio degeneration forces `C*(Ω) → ∞`. -/
theorem fixedArea_smoothDomains_unbounded (M : ℝ) :
    ∃ Ω : Set (Eucl 2), IsSmoothBoundedDomain 2 Ω ∧ volume.real Ω = 1 ∧
      M < bestConstant 2 Ω := by
  sorry

/-- **Theorem 7 (Exact One-Dimensional Phase Transition for All `L > 0`)**:
For every `L > 0`, the best constant on the open interval `(0, L) ⊂ ℝ^1` is
`C*((0, L)) = 4 / L` if `L ≤ 4 / 3`, and `C*((0, L)) = 1 + √(L / (L - 1))` if `L > 4 / 3`. -/
theorem isLeast_interval {L : ℝ} (hL : 0 < L) :
    IsLeast (admissibleConstants 1 (openInterval1D L)) (intervalBestConst L) := by
  sorry

/-- Closed-form 1D best constant `bestConstant 1 (openInterval1D L) = intervalBestConst L` for all
`L > 0`. -/
theorem bestConstant_interval {L : ℝ} (hL : 0 < L) :
    bestConstant 1 (openInterval1D L) =
      if L ≤ 4 / 3 then 4 / L else 1 + Real.sqrt (L / (L - 1)) := by
  sorry

end Mathoverflow212234

end

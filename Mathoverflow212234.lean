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
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Optimal Constants in a BV Poincare-Type Inequality Modulo Killing Fields

On MathOverflow (`https://mathoverflow.net/questions/212234`, July 24, 2015), `JumpJump` asks for
the optimal constant `C*(Omega)` in the Poincare-type inequality
`||Du||_{M(Omega)} <= C (||Du - w||_{M(Omega)} + ||u||_{L^1(Omega)})`
over `u in BV(Omega)` and `w in ker E(Omega)` (the distributional kernel of the symmetric
gradient `E w = (grad w + (grad w)^T) / 2`) on a smooth bounded domain `Omega` in `R^N`, and in
particular on the planar unit square `(0, 1) x (0, 1)`.

We give a complete resolution on `(0, 1)^2` and a full general-dimension and one-dimensional
theory:

1. **Distributional Killing theorem (`mem_kerSymGrad_iff`)**: on every connected open
   `Omega` in `R^N`, `w in ker E(Omega)` iff `w(x) = A x + b` a.e. with `A^T = -A`.
2. **Exact unit-square constant and decoupled inequality (`unitSquare_decoupled_inequality`,
   `isLeast_unitSquare`, `bestConstant_unitSquare`, `isLeast_unitSquare_smooth`,
   `bestConstant_scaledSquare`)**: via an explicit polynomial-corrected star-shaped dual
   calibration, `||Du||_M <= (3 + sqrt 6 / 2) ||Du - w||_M + 3 sqrt 2 ||u||_{L^1}` with
   `3 + sqrt 6 / 2 < 3 sqrt 2`, hence `C*((0, 1)^2) = 3 sqrt 2` (and `C*((0, L)^2) = 3 sqrt 2 / L`
   for `0 < L <= 1`).
3. **Extremizer rigidity (`unitSquare_equality_iff`)**: complete iff classification of all
   equality pairs on `(0, 1)^2` as `(0, 0)` and `alpha (x_0 + x_1 - 1), alpha (x_0 - x_1)`.
4. **General-`N` structural and asymptotic theory (`admissibleConstants_isometry_eq`,
   `mem_admissibleConstants_smul_iff`, `forall_gt_two_exists_decoupled`, `isLeast_bestConstant`,
   `continuousOn_bestConstant_smul`, `sawtooth_slab_lower_bound`, `two_lt_bestConstant`,
   `tendsto_bestConstant_smul_atTop`, `affineConstant_le_mul_bestConstant_smul`,
   `bestConstant_ball_sandwich_le`, `range_bestConstant_ball`, `range_bestConstant_smoothDomain`,
   `fixedArea_smoothDomains_unbounded`)**: `C*(Omega) > 2`, `lim_{r -> infty} C*(r Omega) = 2`,
   smooth range `(2, infty)` for every `N >= 1`, and unboundedness at fixed measure.
5. **Exact 1D phase transition (`isLeast_interval`, `bestConstant_interval`)**: for all `L > 0`,
   `C*((0, L)) = 4 / L` if `L <= 4 / 3`, and `1 + sqrt (L / (L - 1))` if `L > 4 / 3`.
-/

@[expose] public section

namespace Mathoverflow212234

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Pointwise

/-! ### Section 1: Canonical `BV`, `ker ℰ`, and Best-Constant Definitions -/

/-- Standard `N`-dimensional Euclidean space `ℝ^N` endowed with the `ℓ^2` norm. -/
abbrev Eucl (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

private noncomputable abbrev eproj (N : ℕ) (i : Fin N) : Eucl N →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma le_top₁ : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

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

/-! ### Basic Properties of Test Fields and Dual Total Variation -/

lemma coord_clm_apply (N : ℕ) (i : Fin N) (x : Eucl N) :
    EuclideanSpace.proj i x = x i := rfl

lemma cd_coord {N : ℕ} {n : WithTop ℕ∞} {φ : Eucl N → Eucl N}
    (hφ : ContDiff ℝ n φ) (i : Fin N) :
    ContDiff ℝ n (fun y : Eucl N => φ y i) :=
  ((eproj N i).contDiff).comp hφ

lemma cd_eucl {N : ℕ} {n : WithTop ℕ∞} {φ : Eucl N → Eucl N} :
    ContDiff ℝ n φ ↔ ∀ i : Fin N, ContDiff ℝ n (fun y : Eucl N => φ y i) := by
  constructor
  · exact fun h i => cd_coord h i
  · intro h
    have hpi : ContDiff ℝ n (fun y : Eucl N => fun i : Fin N => φ y i) :=
      contDiff_pi.mpr h
    exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp hpi

lemma adm_zero (N : ℕ) (Ω : Set (Eucl N)) :
    IsAdmissibleTest N Ω (0 : Eucl N → Eucl N) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_, fun _ _ => by simp⟩
  simp

lemma isAdmissibleTest_neg {N : ℕ} {Ω : Set (Eucl N)} {φ : Eucl N → Eucl N}
    (hφ : IsAdmissibleTest N Ω φ) : IsAdmissibleTest N Ω (-φ) := by
  rcases hφ with ⟨hc, hcs, hts, hn⟩
  refine ⟨hc.neg, hcs.neg, ?_, fun x hx => by simpa using hn x hx⟩
  simpa [tsupport] using hts

lemma div_zero (N : ℕ) (x : Eucl N) :
    divergence N (0 : Eucl N → Eucl N) x = 0 := by
  simp [divergence]

lemma divergence_neg {N : ℕ} (φ : Eucl N → Eucl N) (x : Eucl N) :
    divergence N (-φ) x = -divergence N φ x := by
  unfold divergence
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y : Eucl N => (-φ) y i) = -(fun y : Eucl N => φ y i) := rfl
  rw [h, fderiv_neg]; rfl

lemma divergence_smul {N : ℕ} (c : ℝ) (φ : Eucl N → Eucl N) (x : Eucl N) :
    divergence N (c • φ) x = c * divergence N φ x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y : Eucl N => (c • φ) y i) = c • (fun y : Eucl N => φ y i) := rfl
  rw [h, fderiv_const_smul_field]; rfl

lemma continuous_divergence {N : ℕ} {φ : Eucl N → Eucl N} (hφ : ContDiff ℝ 1 φ) :
    Continuous (divergence N φ) := by
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((cd_coord hφ i).continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma hasCompactSupport_divergence {N : ℕ} {φ : Eucl N → Eucl N}
    (hcs : HasCompactSupport φ) : HasCompactSupport (divergence N φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
  rw [Function.mem_support] at hx
  by_contra hx_not; apply hx
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_compl_iff.mpr hcs.isCompact.isClosed).mem_nhds hx_not] with y hy
    exact Function.notMem_support.mp fun hys => hy (subset_tsupport _ hys)
  unfold divergence
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : (fun y : Eucl N => φ y i) =ᶠ[𝓝 x] (0 : Eucl N → ℝ) :=
    hzero.mono fun y hy => by simp [hy]
  rw [hi.fderiv_eq]
  simp

lemma tsupport_divergence_subset {N : ℕ} {φ : Eucl N → Eucl N} :
    tsupport (divergence N φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot] with y hy
    exact Function.notMem_support.mp fun hys => hy (subset_tsupport _ hys)
  apply hx
  unfold divergence
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : (fun y : Eucl N => φ y i) =ᶠ[𝓝 x] (0 : Eucl N → ℝ) :=
    hzero.mono fun y hy => by simp [hy]
  rw [hi.fderiv_eq]
  simp

lemma intOn_mul_div {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    {φ : Eucl N → Eucl N} (hu : IntegrableOn u Ω volume)
    (hc : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    IntegrableOn (fun x => u x * divergence N φ x) Ω volume := by
  obtain ⟨M, hM⟩ := (hasCompactSupport_divergence hcs).exists_bound_of_continuous
    (continuous_divergence hc)
  refine (hu.norm.mul_const M).mono'
    (hu.aestronglyMeasurable.mul (continuous_divergence hc).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]; simp only [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa using hM x) (abs_nonneg _))

lemma intOn_inner {N : ℕ} {Ω : Set (Eucl N)} {w : Eucl N → Eucl N}
    {φ : Eucl N → Eucl N} (hw_f : LocallyIntegrableOn w Ω volume)
    (hc : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hts : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x => inner ℝ (w x) (φ x)) Ω volume := by
  have hK : IntegrableOn w (tsupport φ) volume :=
    hw_f.integrableOn_compact_subset hts hcs.isCompact
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc.continuous
  have hK' : IntegrableOn (fun x => inner ℝ (w x) (φ x)) (tsupport φ) volume := by
    refine (hK.norm.const_mul M).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact hK.aestronglyMeasurable.inner hc.continuous.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc |inner ℝ (w x) (φ x)| ≤ ‖w x‖ * ‖φ x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w x‖ * M := mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
        _ = M * ‖w x‖ := mul_comm _ _
  have hind : indicator (tsupport φ) (fun x => inner ℝ (w x) (φ x)) =
      fun x => inner ℝ (w x) (φ x) := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  have hint : Integrable (fun x => inner ℝ (w x) (φ x)) volume := by
    rw [← hind, integrable_indicator_iff ((isClosed_tsupport _).measurableSet)]
    exact hK'
  exact hint.integrableOn

lemma zero_tv (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) :
    (0 : ℝ) ∈ tvGradSet N Ω u :=
  ⟨0, adm_zero N Ω, by simp [div_zero]⟩

lemma zero_tvSub (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ)
    (w : Eucl N → Eucl N) : (0 : ℝ) ∈ tvGradSubSet N Ω u w :=
  ⟨0, adm_zero N Ω, by simp [div_zero]⟩

lemma tvGrad_nonneg {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    (hb : BddAbove (tvGradSet N Ω u)) : 0 ≤ tvGrad N Ω u :=
  le_csSup hb (zero_tv N Ω u)

lemma tvSub_nn {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    {w : Eucl N → Eucl N} (hb : BddAbove (tvGradSubSet N Ω u w)) :
    0 ≤ tvGradSub N Ω u w :=
  le_csSup hb (zero_tvSub N Ω u w)

lemma l1Norm_nonneg (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) :
    0 ≤ l1Norm N Ω u :=
  integral_nonneg fun _ => abs_nonneg _

lemma pairing_le_tvGradSub {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    {w : Eucl N → Eucl N} {φ : Eucl N → Eucl N}
    (hb : BddAbove (tvGradSubSet N Ω u w)) (hφ : IsAdmissibleTest N Ω φ) :
    |∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x))| ≤ tvGradSub N Ω u w := by
  refine abs_le.mpr ⟨?_, le_csSup hb ⟨φ, hφ, rfl⟩⟩
  have hle : ∫ x in Ω, (u x * divergence N (-φ) x + inner ℝ (w x) ((-φ) x)) ≤
      tvGradSub N Ω u w :=
    le_csSup hb ⟨-φ, isAdmissibleTest_neg hφ, rfl⟩
  have hneg : ∫ x in Ω, (u x * divergence N (-φ) x + inner ℝ (w x) ((-φ) x)) =
      -(∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x))) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [divergence_neg, Pi.neg_apply, inner_neg_right]
    ring
  linarith

lemma bdd_tvSub {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    {w : Eucl N → Eucl N} (hΩ : MeasurableSet Ω) (hu : IsBV N Ω u)
    (hw_f : IntegrableOn w Ω volume) :
    BddAbove (tvGradSubSet N Ω u w) := by
  refine ⟨tvGrad N Ω u + ∫ x in Ω, ‖w x‖, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  have h1 : IntegrableOn (fun x => u x * divergence N φ x) Ω volume :=
    intOn_mul_div hu.1 hφ.1 hφ.2.1
  have h2 : IntegrableOn (fun x => inner ℝ (w x) (φ x)) Ω volume :=
    intOn_inner hw_f.locallyIntegrableOn hφ.1 hφ.2.1 hφ.2.2.1
  rw [integral_add h1 h2]
  have ha : ∫ x in Ω, u x * divergence N φ x ≤ tvGrad N Ω u :=
    le_csSup hu.2 ⟨φ, hφ, rfl⟩
  have hb : ∫ x in Ω, inner ℝ (w x) (φ x) ≤ ∫ x in Ω, ‖w x‖ := by
    refine setIntegral_mono_on h2 hw_f.norm hΩ fun x hx => ?_
    calc inner ℝ (w x) (φ x) ≤ ‖w x‖ * ‖φ x‖ := real_inner_le_norm _ _
      _ ≤ ‖w x‖ * 1 := mul_le_mul_of_nonneg_left (hφ.2.2.2 x hx) (norm_nonneg _)
      _ = ‖w x‖ := mul_one _
  exact add_le_add ha hb

lemma tv_le_sub_l1 {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    {w : Eucl N → Eucl N} (hΩ : MeasurableSet Ω) (hu : IsBV N Ω u)
    (hw_f : IntegrableOn w Ω volume) :
    tvGrad N Ω u ≤ tvGradSub N Ω u w + ∫ x in Ω, ‖w x‖ := by
  have hb := bdd_tvSub hΩ hu hw_f
  refine csSup_le ⟨0, zero_tv N Ω u⟩ ?_
  rintro r ⟨φ, hφ, rfl⟩
  have h1 : IntegrableOn (fun x => u x * divergence N φ x) Ω volume :=
    intOn_mul_div hu.1 hφ.1 hφ.2.1
  have h2 : IntegrableOn (fun x => inner ℝ (w x) (φ x)) Ω volume :=
    intOn_inner hw_f.locallyIntegrableOn hφ.1 hφ.2.1 hφ.2.2.1
  have hpair : (∫ x in Ω, u x * divergence N φ x) + (∫ x in Ω, inner ℝ (w x) (φ x)) ≤
      tvGradSub N Ω u w := by
    rw [← integral_add h1 h2]
    exact le_csSup hb ⟨φ, hφ, rfl⟩
  have hneg : -(∫ x in Ω, inner ℝ (w x) (φ x)) ≤ ∫ x in Ω, ‖w x‖ := by
    rw [← integral_neg]
    refine setIntegral_mono_on h2.neg hw_f.norm hΩ fun x hx => ?_
    calc -inner ℝ (w x) (φ x) ≤ |inner ℝ (w x) (φ x)| := neg_le_abs _
      _ ≤ ‖w x‖ * ‖φ x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w x‖ * 1 := mul_le_mul_of_nonneg_left (hφ.2.2.2 x hx) (norm_nonneg _)
      _ = ‖w x‖ := mul_one _
  linarith

lemma pairing_le_mul_tvGradSub {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    {w : Eucl N → Eucl N} {φ : Eucl N → Eucl N} {M : ℝ}
    (hb : BddAbove (tvGradSubSet N Ω u w)) (hM : 0 ≤ M)
    (hc : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hts : tsupport φ ⊆ Ω)
    (hn : ∀ x ∈ Ω, ‖φ x‖ ≤ M) :
    ∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x)) ≤
      M * tvGradSub N Ω u w := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hzero : ∀ x ∈ Ω, φ x = 0 := fun x hx => norm_le_zero_iff.mp (hn x hx)
    have hdiv0 : ∀ x ∈ Ω, divergence N φ x = 0 := by
      intro x hx
      by_cases hxt : x ∈ tsupport φ
      · have hglob : ∀ y : Eucl N, φ y = 0 := fun y => by
          by_cases hy : y ∈ Ω
          · exact hzero y hy
          · exact image_eq_zero_of_notMem_tsupport fun hyt => hy (hts hyt)
        have hfeq : φ = 0 := funext hglob
        simp [hfeq, div_zero]
      · exact image_eq_zero_of_notMem_tsupport fun hd => hxt (tsupport_divergence_subset hd)
    have hint0 : ∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [hzero x hx, hdiv0 x hx]
    simp [hint0]
  · let ψ : Eucl N → Eucl N := M⁻¹ • φ
    have hnorm_ψ : ∀ x ∈ Ω, ‖ψ x‖ ≤ 1 := by
      intro x hx
      have h1 : ‖ψ x‖ = M⁻¹ * ‖φ x‖ := by
        change ‖M⁻¹ • φ x‖ = _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM)]
      rw [h1]
      exact (inv_mul_le_iff₀ hMpos).mpr (by linarith [hn x hx])
    have hts_ψ : tsupport ψ ⊆ Ω := Subset.trans (closure_minimal
      (fun x hx => subset_tsupport φ fun h0 => hx (by change M⁻¹ • φ x = 0; rw [h0, smul_zero]))
      (isClosed_tsupport φ)) hts
    have hadm : IsAdmissibleTest N Ω ψ :=
      ⟨hc.const_smul M⁻¹, hcs.smul_left, hts_ψ, hnorm_ψ⟩
    have hscaled : ∫ x in Ω, (u x * divergence N ψ x + inner ℝ (w x) (ψ x)) ≤
        tvGradSub N Ω u w :=
      le_csSup hb ⟨ψ, hadm, rfl⟩
    have heq : ∫ x in Ω, (u x * divergence N ψ x + inner ℝ (w x) (ψ x)) =
        M⁻¹ * ∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hd : divergence N ψ x = M⁻¹ * divergence N φ x := divergence_smul M⁻¹ φ x
      have hi : inner ℝ (w x) (ψ x) = M⁻¹ * inner ℝ (w x) (φ x) := real_inner_smul_right _ _ _
      dsimp only; rw [hd, hi]; ring
    rw [heq] at hscaled
    exact (inv_mul_le_iff₀ hMpos).mp hscaled

lemma tv_congr {N : ℕ} {Ω : Set (Eucl N)} {u₁ u₂ : Eucl N → ℝ}
    (h : u₁ =ᵐ[volume.restrict Ω] u₂) : tvGrad N Ω u₁ = tvGrad N Ω u₂ := by
  have hset : tvGradSet N Ω u₁ = tvGradSet N Ω u₂ := by
    ext r
    refine exists_congr fun φ => and_congr_right fun _ => ?_
    have hI := integral_congr_ae (f := fun x => u₁ x * divergence N φ x)
      (g := fun x => u₂ x * divergence N φ x) (h.mono fun x hx => by dsimp only; rw [hx])
    rw [hI]
  rw [tvGrad, tvGrad, hset]

lemma tvSub_congr {N : ℕ} {Ω : Set (Eucl N)} {u₁ u₂ : Eucl N → ℝ}
    {w₁ w₂ : Eucl N → Eucl N} (hu : u₁ =ᵐ[volume.restrict Ω] u₂)
    (hw_f : w₁ =ᵐ[volume.restrict Ω] w₂) :
    tvGradSub N Ω u₁ w₁ = tvGradSub N Ω u₂ w₂ := by
  have hset : tvGradSubSet N Ω u₁ w₁ = tvGradSubSet N Ω u₂ w₂ := by
    ext r
    refine exists_congr fun φ => and_congr_right fun _ => ?_
    have hI := integral_congr_ae (f := fun x => u₁ x * divergence N φ x + inner ℝ (w₁ x) (φ x))
      (g := fun x => u₂ x * divergence N φ x + inner ℝ (w₂ x) (φ x))
      ((hu.and hw_f).mono fun x ⟨hux, hw_fx⟩ => by dsimp only; rw [hux, hw_fx])
    rw [hI]
  rw [tvGradSub, tvGradSub, hset]

lemma l1_congr {N : ℕ} {Ω : Set (Eucl N)} {u₁ u₂ : Eucl N → ℝ}
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) : l1Norm N Ω u₁ = l1Norm N Ω u₂ :=
  integral_congr_ae (hu.mono fun _ hx => by dsimp only; rw [hx])

/-! ### Section 2: Fubini Integration by Parts and Killing-Field Classification -/

lemma int_fd_zero {N : ℕ} (i : Fin N) {g : Eucl N → ℝ}
    (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) :
    ∫ x : Eucl N, fderiv ℝ g x (stdBasis N i) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
  let e1 : Eucl (m + 1) ≃ᵐ (Fin (m + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  let e := e1.trans e2
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin (m + 1)))
  let F : Eucl (m + 1) → ℝ := fun x => fderiv ℝ g x (stdBasis (m + 1) i)
  have hF_cont : Continuous F :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF_cs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra hx_not; apply hx
    have hz : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr hcs.isCompact.isClosed).mem_nhds hx_not] with y hy
      exact Function.notMem_support.mp fun hys => hy (subset_tsupport _ hys)
    change fderiv ℝ g x (stdBasis (m + 1) i) = 0
    rw [hz.fderiv_eq]
    simp
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_cs
  have heq : ∫ x : Eucl (m + 1), F x = ∫ p : ℝ × (Fin m → ℝ), F (e.symm p) := by
    rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
  have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => F (e.symm p)) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
  rw [heq]
  change ∫ p : ℝ × (Fin m → ℝ), F (e.symm p) ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hprod_int]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl (m + 1))).mp
    hcs.isCompact.isBounded
  have hRpos : 0 < max R 1 + 1 := by positivity
  let A : ℝ := max R 1 + 1
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  let line : ℝ → Eucl (m + 1) := fun t => e.symm (t, y)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => g (line s)) (F (line t)) t := by
    intro t
    have hline : HasDerivAt line (stdBasis (m + 1) i) t := by
      let L0 : (Fin (m + 1) → ℝ) →L[ℝ] Eucl (m + 1) :=
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap
      have hli : ∀ s : ℝ, (line s) i = s := fun s =>
        i.insertNth_apply_same (α := fun _ => ℝ) s y
      have hlk : ∀ (k : Fin m) (s : ℝ), (line s) (i.succAbove k) = y k := fun k s =>
        i.insertNth_apply_succAbove (α := fun _ => ℝ) s y k
      have hpi : HasDerivAt (fun s : ℝ => fun j : Fin (m + 1) => (line s) j)
          (fun j : Fin (m + 1) => (stdBasis (m + 1) i) j) t := by
        rw [hasDerivAt_pi]
        intro j
        by_cases hji : j = i
        · subst hji
          have hs1 : (stdBasis (m + 1) j) j = 1 := by
            change (EuclideanSpace.single j (1 : ℝ)) j = 1; simp
          simpa only [hli, hs1] using hasDerivAt_id' t
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
          have hs0 : (stdBasis (m + 1) i) (i.succAbove k) = 0 := by
            change (EuclideanSpace.single i (1 : ℝ)) (i.succAbove k) = 0
            rw [PiLp.single_apply, if_neg hne]
          simpa only [hlk k, hs0] using hasDerivAt_const t (y k)
      exact L0.hasFDerivAt.comp_hasDerivAt t hpi
    exact (hg.differentiable one_ne_zero (line t)).hasFDerivAt.comp_hasDerivAt t hline
  have hsupp_line : ∀ t : ℝ, A ≤ |t| → line t ∉ tsupport g := by
    intro t ht hmem
    have hnorm : ‖line t‖ ≤ R := by simpa using hR hmem
    have hcoord : |t| ≤ ‖line t‖ := by
      have hval : (line t) i = t := i.insertNth_apply_same (α := fun _ => ℝ) t y
      simpa only [hval, Real.norm_eq_abs] using PiLp.norm_apply_le (line t) i
    have : A ≤ R := le_trans ht (le_trans hcoord hnorm)
    linarith [le_max_left R 1]
  have hvanish : ∀ t : ℝ, t ∉ Ioc (-A) A → F (line t) = 0 := by
    intro t ht
    have habs : A ≤ |t| := by
      rw [mem_Ioc] at ht
      rcases le_or_gt t (-A) with h1 | h1
      · rw [abs_of_neg (by linarith)]; linarith
      · have h2 : A < t := lt_of_not_ge fun hle => ht ⟨h1, hle⟩
        rw [abs_of_pos (by linarith)]; linarith
    exact image_eq_zero_of_notMem_tsupport fun hmem =>
      hsupp_line t habs (by
        have hsub : tsupport F ⊆ tsupport g := by
          refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
          rw [Function.mem_support] at hx
          by_contra hnot
          have hz : g =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          exact hx (by change fderiv ℝ g x _ = 0; rw [hz.fderiv_eq]; simp)
        exact hsub hmem)
  have hline_cont : Continuous (fun t => F (line t)) := by
    refine hF_cont.comp ?_
    let L0 : (Fin (m + 1) → ℝ) →L[ℝ] Eucl (m + 1) :=
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap
    change Continuous (fun t : ℝ => L0 (fun j => (line t) j))
    refine L0.continuous.comp (continuous_pi fun j => ?_)
    by_cases hji : j = i
    · subst hji
      have hli : (fun t : ℝ => (line t) j) = id := funext fun t => j.insertNth_apply_same (α :=
        fun _ => ℝ) t y
      rw [hli]; exact continuous_id
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      have hlk : (fun t : ℝ => (line t) (i.succAbove k)) = fun _ => y k :=
        funext fun t => i.insertNth_apply_succAbove (α := fun _ => ℝ) t y k
      rw [hlk]; exact continuous_const
  have hind : ∫ t : ℝ, F (line t) = ∫ t in (-A)..A, F (line t) := by
    rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
    have hioc : ∫ t in Ioc (-A) A, F (line t) =
        ∫ t : ℝ, indicator (Ioc (-A) A) (fun s => F (line s)) t :=
      (integral_indicator measurableSet_Ioc).symm
    rw [hioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (-A) A
    · simp [ht]
    · simp [ht, hvanish t ht]
  change ∫ t : ℝ, F (line t) = 0
  rw [hind, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hline_cont.intervalIntegrable _ _)]
  have hgA : g (line A) = 0 :=
    image_eq_zero_of_notMem_tsupport (hsupp_line A (by rw [abs_of_pos hRpos]))
  have hgmA : g (line (-A)) = 0 :=
    image_eq_zero_of_notMem_tsupport (hsupp_line (-A) (by rw [abs_neg, abs_of_pos hRpos]))
  rw [hgA, hgmA, sub_self]

lemma ibp_e {N : ℕ} (i : Fin N) {f g : Eucl N → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) :
    ∫ x : Eucl N, f x * fderiv ℝ g x (stdBasis N i) =
      -∫ x : Eucl N, fderiv ℝ f x (stdBasis N i) * g x := by
  have hfg : ContDiff ℝ 1 (fun x => f x * g x) := hf.mul hg
  have hfg_cs : HasCompactSupport (fun x => f x * g x) := hcs.mul_left
  have hzero := int_fd_zero i hfg hfg_cs
  have hprod : ∀ x : Eucl N, fderiv ℝ (fun y => f y * g y) x (stdBasis N i) =
      fderiv ℝ f x (stdBasis N i) * g x + f x * fderiv ℝ g x (stdBasis N i) := by
    intro x
    have hdf := (hf.differentiable one_ne_zero x).hasFDerivAt
    have hdg := (hg.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (fun y => f y * g y) x (stdBasis N i) = _
    have hmul : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
      hdf.mul hdg
    rw [hmul.fderiv]
    change f x * fderiv ℝ g x (stdBasis N i) + g x * fderiv ℝ f x (stdBasis N i) = _
    ring
  simp_rw [hprod] at hzero
  have hi1 : Integrable (fun x => fderiv ℝ f x (stdBasis N i) * g x) volume :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have hi2 : Integrable (fun x => f x * fderiv ℝ g x (stdBasis N i)) volume := by
    have hdg_cs : HasCompactSupport (fun x => fderiv ℝ g x (stdBasis N i)) :=
      (hcs.fderiv ℝ).comp_left (g := fun L : Eucl N →L[ℝ] ℝ => L (stdBasis N i)) rfl
    exact (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hdg_cs.mul_left
  rw [integral_add hi1 hi2] at hzero
  linarith

lemma setInt_tsupp {N : ℕ} {Ω : Set (Eucl N)}
    {h : Eucl N → ℝ} (hΩ : MeasurableSet Ω) (hs : ∀ x, x ∉ Ω → h x = 0) :
    ∫ x in Ω, h x = ∫ x : Eucl N, h x := by
  rw [← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω
  · simp [hx]
  · simp [hx, hs x hx]

lemma integral_mul_divergence_c1 {N : ℕ} {Ω : Set (Eucl N)} {u : Eucl N → ℝ}
    {φ : Eucl N → Eucl N} (hΩ : MeasurableSet Ω) (hu : ContDiff ℝ 1 u)
    (hc : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hts : tsupport φ ⊆ Ω) :
    ∫ x in Ω, u x * divergence N φ x =
      -∫ x in Ω, ∑ i : Fin N, fderiv ℝ u x (stdBasis N i) * φ x i := by
  have h1 : ∫ x in Ω, u x * divergence N φ x = ∫ x : Eucl N, u x * divergence N φ x :=
    setInt_tsupp hΩ fun x hx => by
      have : x ∉ tsupport (divergence N φ) := fun hm => hx (hts (tsupport_divergence_subset hm))
      simp [image_eq_zero_of_notMem_tsupport this]
  have h2 : ∫ x in Ω, ∑ i : Fin N, fderiv ℝ u x (stdBasis N i) * φ x i =
      ∫ x : Eucl N, ∑ i : Fin N, fderiv ℝ u x (stdBasis N i) * φ x i :=
    setInt_tsupp hΩ fun x hx => by
      have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hts hm)
      simp [this]
  rw [h1, h2]
  simp_rw [divergence, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => by
    have hci := cd_coord hc i
    have hcsi : HasCompactSupport (fun y => φ y i) :=
      hcs.comp_left (g := fun v : Eucl N => v i) rfl
    have hdcs : HasCompactSupport (fun y => fderiv ℝ (fun z => φ z i) y (stdBasis N i)) :=
      (hcsi.fderiv ℝ).comp_left (g := fun L : Eucl N →L[ℝ] ℝ => L (stdBasis N i)) rfl
    exact (hu.continuous.mul ((hci.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hdcs.mul_left]
  rw [integral_finsetSum _ fun i _ => by
    have hci := cd_coord hc i
    have hcsi : HasCompactSupport (fun y => φ y i) :=
      hcs.comp_left (g := fun v : Eucl N => v i) rfl
    exact (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hci.continuous).integrable_of_hasCompactSupport hcsi.mul_left]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcsi : HasCompactSupport (fun y => φ y i) :=
    hcs.comp_left (g := fun v : Eucl N => v i) rfl
  exact ibp_e i hu (cd_coord hc i) hcsi

/-! ### Killing Fields and Distributional Characterization of `ker ℰ(Ω)` -/

lemma kf_mem_ker {N : ℕ} {Ω : Set (Eucl N)} (hΩ : MeasurableSet Ω)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = -A) (b : Eucl N)
    {w : Eucl N → Eucl N} (hw_f : w =ᵐ[volume.restrict Ω] killingField N A b) :
    IsInKerSymGrad N Ω w := by
  have hk_cont : Continuous (killingField N A b) := by
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (EuclideanSpace.proj j).continuous).add continuous_const
  refine ⟨fun x hx => ⟨Ω ∩ closedBall x 1, inter_mem_nhdsWithin Ω (closedBall_mem_nhds x one_pos),
    ((hk_cont.continuousOn.integrableOn_compact (isCompact_closedBall x 1)).mono_set
      inter_subset_right).congr_fun_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        hw_f.symm)⟩, ?_⟩
  intro Φ hΦ hcs hts hsym
  have hcongr : ∫ x in Ω, ∑ i : Fin N, w x i * matrixDivergence N Φ x i =
      ∫ x in Ω, ∑ i : Fin N, killingField N A b x i * matrixDivergence N Φ x i :=
    integral_congr_ae (hw_f.mono fun x hx => by dsimp only; rw [hx])
  rw [hcongr]
  have hglob : ∫ x in Ω, ∑ i : Fin N, killingField N A b x i * matrixDivergence N Φ x i =
      ∫ x : Eucl N, ∑ i : Fin N, killingField N A b x i * matrixDivergence N Φ x i :=
    setInt_tsupp hΩ fun x hx => by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hmd : matrixDivergence N Φ x i = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hij : (fun y : Eucl N => Φ y i j) =ᶠ[𝓝 x] (0 : Eucl N → ℝ) := by
          filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds
            fun hm => hx (hts i j hm)] with y hy
          exact Function.notMem_support.mp fun hys => hy (subset_tsupport _ hys)
        rw [hij.fderiv_eq]; simp
      simp [hmd]
  rw [hglob]
  have hcd_k : ∀ i : Fin N, ContDiff ℝ 1 (fun x : Eucl N => killingField N A b x i) := by
    intro i
    change ContDiff ℝ 1 (fun x : Eucl N => (∑ j : Fin N, A i j * x j) + b i)
    exact (ContDiff.sum (s := Finset.univ) fun j _ => contDiff_const.mul (eproj N j).contDiff).add
      contDiff_const
  have hfderiv_k : ∀ (i j : Fin N) (x : Eucl N),
      fderiv ℝ (fun y : Eucl N => killingField N A b y i) x (stdBasis N j) = A i j := by
    intro i j x
    have hsum : HasFDerivAt (fun y : Eucl N => ∑ k : Fin N, A i k * y k)
        (∑ k : Fin N, A i k • (eproj N k)) x :=
      HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
        ((eproj N k).hasFDerivAt.const_mul (A i k))
    have hhas := hsum.add_const (b i)
    change fderiv ℝ (fun y : Eucl N => (∑ k : Fin N, A i k * y k) + b i) x (stdBasis N j) = A i j
    rw [hhas.fderiv]
    have hval : ∀ k : Fin N, (eproj N k) (stdBasis N j) =
        if k = j then 1 else 0 := fun k => by
      change (EuclideanSpace.single j (1 : ℝ)) k = _
      rw [PiLp.single_apply, eq_comm]
    simp [hval]
  simp_rw [matrixDivergence, Finset.mul_sum]
  have hint_ij : ∀ i j : Fin N, Integrable (fun x : Eucl N =>
      killingField N A b x i * fderiv ℝ (fun y => Φ y i j) x (stdBasis N j)) volume := by
    intro i j
    have hcij : ContDiff ℝ 1 (fun y => Φ y i j) := (hΦ i j).of_le le_top₁
    have hcsij : HasCompactSupport (fun y => Φ y i j) := hcs i j
    have hdcs : HasCompactSupport (fun x => fderiv ℝ (fun y => Φ y i j) x (stdBasis N j)) :=
      (hcsij.fderiv ℝ).comp_left (g := fun L : Eucl N →L[ℝ] ℝ => L (stdBasis N j)) rfl
    exact ((hcd_k i).continuous.mul ((hcij.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hdcs.mul_left
  have hint_aij : ∀ i j : Fin N, Integrable (fun x : Eucl N => A i j * Φ x i j) volume := by
    intro i j
    have hcij := (hΦ i j).continuous
    have hcsij : HasCompactSupport (fun y => Φ y i j) := hcs i j
    exact (continuous_const.mul hcij).integrable_of_hasCompactSupport hcsij.mul_left
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
  have hstep : ∑ i : Fin N, ∫ x : Eucl N, ∑ j : Fin N,
      killingField N A b x i * fderiv ℝ (fun y => Φ y i j) x (stdBasis N j) =
      -∫ x : Eucl N, ∑ i : Fin N, ∑ j : Fin N, A i j * Φ x i j := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_aij i j,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_ij i j,
      integral_finsetSum _ fun j _ => hint_aij i j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcij : ContDiff ℝ 1 (fun y => Φ y i j) := (hΦ i j).of_le le_top₁
    have hcsij : HasCompactSupport (fun y => Φ y i j) := hcs i j
    rw [ibp_e j (hcd_k i) hcij hcsij]
    simp_rw [hfderiv_k i j]
  rw [hstep, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have hskew : ∀ i j : Fin N, A j i = -A i j := fun i j => by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply] using this
  have hsymx : ∀ i j : Fin N, Φ x j i = Φ x i j := fun i j => by
    have := congr_fun (congr_fun (hsym x) i) j
    simpa [Matrix.transpose_apply] using this
  have hswap : ∑ i : Fin N, ∑ j : Fin N, A i j * Φ x i j =
      -(∑ i : Fin N, ∑ j : Fin N, A i j * Φ x i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hskew i j, hsymx i j, neg_mul]
  exact CharZero.eq_neg_self_iff.mp hswap

lemma sm_kill_ball {N : ℕ} {x₀ : Eucl N} {r : ℝ} (hr : 0 < r)
    {w : Eucl N → Eucl N} (hw : ContDiff ℝ 2 w)
    (hsym : ∀ x ∈ ball x₀ r, ∀ i j : Fin N,
      fderiv ℝ (fun y => w y i) x (stdBasis N j) +
        fderiv ℝ (fun y => w y j) x (stdBasis N i) = 0) :
    ∃ (A : Matrix (Fin N) (Fin N) ℝ) (b : Eucl N),
      A.transpose = -A ∧ ∀ x ∈ ball x₀ r, w x = killingField N A b x := by
  let D : Fin N → Eucl N → (Eucl N →L[ℝ] ℝ) := fun i => fderiv ℝ (fun y => w y i)
  have hD_diff : ∀ i : Fin N, ContDiff ℝ 1 (D i) := fun i =>
    (cd_coord hw i).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  let H : Fin N → Eucl N → (Eucl N →L[ℝ] Eucl N →L[ℝ] ℝ) := fun i => fderiv ℝ (D i)
  have hH_sym : ∀ (i : Fin N) (x : Eucl N) (u v : Eucl N), H i x u v = H i x v u := by
    intro i x u v
    exact ((cd_coord hw i).contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq u v
  have hH_sum : ∀ x ∈ ball x₀ r, ∀ i j k : Fin N,
      H i x (stdBasis N k) (stdBasis N j) + H j x (stdBasis N k) (stdBasis N i) = 0 := by
    intro x hx i j k
    let s : Eucl N → ℝ := fun y => D i y (stdBasis N j) + D j y (stdBasis N i)
    have hdi : HasFDerivAt (fun y => D i y (stdBasis N j))
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis N j)).comp (H i x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis N j)).hasFDerivAt.comp x
        ((hD_diff i).differentiable one_ne_zero x).hasFDerivAt
    have hdj : HasFDerivAt (fun y => D j y (stdBasis N i))
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)).comp (H j x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)).hasFDerivAt.comp x
        ((hD_diff j).differentiable one_ne_zero x).hasFDerivAt
    have hsz : s =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hsym y hy i j
    have h0 : fderiv ℝ s x (stdBasis N k) = 0 := by rw [hsz.fderiv_eq]; simp
    have h1 := (hdi.add hdj).fderiv
    change fderiv ℝ s x = _ at h1
    rw [h1] at h0
    simpa using h0
  have hH_zero : ∀ x ∈ ball x₀ r, ∀ i j k : Fin N,
      H i x (stdBasis N k) (stdBasis N j) = 0 := by
    intro x hx i j k
    have e1 := hH_sum x hx i j k
    have e2 := hH_sum x hx i k j
    have e3 := hH_sum x hx j k i
    have s1 : H i x (stdBasis N j) (stdBasis N k) = H i x (stdBasis N k) (stdBasis N j) :=
      hH_sym i x _ _
    have s2 : H j x (stdBasis N i) (stdBasis N k) = H j x (stdBasis N k) (stdBasis N i) :=
      hH_sym j x _ _
    have s3 : H k x (stdBasis N i) (stdBasis N j) = H k x (stdBasis N j) (stdBasis N i) :=
      hH_sym k x _ _
    linarith
  have hD_const : ∀ x ∈ ball x₀ r, ∀ i j : Fin N,
      D i x (stdBasis N j) = D i x₀ (stdBasis N j) := by
    intro x hx i j
    let g : Eucl N → ℝ := fun y => D i y (stdBasis N j)
    have hg_diff : ∀ y ∈ ball x₀ r, DifferentiableAt ℝ g y := fun y _ =>
      ((ContinuousLinearMap.apply ℝ ℝ (stdBasis N j)).differentiableAt).comp y
        ((hD_diff i).differentiable one_ne_zero y)
    have hg_zero : ∀ y ∈ ball x₀ r, fderiv ℝ g y = 0 := by
      intro y hy
      have hd : HasFDerivAt g ((ContinuousLinearMap.apply ℝ ℝ (stdBasis N j)).comp (H i y)) y :=
        (ContinuousLinearMap.apply ℝ ℝ (stdBasis N j)).hasFDerivAt.comp y
          ((hD_diff i).differentiable one_ne_zero y).hasFDerivAt
      rw [hd.fderiv]
      ext v
      have hv : v = ∑ k : Fin N, v k • stdBasis N k := by
        ext m
        have hsm : (∑ k : Fin N, v k • stdBasis N k) m =
            ∑ k : Fin N, v k * (if m = k then (1 : ℝ) else 0) := by
          let pm : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj m
          change pm (∑ k : Fin N, v k • stdBasis N k) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change v k * (EuclideanSpace.single k (1 : ℝ)) m = _
          rw [PiLp.single_apply]
        rw [hsm]
        simp
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hH_zero y hy i j k]
    have hg_do : DifferentiableOn ℝ g (ball x₀ r) := fun y hy =>
      (hg_diff y hy).differentiableWithinAt
    exact (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero hg_do
      (fun y hy => by rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hy) (hg_diff y hy),
        hg_zero y hy]) hx (mem_ball_self hr)
  let A : Matrix (Fin N) (Fin N) ℝ := fun i j => D i x₀ (stdBasis N j)
  have hA : A.transpose = -A := by
    ext i j
    change D j x₀ (stdBasis N i) = -D i x₀ (stdBasis N j)
    have h0 : D i x₀ (stdBasis N j) + D j x₀ (stdBasis N i) = 0 := hsym x₀ (mem_ball_self hr) i j
    linarith
  let b : Eucl N := (toE N)
    (fun i => w x₀ i - A.mulVec (fun j => x₀ j) i)
  refine ⟨A, b, hA, fun x hx => ?_⟩
  ext i
  let q : Eucl N → ℝ := fun y => w y i - (∑ j : Fin N, A i j * y j)
  have hq_diff : ∀ y : Eucl N, HasFDerivAt q
      (D i y - ∑ j : Fin N, A i j • (eproj N j)) y := by
    intro y
    have h1 := (((cd_coord hw i).of_le one_le_two).differentiable one_ne_zero y).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Eucl N => ∑ j : Fin N, A i j * z j)
        (∑ j : Fin N, A i j • (eproj N j)) y := by
      exact HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        ((eproj N j).hasFDerivAt.const_mul (A i j))
    exact h1.sub h2
  have hq_zero : ∀ y ∈ ball x₀ r, fderiv ℝ q y = 0 := by
    intro y hy
    rw [(hq_diff y).fderiv]
    ext v
    have hv : v = ∑ k : Fin N, v k • stdBasis N k := by
      ext m
      let pm : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj m
      change v m = pm (∑ k : Fin N, v k • stdBasis N k)
      rw [map_sum]
      have : ∑ k : Fin N, pm (v k • stdBasis N k) =
          ∑ k : Fin N, v k * (if m = k then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        change v k * (EuclideanSpace.single k (1 : ℝ)) m = _
        rw [PiLp.single_apply]
      rw [this]; simp
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hval : ∀ j : Fin N, (eproj N j) (stdBasis N k) =
        if j = k then 1 else 0 := fun j => by
      change (EuclideanSpace.single k (1 : ℝ)) j = _
      rw [PiLp.single_apply, eq_comm]
    have hkill : (D i y - ∑ j : Fin N, A i j • (eproj N j))
        (stdBasis N k) = 0 := by
      have happ : (D i y - ∑ j : Fin N, A i j • (eproj N j))
          (stdBasis N k) = D i y (stdBasis N k) -
            ∑ j : Fin N, A i j * (eproj N j) (stdBasis N k) := by
        simp
      rw [happ]
      simp only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact sub_eq_zero.mpr (hD_const y hy i k)
    simp [hkill]
  have hq_eq : q x = q x₀ := by
    have hq_do : DifferentiableOn ℝ q (ball x₀ r) := fun y _ =>
      (hq_diff y).differentiableAt.differentiableWithinAt
    exact (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero hq_do
      (fun y hy => by rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hy)
        (hq_diff y).differentiableAt,
        hq_zero y hy]) hx (mem_ball_self hr)
  change w x i - ∑ j : Fin N, A i j * x j = w x₀ i - ∑ j : Fin N, A i j * x₀ j at hq_eq
  change w x i = (∑ j : Fin N, A i j * x j) + (w x₀ i - ∑ j : Fin N, A i j * x₀ j)
  linarith

lemma aff_eq_ball {N : ℕ} {x₀ : Eucl N} {r : ℝ} (hr : 0 < r)
    {A₁ A₂ : Matrix (Fin N) (Fin N) ℝ} {b₁ b₂ : Eucl N}
    (h : ∀ᵐ x ∂(volume.restrict (ball x₀ r)),
      killingField N A₁ b₁ x = killingField N A₂ b₂ x) :
    A₁ = A₂ ∧ b₁ = b₂ := by
  have hc1 : Continuous (killingField N A₁ b₁) := by
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (EuclideanSpace.proj j).continuous).add continuous_const
  have hc2 : Continuous (killingField N A₂ b₂) := by
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (EuclideanSpace.proj j).continuous).add continuous_const
  have hpt : ∀ x ∈ ball x₀ r, killingField N A₁ b₁ x = killingField N A₂ b₂ x :=
    Measure.eqOn_open_of_ae_eq h isOpen_ball hc1.continuousOn hc2.continuousOn
  have h0 := hpt x₀ (mem_ball_self hr)
  have hA : A₁ = A₂ := by
    ext i j
    let t : ℝ := r / 2
    have ht : 0 < t := half_pos hr
    have hmem : x₀ + t • stdBasis N j ∈ ball x₀ r := by
      simp only [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le,
        stdBasis, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hr
    have h1 := congr_arg (fun v : Eucl N => v i) (hpt (x₀ + t • stdBasis N j) hmem)
    have h2 := congr_arg (fun v : Eucl N => v i) h0
    have hexp : ∀ B : Matrix (Fin N) (Fin N) ℝ,
        B.mulVec (fun k => (x₀ + t • stdBasis N j) k) i =
          B.mulVec (fun k => x₀ k) i + t * B i j := by
      intro B
      simp only [Matrix.mulVec, dotProduct]
      have hcoord : ∀ k : Fin N, (x₀ + t • stdBasis N j) k =
          x₀ k + t * (if k = j then 1 else 0) := fun k => by
        change x₀ k + t * (EuclideanSpace.single j (1 : ℝ)) k = _
        rw [PiLp.single_apply]
      simp_rw [hcoord, mul_add, Finset.sum_add_distrib]
      have hs : ∑ k : Fin N, B i k * (t * if k = j then 1 else 0) = t * B i j := by
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro k _ hk; simp [hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hs]
    change A₁.mulVec (fun k => (x₀ + t • stdBasis N j) k) i + b₁ i =
      A₂.mulVec (fun k => (x₀ + t • stdBasis N j) k) i + b₂ i at h1
    change A₁.mulVec (fun k => x₀ k) i + b₁ i = A₂.mulVec (fun k => x₀ k) i + b₂ i at h2
    rw [hexp A₁, hexp A₂] at h1
    have hsub : t * A₁ i j = t * A₂ i j := by linarith
    exact mul_left_cancel₀ ht.ne' hsub
  subst hA
  refine ⟨rfl, ?_⟩
  ext i
  have h2 := congr_arg (fun v : Eucl N => v i) h0
  change A₁.mulVec _ i + b₁ i = A₁.mulVec _ i + b₂ i at h2
  linarith

lemma aff_closed {N : ℕ} {x₀ : Eucl N} {r : ℝ} (hr : 0 < r)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (b : ℕ → Eucl N) (w : Eucl N → Eucl N)
    (hA : ∀ n, (A n).transpose = -A n)
    (hlim : ∀ᵐ x ∂(volume.restrict (ball x₀ r)),
      Tendsto (fun n => killingField N (A n) (b n) x) atTop (𝓝 (w x))) :
    ∃ (A₀ : Matrix (Fin N) (Fin N) ℝ) (b₀ : Eucl N),
      A₀.transpose = -A₀ ∧
        ∀ᵐ x ∂(volume.restrict (ball x₀ r)), w x = killingField N A₀ b₀ x := by
  let S : Set (Eucl N) := {x ∈ ball x₀ r |
    Tendsto (fun n => killingField N (A n) (b n) x) atTop (𝓝 (w x))}
  have hS_full : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), x ∈ S := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hlim] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hpos_ball : ∀ (c : Eucl N) (δ : ℝ), 0 < δ → ball c δ ⊆ ball x₀ r →
      ∃ y ∈ ball c δ, y ∈ S := by
    intro c δ hδ hsub
    by_contra hno
    have hnull : volume (ball c δ) = 0 := by
      have h1 : volume.restrict (ball x₀ r) Sᶜ = 0 := ae_iff.mp hS_full
      have h2 : ball c δ ⊆ Sᶜ := fun y hy hys => hno ⟨y, hy, hys⟩
      have h3 : volume.restrict (ball x₀ r) (ball c δ) = 0 :=
        measure_mono_null h2 h1
      rwa [Measure.restrict_apply isOpen_ball.measurableSet,
        inter_eq_self_of_subset_left hsub] at h3
    exact (measure_ball_pos volume c hδ).ne' hnull
  let ε : ℝ := r / 4
  have hε : 0 < ε := by positivity
  obtain ⟨p₀, hp₀_ball,
    hp₀_S⟩ := hpos_ball x₀ ε hε (ball_subset_ball (by change r / 4 ≤ r; linarith))
  let V := (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)
  have hex_pts : ∀ j : Fin N, ∃ p ∈ ball (p₀ + (2 * ε) • stdBasis N j) (ε / (2 * (N + 1 : ℝ))),
      p ∈ S := by
    intro j
    have hδ : 0 < ε / (2 * (N + 1 : ℝ)) := by positivity
    refine hpos_ball _ _ hδ fun y hy => ?_
    rw [mem_ball] at hy hp₀_ball ⊢
    have h1 : dist (p₀ + (2 * ε) • stdBasis N j) x₀ < 3 * ε := by
      calc dist (p₀ + (2 * ε) • stdBasis N j) x₀
          ≤ dist (p₀ + (2 * ε) • stdBasis N j) p₀ + dist p₀ x₀ := dist_triangle _ _ _
        _ < 2 * ε + ε := by
            have hd : dist (p₀ + (2 * ε) • stdBasis N j) p₀ = 2 * ε := by
              rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ε),
                stdBasis, PiLp.norm_single, norm_one, mul_one]
            linarith
        _ = 3 * ε := by ring
    have h2 : ε / (2 * (N + 1 : ℝ)) ≤ ε :=
      div_le_self hε.le (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
    have htr := dist_triangle y (p₀ + (2 * ε) • stdBasis N j) x₀
    have heps : ε = r / 4 := rfl; linarith
  choose p hp_ball hp_S using hex_pts
  let M : Matrix (Fin N) (Fin N) ℝ := fun k j => (p j k - p₀ k) / (2 * ε)
  have hM_close : ∀ k j : Fin N, |M k j - (1 : Matrix (Fin N) (Fin N) ℝ) k j| <
      1 / (2 * (N + 1 : ℝ)) := by
    intro k j
    have hd : ‖p j - (p₀ + (2 * ε) • stdBasis N j)‖ < ε / (2 * (N + 1 : ℝ)) := by
      simpa [dist_eq_norm] using hp_ball j
    have hk : |(p j - (p₀ + (2 * ε) • stdBasis N j)) k| ≤
        ‖p j - (p₀ + (2 * ε) • stdBasis N j)‖ :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p j - (p₀ +
        (2 * ε) • stdBasis N j)) k)
    have hlt : |(p j - (p₀ + (2 * ε) • stdBasis N j)) k| < ε / (2 * (N + 1 : ℝ)) :=
      lt_of_le_of_lt hk hd
    have hid : M k j - (1 : Matrix (Fin N) (Fin N) ℝ) k j =
        ((p j - (p₀ + (2 * ε) • stdBasis N j)) k) / (2 * ε) := by
      have hcoord : (p j - (p₀ + (2 * ε) • stdBasis N j)) k =
          p j k - p₀ k - (2 * ε) * (if k = j then 1 else 0) := by
        change p j k - (p₀ k + (2 * ε) * (EuclideanSpace.single j (1 : ℝ)) k) = _
        rw [PiLp.single_apply]; ring
      rw [hcoord]
      have h2e : 2 * ε ≠ 0 := by positivity
      by_cases hkj : k = j
      · subst hkj; simp only [M, Matrix.one_apply_eq, if_true, mul_one]; field_simp
      · simp only [M, Matrix.one_apply_ne hkj, if_neg hkj, mul_zero, sub_zero]
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * ε)]
    calc |(p j - (p₀ + (2 * ε) • stdBasis N j)) k| / (2 * ε)
        < (ε / (2 * (N + 1 : ℝ))) / (2 * ε) := by gcongr
      _ = 1 / (4 * (N + 1 : ℝ)) := by field_simp; ring
      _ < 1 / (2 * (N + 1 : ℝ)) := by
          have hNp : (0 : ℝ) < N + 1 := by positivity
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hM_ker : ∀ v : Fin N → ℝ, M.vecMul v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    have hne' : ∃ k : Fin N, v k ≠ 0 := Function.ne_iff.mp hne
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|)
      ⟨hne'.choose, Finset.mem_univ _⟩
    have hvk_pos : 0 < |v k₀| :=
      lt_of_lt_of_le (abs_pos.mpr hne'.choose_spec) (hk₀ _ (Finset.mem_univ _))
    have hzero := congr_fun hv k₀
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hzero
    have hdecomp : v k₀ = -(∑ k : Fin N, v k * (M k k₀ - (1 : Matrix (Fin N) (Fin N) ℝ) k k₀)) := by
      have h1 : ∑ k : Fin N, v k * (1 : Matrix (Fin N) (Fin N) ℝ) k k₀ = v k₀ := by
        simp [Matrix.one_apply]
      have h2 : ∑ k : Fin N, v k * (M k k₀ - (1 : Matrix (Fin N) (Fin N) ℝ) k k₀) =
          (∑ k : Fin N, v k * M k k₀) - ∑ k : Fin N, v k * (1 : Matrix (Fin N) (Fin N) ℝ) k k₀ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have habs : |v k₀| ≤ (N : ℝ) * (|v k₀| * (1 / (2 * (N + 1 : ℝ)))) := by
      calc |v k₀| = |∑ k : Fin N, v k * (M k k₀ - (1 : Matrix (Fin N) (Fin N) ℝ) k k₀)| := by
            rw [hdecomp, abs_neg]
        _ ≤ ∑ k : Fin N, |v k| * |M k k₀ - (1 : Matrix (Fin N) (Fin N) ℝ) k k₀| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq
              (Finset.sum_congr rfl fun k _ => abs_mul _ _))
        _ ≤ ∑ _k : Fin N, |v k₀| * (1 / (2 * (N + 1 : ℝ))) :=
            Finset.sum_le_sum fun k _ => mul_le_mul (hk₀ k (Finset.mem_univ k))
              (hM_close k k₀).le (abs_nonneg _) hvk_pos.le
        _ = (N : ℝ) * (|v k₀| * (1 / (2 * (N + 1 : ℝ)))) := by simp
    have hfrac : (N : ℝ) / (2 * (N + 1 : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have : |v k₀| < |v k₀| := by
      calc |v k₀| ≤ |v k₀| * ((N : ℝ) / (2 * (N + 1 : ℝ))) := by
            linarith [show (N : ℝ) * (|v k₀| * (1 / (2 * (N + 1 : ℝ)))) =
              |v k₀| * ((N : ℝ) / (2 * (N + 1 : ℝ))) by ring]
        _ < |v k₀| * 1 := mul_lt_mul_of_pos_left hfrac hvk_pos
        _ = |v k₀| := mul_one _
    exact lt_irrefl _ this
  have hM_mulVec_ker : ∀ v : Fin N → ℝ, M.mulVec v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|)
      ⟨j₀, Finset.mem_univ j₀⟩
    have hvk_pos : 0 < |v k₀| :=
      lt_of_lt_of_le (abs_pos.mpr hj₀) (hk₀ j₀ (Finset.mem_univ j₀))
    have hzero := congr_fun hv k₀
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hzero
    have hdecomp : v k₀ = -(∑ j : Fin N, (M k₀ j - (1 : Matrix (Fin N) (Fin N) ℝ) k₀ j) * v j) := by
      have h1 : ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) k₀ j * v j = v k₀ := by
        simp [Matrix.one_apply]
      have h2 : ∑ j : Fin N, (M k₀ j - (1 : Matrix (Fin N) (Fin N) ℝ) k₀ j) * v j =
          (∑ j : Fin N, M k₀ j * v j) - ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) k₀ j * v j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    have habs : |v k₀| ≤ (N : ℝ) * (|v k₀| * (1 / (2 * (N + 1 : ℝ)))) := by
      calc |v k₀| = |∑ j : Fin N, (M k₀ j - (1 : Matrix (Fin N) (Fin N) ℝ) k₀ j) * v j| := by
            rw [hdecomp, abs_neg]
        _ ≤ ∑ j : Fin N, |M k₀ j - (1 : Matrix (Fin N) (Fin N) ℝ) k₀ j| * |v j| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))
        _ ≤ ∑ _j : Fin N, |v k₀| * (1 / (2 * (N + 1 : ℝ))) :=
            Finset.sum_le_sum fun j _ => by
              rw [mul_comm |v k₀|]
              exact mul_le_mul (hM_close k₀ j).le (hk₀ j (Finset.mem_univ j))
                (abs_nonneg _) (by positivity)
        _ = (N : ℝ) * (|v k₀| * (1 / (2 * (N + 1 : ℝ)))) := by simp
    have hfrac : (N : ℝ) / (2 * (N + 1 : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact lt_irrefl |v k₀| (lt_of_le_of_lt
      (by linarith [show (N : ℝ) * (|v k₀| * (1 / (2 * (N + 1 : ℝ)))) =
        |v k₀| * ((N : ℝ) / (2 * (N + 1 : ℝ))) by ring] :
        |v k₀| ≤ |v k₀| * ((N : ℝ) / (2 * (N + 1 : ℝ))))
      (by simpa using mul_lt_mul_of_pos_left hfrac hvk_pos))
  let _ := hM_ker
  let Lmap : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.mulVecLin M
  have hLinj : Function.Injective Lmap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun v hv => hM_mulVec_ker v hv
  have hLsurj : Function.Surjective Lmap := LinearMap.injective_iff_surjective.mp hLinj
  choose rcol hrcol using fun j : Fin N => hLsurj (Pi.single j 1)
  let Rmat : Matrix (Fin N) (Fin N) ℝ := fun k j => rcol j k
  have hMR : ∀ (B : Matrix (Fin N) (Fin N) ℝ) (i m : Fin N),
      ∑ j : Fin N, ((B * M) i j) * Rmat j m = B i m := by
    intro B i m
    have h1 : ∑ j : Fin N, ((B * M) i j) * Rmat j m =
        ∑ k : Fin N, B i k * (M.mulVec (rcol m) k) := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Rmat, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hrm : M.mulVec (rcol m) = Pi.single m 1 := hrcol m
    rw [Finset.sum_eq_single m]
    · rw [hrm, Pi.single_eq_same, mul_one]
    · intro k _ hk; rw [hrm, Pi.single_eq_of_ne hk, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hBM_lim : ∀ i j : Fin N,
      Tendsto (fun n => (A n * M) i j) atTop (𝓝 ((w (p j) i - w p₀ i) / (2 * ε))) := by
    intro i j
    have hid : ∀ n, (A n * M) i j =
        (killingField N (A n) (b n) (p j) i - killingField N (A n) (b n) p₀ i) / (2 * ε) := by
      intro n
      change ∑ k : Fin N, A n i k * ((p j k - p₀ k) / (2 * ε)) =
        (((∑ k : Fin N, A n i k * p j k) + b n i) -
          ((∑ k : Fin N, A n i k * p₀ k) + b n i)) / (2 * ε)
      rw [show (((∑ k : Fin N, A n i k * p j k) + b n i) -
          ((∑ k : Fin N, A n i k * p₀ k) + b n i)) =
          ∑ k : Fin N, A n i k * (p j k - p₀ k) by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hid]
    have h1 : Tendsto (fun n => killingField N (A n) (b n) (p j) i) atTop (𝓝 (w (p j) i)) :=
      ((EuclideanSpace.proj i).continuous.tendsto _).comp (hp_S j).2
    have h2 : Tendsto (fun n => killingField N (A n) (b n) p₀ i) atTop (𝓝 (w p₀ i)) :=
      ((EuclideanSpace.proj i).continuous.tendsto _).comp hp₀_S.2
    exact (h1.sub h2).div_const (2 * ε)
  let A₀ : Matrix (Fin N) (Fin N) ℝ :=
    fun i m => ∑ j : Fin N, ((w (p j) i - w p₀ i) / (2 * ε)) * Rmat j m
  have hA_lim : ∀ i m : Fin N, Tendsto (fun n => A n i m) atTop (𝓝 (A₀ i m)) := by
    intro i m
    have := tendsto_finsetSum Finset.univ fun j _ => (hBM_lim i j).mul_const (Rmat j m)
    simpa only [hMR _ i m] using this
  have hA₀_skew : A₀.transpose = -A₀ := by
    ext i m
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    have h1 : Tendsto (fun n => A n m i) atTop (𝓝 (A₀ m i)) := hA_lim m i
    have h2 : Tendsto (fun n => A n m i) atTop (𝓝 (-A₀ i m)) := by
      have hsk : ∀ n, A n m i = -A n i m := fun n => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hA n) i) m
      simpa [hsk] using (hA_lim i m).neg
    exact tendsto_nhds_unique h1 h2
  let b₀ : Eucl N := (toE N)
    (fun i => w p₀ i - ∑ k : Fin N, A₀ i k * p₀ k)
  have hb_lim : ∀ i : Fin N, Tendsto (fun n => b n i) atTop (𝓝 (b₀ i)) := by
    intro i
    have hid : ∀ n, b n i =
        killingField N (A n) (b n) p₀ i - ∑ k : Fin N, A n i k * p₀ k := fun n => by
      change b n i = ((∑ k : Fin N, A n i k * p₀ k) + b n i) - ∑ k : Fin N, A n i k * p₀ k
      ring
    simp_rw [hid]
    have h1 := ((EuclideanSpace.proj i).continuous.tendsto _).comp hp₀_S.2
    have h2 := tendsto_finsetSum Finset.univ fun k _ => (hA_lim i k).mul_const (p₀ k)
    exact h1.sub h2
  refine ⟨A₀, b₀, hA₀_skew, ?_⟩
  filter_upwards [hS_full] with x hx
  have hk_lim : Tendsto (fun n => killingField N (A n) (b n) x) atTop
      (𝓝 (killingField N A₀ b₀ x)) := by
    refine ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr fun i => ?_)
    exact (tendsto_finsetSum Finset.univ fun k _ => (hA_lim i k).mul_const (x k)).add (hb_lim i)
  exact tendsto_nhds_unique hx.2 hk_lim

/-- Standard smooth bump sequence centered at `0 ∈ ℝ^N` with outer radius `r₀ / (n + 1)`. -/
private noncomputable def stdBumpSeq (N : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) (n : ℕ) :
    ContDiffBump (0 : Eucl N) where
  rIn := r₀ / (2 * (n + 1 : ℝ))
  rOut := r₀ / (n + 1 : ℝ)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hpos : 0 < r₀ / (n + 1 : ℝ) := by positivity
    rw [show r₀ / (2 * ((n : ℝ) + 1)) = (r₀ / ((n : ℝ) + 1)) / 2 by field_simp]
    exact half_lt_self hpos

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
  constructor
  · rintro ⟨hw_f_loc, hw_f_ker⟩
    have hlocal : ∀ (x₀ : Eucl N) (r : ℝ), 0 < r → closedBall x₀ (2 * r) ⊆ Ω →
        ∃ (A : Matrix (Fin N) (Fin N) ℝ) (b : Eucl N),
          A.transpose = -A ∧
            ∀ᵐ x ∂(volume.restrict (ball x₀ r)), w x = killingField N A b x := by
      intro x₀ r hr hcb
      let w₀ : Eucl N → Eucl N := indicator (closedBall x₀ (2 * r)) w
      have hw₀_int : Integrable w₀ volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (hw_f_loc.integrableOn_compact_subset hcb (isCompact_closedBall x₀ (2 * r)))
      let φseq := stdBumpSeq N (r / 2) (half_pos hr)
      let ρ : ℕ → Eucl N → ℝ := fun n => (φseq n).normed volume
      let wm : ℕ → Eucl N → Eucl N := fun n =>
        convolution (ρ n) w₀ (ContinuousLinearMap.lsmul ℝ ℝ) volume
      have hρ_cd : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => (φseq n).contDiff_normed
      have hρ_cs : ∀ n, HasCompactSupport (ρ n) := fun n => (φseq n).hasCompactSupport_normed
      have hρ_rOut : ∀ n, (φseq n).rOut ≤ r / 2 := fun n => by
        change (r / 2) / (n + 1 : ℝ) ≤ r / 2
        exact div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hw_cd : ∀ n, ContDiff ℝ 2 (wm n) := fun n =>
        ((hρ_cs n).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
          (hρ_cd n) hw₀_int.locallyIntegrable).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hw_sym : ∀ n, ∀ x ∈ ball x₀ r, ∀ i j : Fin N,
          fderiv ℝ (fun y => wm n y i) x (stdBasis N j) +
            fderiv ℝ (fun y => wm n y j) x (stdBasis N i) = 0 := by
        intro n x hx i j
        have hsub_supp : closedBall x (φseq n).rOut ⊆ ball x₀ (2 * r) := by
          intro y hy
          rw [mem_closedBall] at hy
          rw [mem_ball] at hx ⊢
          linarith [dist_triangle y x x₀, hρ_rOut n]
        let η : Eucl N → ℝ := fun y => ρ n (x - y)
        have hη_cd : ContDiff ℝ ∞ η := (hρ_cd n).comp (contDiff_const.sub contDiff_id)
        have hη_ts : tsupport η ⊆ closedBall x (φseq n).rOut := by
          refine closure_minimal (fun y hy => ?_) isClosed_closedBall
          rw [Function.mem_support] at hy
          have hmem : x - y ∈ Function.support (ρ n) := hy
          rw [(φseq n).support_normed_eq, mem_ball, dist_zero_right] at hmem
          rw [mem_closedBall, dist_comm, dist_eq_norm]
          exact hmem.le
        have hη_cs : HasCompactSupport η :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x _)
            (Subset.trans subset_closure hη_ts)
        have hη_Ω : tsupport η ⊆ Ω :=
          Subset.trans hη_ts (Subset.trans hsub_supp (Subset.trans ball_subset_closedBall hcb))
        let E : Matrix (Fin N) (Fin N) ℝ := fun a b =>
          (if a = i ∧ b = j then (1 : ℝ) else 0) + (if a = j ∧ b = i then (1 : ℝ) else 0)
        have hE_sym : E.transpose = E := by
          ext a b
          change (if b = i ∧ a = j then (1 : ℝ) else 0) + (if b = j ∧ a = i then (1 : ℝ) else 0) =
            (if a = i ∧ b = j then (1 : ℝ) else 0) + (if a = j ∧ b = i then (1 : ℝ) else 0)
          have e1 : (if b = i ∧ a = j then (1 : ℝ) else 0) =
              if a = j ∧ b = i then (1 : ℝ) else 0 := if_congr and_comm rfl rfl
          have e2 : (if b = j ∧ a = i then (1 : ℝ) else 0) =
              if a = i ∧ b = j then (1 : ℝ) else 0 := if_congr and_comm rfl rfl
          rw [e1, e2, add_comm]
        let Φ : Eucl N → Matrix (Fin N) (Fin N) ℝ := fun y => η y • E
        have hΦ_cd : ∀ a b_idx : Fin N, ContDiff ℝ ∞ (fun y => Φ y a b_idx) := fun a b_idx =>
          hη_cd.mul contDiff_const
        have hΦ_cs : ∀ a b_idx : Fin N, HasCompactSupport (fun y => Φ y a b_idx) := fun _ _ =>
          hη_cs.mul_right
        have hΦ_ts : ∀ a b_idx : Fin N, tsupport (fun y => Φ y a b_idx) ⊆ Ω := fun _ _ =>
          Subset.trans (tsupport_mul_subset_left (f := η) (g := fun _ => E _ _)) hη_Ω
        have hΦ_sym : ∀ y, (Φ y).transpose = Φ y := fun y => by
          simp [Φ, Matrix.transpose_smul, hE_sym]
        have htest := hw_f_ker Φ hΦ_cd hΦ_cs hΦ_ts hΦ_sym
        have hderiv_w : ∀ (a b_idx : Fin N),
            fderiv ℝ (fun z => wm n z a) x (stdBasis N b_idx) =
              -∫ y in Ω, w y a * fderiv ℝ η y (stdBasis N b_idx) := by
          intro a b_idx
          let Lsm : ℝ →L[ℝ] Eucl N →L[ℝ] Eucl N := ContinuousLinearMap.lsmul ℝ ℝ
          have hfd := (hρ_cs n).hasFDerivAt_convolution_left Lsm
            ((hρ_cd n).of_le le_top₁) hw₀_int.locallyIntegrable x
          let pa : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj a
          have hfa := pa.hasFDerivAt.comp x hfd
          change fderiv ℝ (pa ∘ wm n) x (stdBasis N b_idx) = _
          rw [hfa.fderiv]
          let evalCLM : (Eucl N →L[ℝ] Eucl N) →L[ℝ] ℝ :=
            pa.comp (ContinuousLinearMap.apply ℝ (Eucl N) (stdBasis N b_idx))
          have hconv_apply : (pa.comp (convolution (fderiv ℝ (ρ n)) w₀
              (ContinuousLinearMap.precompL (Eucl N) Lsm) volume x)) (stdBasis N b_idx) =
              ∫ t : Eucl N, fderiv ℝ (ρ n) (x - t) (stdBasis N b_idx) * w₀ t a := by
            change evalCLM (∫ s_v : Eucl N,
              (ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (w₀ (x - s_v))) = _
            have hint_c : Integrable (fun s_v : Eucl N =>
                (ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (w₀ (x - s_v)))
                volume :=
              ((hρ_cs n).fderiv ℝ).convolutionExists_left
                (ContinuousLinearMap.precompL (Eucl N) Lsm)
                (((hρ_cd n).of_le le_top₁).continuous_fderiv one_ne_zero)
                hw₀_int.locallyIntegrable x
            rw [← ContinuousLinearMap.integral_comp_comm evalCLM hint_c]
            have hsub := integral_sub_left_eq_self
              (fun t : Eucl N => fderiv ℝ (ρ n) (x - t) (stdBasis N b_idx) * w₀ t a) volume x
            have heval : ∫ s_v : Eucl N,
                evalCLM ((ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v)
                  (w₀ (x - s_v))) =
                ∫ s_v : Eucl N, fderiv ℝ (ρ n) s_v (stdBasis N b_idx) * w₀ (x - s_v) a :=
              integral_congr_ae (Eventually.of_forall fun _ => rfl)
            rw [heval]
            have hsub' : ∫ s_v : Eucl N,
                fderiv ℝ (ρ n) (x - (x - s_v)) (stdBasis N b_idx) * w₀ (x - s_v) a =
                ∫ t : Eucl N, fderiv ℝ (ρ n) (x - t) (stdBasis N b_idx) * w₀ t a := hsub
            simpa only [sub_sub_cancel] using hsub'
          rw [hconv_apply]
          have hη_fd : ∀ y : Eucl N,
              fderiv ℝ η y (stdBasis N b_idx) = -fderiv ℝ (ρ n) (x - y) (stdBasis N b_idx) := by
            intro y
            have hd1 := (((hρ_cd n).of_le le_top₁).differentiable one_ne_zero (x - y)).hasFDerivAt
            have hd2 : HasFDerivAt (fun z : Eucl N => x - z)
                (0 - ContinuousLinearMap.id ℝ (Eucl N)) y :=
              (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
            have hdc : HasFDerivAt η (fderiv ℝ (ρ n) (x - y) ∘L
                (0 - ContinuousLinearMap.id ℝ (Eucl N))) y := hd1.comp y hd2
            rw [hdc.fderiv]
            simp
          rw [← integral_neg]
          symm
          rw [setInt_tsupp hΩ_open.measurableSet fun y hy => by
            have hny : y ∉ tsupport η := fun hm => hy (hη_Ω hm)
            have hz : η =ᶠ[𝓝 y] 0 := by
              filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hny] with z hz
              exact image_eq_zero_of_notMem_tsupport hz
            dsimp only; rw [hz.fderiv_eq]; simp]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [hη_fd y]
          by_cases hy : y ∈ closedBall x₀ (2 * r)
          · simp only [w₀, indicator_of_mem hy]; ring
          · have hny : x - y ∉ tsupport (ρ n) := by
              intro hm
              apply hy
              refine ball_subset_closedBall (hsub_supp ?_)
              have : x - y ∈ closedBall 0 (φseq n).rOut :=
                closure_minimal (by rw [(φseq n).support_normed_eq]; exact ball_subset_closedBall)
                  isClosed_closedBall hm
              simpa [mem_closedBall, dist_comm, dist_eq_norm] using this
            have hz : ρ n =ᶠ[𝓝 (x - y)] 0 := by
              filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hny] with z hz
              exact image_eq_zero_of_notMem_tsupport hz
            rw [hz.fderiv_eq]; simp
        have hsum_eq : ∀ y : Eucl N, ∑ a : Fin N, w y a * matrixDivergence N Φ y a =
            w y i * fderiv ℝ η y (stdBasis N j) + w y j * fderiv ℝ η y (stdBasis N i) := by
          intro y
          have hmd : ∀ a b_idx : Fin N,
              fderiv ℝ (fun z => Φ z a b_idx) y (stdBasis N b_idx) =
                E a b_idx * fderiv ℝ η y (stdBasis N b_idx) := by
            intro a b_idx
            have hfn : (fun z => Φ z a b_idx) = fun z => E a b_idx * η z := by
              ext z; simp [Φ, mul_comm]
            rw [hfn]
            have hd := ((hη_cd.of_le le_top₁).differentiable
              one_ne_zero y).hasFDerivAt.const_mul (E a b_idx)
            rw [hd.fderiv]; simp
          simp only [matrixDivergence, hmd, E, add_mul, Finset.sum_add_distrib, mul_add]
          have hsingle : ∀ p q : Fin N,
              ∑ a : Fin N, w y a * ∑ b_idx : Fin N,
                (if a = p ∧ b_idx = q then (1 : ℝ) else 0) * fderiv ℝ η y (stdBasis N b_idx) =
                w y p * fderiv ℝ η y (stdBasis N q) := by
            intro p q
            rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single q]
              · simp
              · intro b_idx _ hb; simp [hb]
              · intro hq; exact absurd (Finset.mem_univ q) hq
            · intro a _ ha; simp [ha]
            · intro hp; exact absurd (Finset.mem_univ p) hp
          rw [hsingle i j, hsingle j i]
        simp_rw [hsum_eq] at htest
        have hint_ab : ∀ a b_idx : Fin N,
            IntegrableOn (fun y => w y a * fderiv ℝ η y (stdBasis N b_idx)) Ω volume := by
          intro a b_idx
          have hd_cont : Continuous (fun y => fderiv ℝ η y (stdBasis N b_idx)) :=
            (((hη_cd.of_le le_top₁).continuous_fderiv
              one_ne_zero).clm_apply continuous_const)
          have hd_cs : HasCompactSupport (fun y => fderiv ℝ η y (stdBasis N b_idx)) :=
            (hη_cs.fderiv ℝ).comp_left (g := fun L : Eucl N →L[ℝ] ℝ => L (stdBasis N b_idx)) rfl
          have hd_ts : tsupport (fun y => fderiv ℝ η y (stdBasis N b_idx)) ⊆ Ω :=
            Subset.trans (Subset.trans (tsupport_comp_subset (g :=
              fun L : Eucl N →L[ℝ] ℝ => L (stdBasis N b_idx)) rfl _)
              (tsupport_fderiv_subset ℝ)) hη_Ω
          obtain ⟨M, hM⟩ := hd_cs.exists_bound_of_continuous hd_cont
          have hK := hw_f_loc.integrableOn_compact_subset hη_Ω hη_cs.isCompact
          have hKi : IntegrableOn (fun y => w y a * fderiv ℝ η y (stdBasis N b_idx))
              (tsupport η) volume := by
            refine (hK.norm.const_mul M).mono'
              (((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable
                hK.aestronglyMeasurable).mul hd_cont.aestronglyMeasurable)
              (Eventually.of_forall fun y => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            calc |w y a| * |fderiv ℝ η y (stdBasis N b_idx)|
                ≤ ‖w y‖ * M :=
                  mul_le_mul ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w y) a))
                  (hM y)
                    (abs_nonneg _) (norm_nonneg _)
              _ = M * ‖w y‖ := mul_comm _ _
          have hind : indicator (tsupport η)
              (fun y => w y a * fderiv ℝ η y (stdBasis N b_idx)) =
              fun y => w y a * fderiv ℝ η y (stdBasis N b_idx) := by
            ext y
            by_cases hy : y ∈ tsupport η
            · simp [hy]
            · have hny : y ∉ tsupport (fun z => fderiv ℝ η z (stdBasis N b_idx)) := fun hm =>
                hy ((Subset.trans (tsupport_comp_subset (g :=
                  fun L : Eucl N →L[ℝ] ℝ => L (stdBasis N b_idx)) rfl _)
                  (tsupport_fderiv_subset ℝ)) hm)
              simp [hy, image_eq_zero_of_notMem_tsupport hny]
          have hglob_i : Integrable (fun y => w y a * fderiv ℝ η y (stdBasis N b_idx)) volume := by
            rw [← hind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
            exact hKi
          exact hglob_i.integrableOn
        rw [integral_add (hint_ab i j) (hint_ab j i)] at htest
        rw [hderiv_w i j, hderiv_w j i]
        linarith
      choose An bn hAn hw_eq using fun n => sm_kill_ball hr (hw_cd n) (hw_sym n)
      have hrOut_lim : Tendsto (fun n : ℕ => (φseq n).rOut) atTop (𝓝 0) := by
        change Tendsto (fun n : ℕ => (r / 2) / ((n : ℝ) + 1)) atTop (𝓝 0)
        exact tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop 1
            (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))
      have hrRatio : ∀ᶠ n : ℕ in atTop, (φseq n).rOut ≤ (2 : ℝ) * (φseq n).rIn :=
        Eventually.of_forall fun n => by
          change (r / 2) / ((n : ℝ) + 1) ≤ 2 * ((r / 2) / (2 * ((n : ℝ) + 1)))
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp
          linarith
      have hae_glob := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        hrOut_lim hrRatio hw₀_int.locallyIntegrable
      have hae_ball : ∀ᵐ x ∂(volume.restrict (ball x₀ r)),
          Tendsto (fun n => killingField N (An n) (bn n) x) atTop (𝓝 (w x)) := by
        filter_upwards [ae_restrict_of_ae hae_glob, ae_restrict_mem isOpen_ball.measurableSet]
          with x hlim hx
        have hw_fx : w₀ x = w x :=
          indicator_of_mem (ball_subset_closedBall (ball_subset_ball (by linarith : r ≤
            2 * r) hx)) _
        rw [hw_fx] at hlim
        exact hlim.congr fun n => hw_eq n x hx
      exact aff_closed hr An bn w hAn hae_ball
    have hex_ball : ∀ x ∈ Ω, ∃ r > 0, closedBall x (2 * r) ⊆ Ω := by
      intro x hx
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hΩ_open x hx
      refine ⟨δ / 3, by positivity, Subset.trans (closedBall_subset_ball (by linarith)) hsub⟩
    obtain ⟨x_base, hx_base⟩ := hΩ_conn.nonempty
    obtain ⟨r_base, hr_base, hcb_base⟩ := hex_ball x_base hx_base
    obtain ⟨A₀, b₀, hA₀, hae_base⟩ := hlocal x_base r_base hr_base hcb_base
    let U : Set (Eucl N) := {x ∈ Ω | ∃ r > 0, ball x r ⊆ Ω ∧
      ∀ᵐ y ∂(volume.restrict (ball x r)), w y = killingField N A₀ b₀ y}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      rintro x ⟨_, r, hr, hsub, hae⟩
      refine ⟨r, hr, fun z hz => ?_⟩
      have hd : dist z x < r := hz
      refine ⟨hsub hz, r - dist z x, sub_pos.mpr hd, ?_, ?_⟩
      · exact Subset.trans (ball_subset_ball' (by linarith)) hsub
      · exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hae
    have hV_open : IsOpen (Ω \ U) := by
      rw [Metric.isOpen_iff]
      rintro x ⟨hxΩ, hxU⟩
      obtain ⟨r, hr, hcb⟩ := hex_ball x hxΩ
      obtain ⟨Ax, bx, _, haex⟩ := hlocal x r hr hcb
      have hsub_r : ball x r ⊆ Ω := Subset.trans ball_subset_closedBall
        (Subset.trans (closedBall_subset_closedBall (by linarith)) hcb)
      refine ⟨r, hr, fun z hz => ⟨hsub_r hz, fun hzU => hxU ?_⟩⟩
      rcases hzU with ⟨_, rz, hrz, _, haez⟩
      let δ := min (r - dist z x) rz
      have hδ : 0 < δ := lt_min (sub_pos.mpr hz) hrz
      have hsub1 : ball z δ ⊆ ball x r :=
        ball_subset_ball' (by linarith [min_le_left (r - dist z x) rz])
      have hsub2 : ball z δ ⊆ ball z rz := ball_subset_ball (min_le_right _ _)
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub1 haex
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub2 haez
      obtain ⟨rfl, rfl⟩ := aff_eq_ball hδ
        ((h1.and h2).mono fun y ⟨hy1, hy2⟩ => hy1.symm.trans hy2)
      exact ⟨hxΩ, r, hr, hsub_r, haex⟩
    have hxb_U : x_base ∈ U := ⟨hx_base, r_base, hr_base,
      Subset.trans ball_subset_closedBall
        (Subset.trans (closedBall_subset_closedBall (by linarith)) hcb_base), hae_base⟩
    have hU_eq : Ω = U := by
      by_contra hne
      have hdiff_ne : (Ω \ U).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hemp => (fun hsub =>
          hne (Subset.antisymm hsub fun x hx => hx.1)) (Set.sdiff_eq_empty.mp hemp)
      have := hΩ_conn.isPreconnected U (Ω \ U) hU_open hV_open
        (fun x hx => by by_cases h : x ∈ U <;> simp [hx, h])
        ⟨x_base, hx_base, hxb_U⟩ ⟨hdiff_ne.some, hdiff_ne.some_mem.1, hdiff_ne.some_mem⟩
      rcases this with ⟨y, _, hyU, hyV⟩
      exact hyV.2 hyU
    refine ⟨A₀, b₀, hA₀, ?_⟩
    choose rad hrad_pos hrad_sub hrad_ae using fun x : U => x.2.2
    obtain ⟨cnt, hcnt, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : U => ball x.1 (rad x)) (fun _ => isOpen_ball)
    have hΩ_union : Ω = ⋃ x ∈ cnt, ball x.1 (rad x) := by
      rw [hcover]
      refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun x => hrad_sub x)
      rw [hU_eq] at hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
    have hnull : volume ({y ∈ Ω | w y ≠ killingField N A₀ b₀ y}) = 0 := by
      have hsub : {y ∈ Ω | w y ≠ killingField N A₀ b₀ y} ⊆
          ⋃ x ∈ cnt, {y ∈ ball x.1 (rad x) | w y ≠ killingField N A₀ b₀ y} := by
        rintro y ⟨hyΩ, hyne⟩
        rw [hΩ_union, mem_iUnion₂] at hyΩ
        rcases hyΩ with ⟨x, hxc, hyb⟩
        exact mem_iUnion₂.mpr ⟨x, hxc, hyb, hyne⟩
      refine measure_mono_null hsub ((measure_biUnion_null_iff hcnt).mpr fun x _ => ?_)
      have hae := ae_iff.mp (hrad_ae x)
      rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hae
      have hset : {y ∈ ball x.1 (rad x) | w y ≠ killingField N A₀ b₀ y} =
        {y | ¬w y = killingField N A₀ b₀ y} ∩ ball x.1 (rad x) := by ext y; simp [and_comm]
      rw [hset, hae]
    rw [ae_restrict_iff' hΩ_open.measurableSet, ae_iff]
    have hset : {a | ¬(a ∈ Ω → w a = killingField N A₀ b₀ a)} =
      {y ∈ Ω | w y ≠ killingField N A₀ b₀ y} := by
      ext y; simp [Classical.not_imp]
    rw [hset, hnull]
  · rintro ⟨A, b, hA, hae⟩
    exact kf_mem_ker hΩ_open.measurableSet hA b hae

/-! ### Distributional Constancy and Star-Shaped Dual Calibration Principle -/

/-- On any connected open set `Ω ⊂ ℝ^N`, a locally integrable scalar function whose distributional
gradient vanishes is almost everywhere constant. -/
lemma ae_eq_const_of_div_zero {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {u : Eucl N → ℝ} (hu_loc : LocallyIntegrableOn u Ω volume)
    (hzero : ∀ φ : Eucl N → Eucl N, IsAdmissibleTest N Ω φ →
      ∫ x in Ω, u x * divergence N φ x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω), u x = c := by
  have hzero_c1 : ∀ (i : Fin N) (η : Eucl N → ℝ),
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∫ x in Ω, u x * fderiv ℝ η x (stdBasis N i) = 0 := by
    intro i η hη hcs hts
    obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hη.continuous
    let K : ℝ := max M 1
    have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right M 1)
    let φ : Eucl N → Eucl N := fun x => (K⁻¹ * η x) • stdBasis N i
    have hφ_cd : ContDiff ℝ 1 φ :=
      ((contDiff_const.mul hη).smul contDiff_const).of_le le_top₁
    have hφ_cs : HasCompactSupport φ := (hcs.mul_left).smul_right
    have hφ_ts : tsupport φ ⊆ Ω := Subset.trans (closure_minimal
      (fun x hx => subset_tsupport η fun h0 => hx (by simp [φ, h0]))
      (isClosed_tsupport η)) hts
    have hφ_norm : ∀ x ∈ Ω, ‖φ x‖ ≤ 1 := by
      intro x _
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hK,
        stdBasis, PiLp.norm_single, norm_one, mul_one]
      refine (inv_mul_le_iff₀ hK).mpr ?_
      rw [mul_one]
      exact le_trans (by simpa only [Real.norm_eq_abs] using hM x) (le_max_left M 1)
    have htest := hzero φ ⟨hφ_cd, hφ_cs, hφ_ts, hφ_norm⟩
    have hdiv : ∀ x : Eucl N, divergence N φ x = K⁻¹ * fderiv ℝ η x (stdBasis N i) := by
      intro x
      unfold divergence
      rw [Finset.sum_eq_single i]
      · have hfn : (fun y : Eucl N => φ y i) = fun y => K⁻¹ * η y := by
          ext y; change K⁻¹ * η y * (EuclideanSpace.single i (1 : ℝ)) i = _; simp
        rw [hfn]
        have hd := (((hη.of_le le_top₁).differentiable
          one_ne_zero x).hasFDerivAt.const_mul K⁻¹)
        rw [hd.fderiv]; rfl
      · intro j _ hji
        have hfn : (fun y : Eucl N => φ y j) = fun _ => 0 := by
          ext y
          change K⁻¹ * η y * (EuclideanSpace.single i (1 : ℝ)) j = 0
          rw [PiLp.single_apply, if_neg hji, mul_zero]
        rw [hfn]; simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have heq : ∫ x in Ω, u x * divergence N φ x =
        K⁻¹ * ∫ x in Ω, u x * fderiv ℝ η x (stdBasis N i) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [hdiv x]; ring
    rw [heq] at htest
    exact (mul_eq_zero.mp htest).resolve_left (inv_ne_zero hK.ne')
  have hlocal : ∀ (x₀ : Eucl N) (r : ℝ), 0 < r → closedBall x₀ (2 * r) ⊆ Ω →
      ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (ball x₀ r)), u x = c := by
    intro x₀ r hr hcb
    let u₀ : Eucl N → ℝ := indicator (closedBall x₀ (2 * r)) u
    have hu₀_int : Integrable u₀ volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (hu_loc.integrableOn_compact_subset hcb (isCompact_closedBall x₀ (2 * r)))
    let φseq := stdBumpSeq N (r / 2) (half_pos hr)
    let ρ : ℕ → Eucl N → ℝ := fun n => (φseq n).normed volume
    let Lsm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let um : ℕ → Eucl N → ℝ := fun n => convolution (ρ n) u₀ Lsm volume
    have hρ_cd : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => (φseq n).contDiff_normed
    have hρ_cs : ∀ n, HasCompactSupport (ρ n) := fun n => (φseq n).hasCompactSupport_normed
    have hρ_rOut : ∀ n, (φseq n).rOut ≤ r / 2 := fun n => by
      change (r / 2) / (n + 1 : ℝ) ≤ r / 2
      exact div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hum_const : ∀ n, ∀ x ∈ ball x₀ r, um n x = um n x₀ := by
      intro n x hx
      have hcd : ContDiff ℝ 1 (um n) :=
        ((hρ_cs n).contDiff_convolution_left Lsm (hρ_cd n) hu₀_int.locallyIntegrable).of_le
          le_top₁
      have hdo : DifferentiableOn ℝ (um n) (ball x₀ r) := fun y _ =>
        (hcd.differentiable one_ne_zero y).differentiableWithinAt
      refine (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero hdo (fun y hy => ?_)
        hx (mem_ball_self hr)
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hy)
        (hcd.differentiable one_ne_zero y)]
      ext v
      have hv : v = ∑ i : Fin N, v i • stdBasis N i := by
        ext m
        let pm : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj m
        change v m = pm (∑ i : Fin N, v i • stdBasis N i)
        rw [map_sum]
        have : ∑ i : Fin N, pm (v i • stdBasis N i) =
            ∑ i : Fin N, v i * (if m = i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change v i * (EuclideanSpace.single i (1 : ℝ)) m = _
          rw [PiLp.single_apply]
        rw [this]; simp
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [map_smul, smul_eq_mul]
      suffices h0 : fderiv ℝ (um n) y (stdBasis N i) = 0 by rw [h0, mul_zero]
      have hsub_supp : closedBall y (φseq n).rOut ⊆ ball x₀ (2 * r) := by
        intro z hz
        rw [mem_closedBall] at hz; rw [mem_ball] at hy ⊢
        linarith [dist_triangle z y x₀, hρ_rOut n]
      let η : Eucl N → ℝ := fun z => ρ n (y - z)
      have hη_cd : ContDiff ℝ ∞ η := (hρ_cd n).comp (contDiff_const.sub contDiff_id)
      have hη_ts : tsupport η ⊆ closedBall y (φseq n).rOut := by
        refine closure_minimal (fun z hz => ?_) isClosed_closedBall
        have hmem : y - z ∈ Function.support (ρ n) := hz
        rw [(φseq n).support_normed_eq, mem_ball, dist_zero_right] at hmem
        rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hmem.le
      have hη_cs : HasCompactSupport η :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y _)
          (Subset.trans subset_closure hη_ts)
      have hη_Ω : tsupport η ⊆ Ω :=
        Subset.trans hη_ts (Subset.trans hsub_supp (Subset.trans ball_subset_closedBall hcb))
      have hfd := (hρ_cs n).hasFDerivAt_convolution_left Lsm
        ((hρ_cd n).of_le le_top₁) hu₀_int.locallyIntegrable y
      rw [hfd.fderiv]
      let ev : (Eucl N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stdBasis N i)
      have hint_c : Integrable (fun s_v : Eucl N =>
          (ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (u₀ (y - s_v)))
          volume :=
        ((hρ_cs n).fderiv ℝ).convolutionExists_left (ContinuousLinearMap.precompL (Eucl N) Lsm)
          (((hρ_cd n).of_le le_top₁).continuous_fderiv one_ne_zero)
          hu₀_int.locallyIntegrable y
      change ev (∫ s_v : Eucl N,
        (ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (u₀ (y - s_v))) = 0
      rw [← ContinuousLinearMap.integral_comp_comm ev hint_c]
      have heval : ∫ s_v : Eucl N,
          ev ((ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (u₀ (y - s_v))) =
          ∫ t : Eucl N, fderiv ℝ (ρ n) (y - t) (stdBasis N i) * u₀ t := by
        have h1 : ∫ s_v : Eucl N,
            ev ((ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (u₀ (y - s_v))) =
            ∫ s_v : Eucl N, fderiv ℝ (ρ n) s_v (stdBasis N i) * u₀ (y - s_v) :=
          integral_congr_ae (Eventually.of_forall fun _ => rfl)
        rw [h1]
        have hsub : ∫ s_v : Eucl N,
            fderiv ℝ (ρ n) (y - (y - s_v)) (stdBasis N i) * u₀ (y - s_v) =
            ∫ t : Eucl N, fderiv ℝ (ρ n) (y - t) (stdBasis N i) * u₀ t :=
          integral_sub_left_eq_self
            (fun t : Eucl N => fderiv ℝ (ρ n) (y - t) (stdBasis N i) * u₀ t) volume y
        simpa only [sub_sub_cancel] using hsub
      rw [heval]
      have hη_fd : ∀ z : Eucl N,
          fderiv ℝ η z (stdBasis N i) = -fderiv ℝ (ρ n) (y - z) (stdBasis N i) := by
        intro z
        have hd1 := (((hρ_cd n).of_le le_top₁).differentiable one_ne_zero (y - z)).hasFDerivAt
        have hd2 : HasFDerivAt (fun q : Eucl N => y - q)
            (0 - ContinuousLinearMap.id ℝ (Eucl N)) z :=
          (hasFDerivAt_const y z).sub (hasFDerivAt_id z)
        have hdc : HasFDerivAt η (fderiv ℝ (ρ n) (y - z) ∘L
            (0 - ContinuousLinearMap.id ℝ (Eucl N))) z := hd1.comp z hd2
        rw [hdc.fderiv]; simp
      have heq2 : ∫ t : Eucl N, fderiv ℝ (ρ n) (y - t) (stdBasis N i) * u₀ t =
          -∫ t in Ω, u t * fderiv ℝ η t (stdBasis N i) := by
        rw [← integral_neg, setInt_tsupp hΩ_open.measurableSet
          fun z hz => by
            have hnz : z ∉ tsupport η := fun hm => hz (hη_Ω hm)
            have h0 : η =ᶠ[𝓝 z] 0 := by
              filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport η)).mem_nhds hnz]
                with q hq
              exact Function.notMem_support.mp fun hqs => hq (subset_tsupport _ hqs)
            rw [h0.fderiv_eq]; simp]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only; rw [hη_fd z]
        by_cases hz : z ∈ closedBall x₀ (2 * r)
        · simp only [u₀, indicator_of_mem hz]; ring
        · have hnz : y - z ∉ tsupport (ρ n) := fun hm => hz (ball_subset_closedBall (hsub_supp (by
            have : y - z ∈ closedBall 0 (φseq n).rOut :=
              closure_minimal (by rw [(φseq n).support_normed_eq]; exact ball_subset_closedBall)
                isClosed_closedBall hm
            simpa [mem_closedBall, dist_comm, dist_eq_norm] using this)))
          have h0 : ρ n =ᶠ[𝓝 (y - z)] 0 := by
            filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnz] with q hq
            exact Function.notMem_support.mp fun hqs => hq (subset_tsupport _ hqs)
          rw [h0.fderiv_eq]; simp
      rw [heq2, hzero_c1 i η hη_cd hη_cs hη_Ω, neg_zero]
    have hrOut_lim : Tendsto (fun n : ℕ => (φseq n).rOut) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 1
        (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))
    have hrRatio : ∀ᶠ n : ℕ in atTop, (φseq n).rOut ≤ (2 : ℝ) * (φseq n).rIn :=
      Eventually.of_forall fun n => by
        change (r / 2) / ((n : ℝ) + 1) ≤ 2 * ((r / 2) / (2 * ((n : ℝ) + 1)))
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp; linarith
    have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hrOut_lim hrRatio hu₀_int.locallyIntegrable
    have hae_b : ∀ᵐ x ∂(volume.restrict (ball x₀ r)),
        Tendsto (fun n => um n x₀) atTop (𝓝 (u x)) := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem isOpen_ball.measurableSet]
        with x hlim hx
      have hux : u₀ x = u x :=
        indicator_of_mem (ball_subset_closedBall (ball_subset_ball (by linarith) hx)) _
      rw [hux] at hlim
      exact hlim.congr fun n => hum_const n x hx
    have hex : ∃ p ∈ ball x₀ r, Tendsto (fun n => um n x₀) atTop (𝓝 (u p)) := by
      by_contra hno
      have hfalse : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), False :=
        ((ae_restrict_mem isOpen_ball.measurableSet).and hae_b).mono fun x hx =>
          hno ⟨x, hx.1, hx.2⟩
      have hnull : volume (ball x₀ r) = 0 := by
        simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse
      exact (measure_ball_pos volume x₀ hr).ne' hnull
    rcases hex with ⟨p, _, hp⟩
    exact ⟨u p, hae_b.mono fun x hx => tendsto_nhds_unique hx hp⟩
  have hex_ball : ∀ x ∈ Ω, ∃ r > 0, closedBall x (2 * r) ⊆ Ω := fun x hx => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hΩ_open x hx
    exact ⟨δ / 3, by positivity, Subset.trans (closedBall_subset_ball (by linarith)) hsub⟩
  obtain ⟨x_base, hx_base⟩ := hΩ_conn.nonempty
  obtain ⟨r_base, hr_base, hcb_base⟩ := hex_ball x_base hx_base
  obtain ⟨c₀, hae_base⟩ := hlocal x_base r_base hr_base hcb_base
  let U : Set (Eucl N) := {x ∈ Ω | ∃ r > 0, ball x r ⊆ Ω ∧
    ∀ᵐ y ∂(volume.restrict (ball x r)), u y = c₀}
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun x ⟨_, r, hr, hsub, hae⟩ =>
    ⟨r, hr, fun z hz => ⟨hsub hz, r - dist z x, sub_pos.mpr hz,
      Subset.trans (ball_subset_ball' (by linarith)) hsub,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hae⟩⟩
  have hV_open : IsOpen (Ω \ U) := Metric.isOpen_iff.mpr fun x ⟨hxΩ, hxU⟩ => by
    obtain ⟨r, hr, hcb⟩ := hex_ball x hxΩ
    obtain ⟨cx, haex⟩ := hlocal x r hr hcb
    have hsub_r : ball x r ⊆ Ω := Subset.trans ball_subset_closedBall
      (Subset.trans (closedBall_subset_closedBall (by linarith)) hcb)
    refine ⟨r, hr, fun z hz => ⟨hsub_r hz, fun ⟨_, rz, hrz, _, haez⟩ => hxU ?_⟩⟩
    let δ := min (r - dist z x) rz
    have hδ : 0 < δ := lt_min (sub_pos.mpr hz) hrz
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball' (by linarith [min_le_left (r - dist z x) rz])) haex
    have h2 := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (show δ ≤
      rz from min_le_right _ _)) haez
    have heq_c : cx = c₀ := by
      have haec : ∀ᵐ y ∂(volume.restrict (ball z δ)), (cx : ℝ) = c₀ :=
        (h1.and h2).mono fun _ ⟨e1, e2⟩ => e1.symm.trans e2
      by_contra hne
      have h0 : volume (ball z δ) = 0 := by simpa [hne] using ae_iff.mp haec
      exact (measure_ball_pos volume z hδ).ne' h0
    subst heq_c
    exact ⟨hxΩ, r, hr, hsub_r, haex⟩
  have hxb_U : x_base ∈ U := ⟨hx_base, r_base, hr_base, Subset.trans ball_subset_closedBall
    (Subset.trans (closedBall_subset_closedBall (by linarith)) hcb_base), hae_base⟩
  have hU_eq : Ω = U := by
    by_contra hne
    have hdiff_ne : (Ω \ U).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp =>
      hne (Subset.antisymm (Set.sdiff_eq_empty.mp hemp) fun x hx => hx.1)
    rcases hΩ_conn.isPreconnected U (Ω \ U) hU_open hV_open
      (fun x hx => by by_cases h : x ∈ U <;> simp [hx, h])
      ⟨x_base, hx_base, hxb_U⟩ ⟨hdiff_ne.some, hdiff_ne.some_mem.1, hdiff_ne.some_mem⟩
      with ⟨_, _, hyU, hyV⟩
    exact hyV.2 hyU
  refine ⟨c₀, ?_⟩
  choose rad hrad_pos hrad_sub hrad_ae using fun x : U => x.2.2
  obtain ⟨cnt, hcnt, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => ball x.1 (rad x)) (fun _ => isOpen_ball)
  have hΩ_union : Ω = ⋃ x ∈ cnt, ball x.1 (rad x) := by
    rw [hcover]
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun x => hrad_sub x)
    rw [hU_eq] at hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
  have hnull : volume {y ∈ Ω | u y ≠ c₀} = 0 := by
    refine measure_mono_null (t := ⋃ x ∈ cnt, {y ∈ ball x.1 (rad x) | u y ≠ c₀})
      (fun y ⟨hyΩ, hyne⟩ => ?_)
      ((measure_biUnion_null_iff hcnt).mpr fun x _ => ?_)
    · rw [hΩ_union, mem_iUnion₂] at hyΩ
      rcases hyΩ with ⟨x, hxc, hyb⟩
      exact mem_iUnion₂.mpr ⟨x, hxc, hyb, hyne⟩
    · have hae := ae_iff.mp (hrad_ae x)
      rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hae
      have hset : {y ∈ ball x.1 (rad x) | u y ≠ c₀} = {y | ¬u y = c₀} ∩ ball x.1 (rad x) := by
        ext y; simp [and_comm]
      rw [hset, hae]
  rw [ae_restrict_iff' hΩ_open.measurableSet, ae_iff]
  have hset : {a | ¬(a ∈ Ω → u a = c₀)} = {y ∈ Ω | u y ≠ c₀} := by
    ext y; simp [Classical.not_imp]
  rw [hset, hnull]

/-- **Unified Star-Shaped Dual Calibration Principle**:
Let `Ω ⊂ ℝ^N` be a bounded convex open set containing `0`. Suppose `ψ : ℝ^N → ℝ^N` is continuous
on `Ω` with `‖ψ x‖ ≤ M₀` on `Ω`, and `g : ℝ^N → ℝ` is a.e. strongly measurable on `Ω` with
`|g x| ≤ M₁` on `Ω`, satisfying the zero-normal-trace weak divergence identity
`∫_Ω ⟨ψ x, ∇η x⟩ dx = -∫_Ω g x * η x dx` for all `η ∈ C^∞_c(ℝ^N)`. Then for all `u ∈ BV(Ω)` and
`w ∈ L^1(Ω; ℝ^N)`:
1. `∫_Ω ⟨w x, ψ x⟩ dx ≤ M₀ * ‖Du - w‖_{M(Ω)} + M₁ * ‖u‖_{L^1(Ω)}`;
2. if `g` is continuous at a.e. `x ∈ Ω`, then
   `∫_Ω (u x * g x + ⟨w x, ψ x⟩) dx ≤ M₀ * ‖Du - w‖_{M(Ω)}`. -/
lemma star_calibration_pairing {N : ℕ} {Ω : Set (Eucl N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (h0 : (0 : Eucl N) ∈ Ω) {ψ : Eucl N → Eucl N} {g : Eucl N → ℝ} {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hψ_cont : ContinuousOn ψ Ω) (hψ_norm : ∀ x ∈ Ω, ‖ψ x‖ ≤ M₀)
    (hg_meas : AEStronglyMeasurable g (volume.restrict Ω)) (hg_bound : ∀ x ∈ Ω, |g x| ≤ M₁)
    (hweak : ∀ η : Eucl N → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x in Ω, ∑ i : Fin N, ψ x i * fderiv ℝ η x (stdBasis N i) = -∫ x in Ω, g x * η x)
    {u : Eucl N → ℝ} {w : Eucl N → Eucl N} (hu : IsBV N Ω u) (hw : IntegrableOn w Ω volume) :
    (∫ x in Ω, inner ℝ (w x) (ψ x) ≤ M₀ * tvGradSub N Ω u w + M₁ * l1Norm N Ω u) ∧
      ((∀ᵐ x ∂(volume.restrict Ω), ContinuousAt g x) →
        ∫ x in Ω, (u x * g x + inner ℝ (w x) (ψ x)) ≤ M₀ * tvGradSub N Ω u w) := by
  have hb := bdd_tvSub hΩ_open.measurableSet hu hw
  have htheta : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∫ x in Ω, (indicator (θ • Ω) (fun y => θ⁻¹ * g (θ⁻¹ • y)) x * u x +
        inner ℝ (w x) (indicator (θ • Ω) (fun y => ψ (θ⁻¹ • y)) x)) ≤
          M₀ * tvGradSub N Ω u w := by
    intro θ hθ0 hθ1
    obtain ⟨δ₀, hδ₀, hball0⟩ := Metric.isOpen_iff.mp hΩ_open 0 h0
    let ε₀ : ℝ := (1 - θ) * δ₀ / 2
    have hε₀ : 0 < ε₀ := by have : 0 < 1 - θ := sub_pos.mpr hθ1; positivity
    have hcompact_sub : ∀ y ∈ closure (θ • Ω), ∀ z : Eucl N, ‖z‖ ≤ ε₀ → y + z ∈ Ω := by
      intro y hy z hz
      have hy_cl : y ∈ θ • closure Ω := by
        have himg : (Homeomorph.smulOfNeZero θ hθ0.ne') '' Ω = θ • Ω := rfl
        rwa [← himg, ← (Homeomorph.smulOfNeZero θ hθ0.ne').image_closure Ω] at hy
      rcases hy_cl with ⟨p, hp, rfl⟩
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
      have hq : (1 - θ)⁻¹ • z ∈ ball (0 : Eucl N) δ₀ := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1θ.le)]
        calc (1 - θ)⁻¹ * ‖z‖ ≤ (1 - θ)⁻¹ * ((1 - θ) * δ₀ / 2) :=
              mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr h1θ.le)
          _ = δ₀ / 2 := by field_simp
          _ < δ₀ := half_lt_self hδ₀
      have hq_int : (1 - θ)⁻¹ • z ∈ interior Ω := by
        rw [hΩ_open.interior_eq]; exact hball0 hq
      have hmem := interior_subset
        (hΩ_conv.combo_closure_interior_mem_interior hp hq_int hθ0.le h1θ (by ring))
      rwa [smul_inv_smul₀ h1θ.ne'] at hmem
    have hθΩ_open : IsOpen (θ • Ω) := hΩ_open.smul₀ hθ0.ne'
    let ψθ : Eucl N → Eucl N := indicator (θ • Ω) (fun y => ψ (θ⁻¹ • y))
    let gθ : Eucl N → ℝ := indicator (θ • Ω) (fun y => θ⁻¹ * g (θ⁻¹ • y))
    have hψθ_norm : ∀ y : Eucl N, ‖ψθ y‖ ≤ M₀ := fun y => by
      by_cases hy : y ∈ θ • Ω
      · rcases hy with ⟨p, hp, rfl⟩
        have hmem : θ • p ∈ θ • Ω := ⟨p, hp, rfl⟩
        simp only [ψθ, indicator_of_mem hmem, inv_smul_smul₀ hθ0.ne']
        exact hψ_norm p hp
      · simp [ψθ, indicator_of_notMem hy, hM₀]
    have hgθ_norm : ∀ y : Eucl N, |gθ y| ≤ θ⁻¹ * M₁ := fun y => by
      by_cases hy : y ∈ θ • Ω
      · rcases hy with ⟨p, hp, rfl⟩
        have hmem : θ • p ∈ θ • Ω := ⟨p, hp, rfl⟩
        simp only [gθ, indicator_of_mem hmem, inv_smul_smul₀ hθ0.ne', abs_mul,
          abs_of_pos (inv_pos.mpr hθ0)]
        exact mul_le_mul_of_nonneg_left (hg_bound p hp) (inv_nonneg.mpr hθ0.le)
      · simp only [gθ, indicator_of_notMem hy, abs_zero]
        exact mul_nonneg (inv_nonneg.mpr hθ0.le) hM₁
    have hfinθ : volume (θ • Ω) ≠ ⊤ := (hΩ_bdd.smul₀ θ).measure_lt_top.ne
    have hψθ_int : Integrable ψθ volume := by
      rw [integrable_indicator_iff hθΩ_open.measurableSet]
      have hcont : ContinuousOn (fun y : Eucl N => ψ (θ⁻¹ • y)) (θ • Ω) :=
        hψ_cont.comp (continuous_const_smul _).continuousOn fun y hy => by
          rcases hy with ⟨p, hp, rfl⟩; simpa [inv_smul_smul₀ hθ0.ne'] using hp
      refine Integrable.mono' (integrableOn_const (C := M₀) (hs := hfinθ))
        (hcont.aestronglyMeasurable hθΩ_open.measurableSet)
        ((ae_restrict_mem hθΩ_open.measurableSet).mono fun y hy => ?_)
      rcases hy with ⟨p, hp, rfl⟩
      simpa only [inv_smul_smul₀ hθ0.ne'] using hψ_norm p hp
    have hgθ_int : Integrable gθ volume := by
      rw [integrable_indicator_iff hθΩ_open.measurableSet]
      have hqmp : Measure.QuasiMeasurePreserving (fun y : Eucl N => θ⁻¹ • y)
          (volume.restrict (θ • Ω)) (volume.restrict Ω) :=
        Measure.QuasiMeasurePreserving.restrict
          (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hθ0.ne'))
          fun y hy => by rcases hy with ⟨p, hp, rfl⟩; simpa [inv_smul_smul₀ hθ0.ne'] using hp
      refine Integrable.mono' (integrableOn_const (C := θ⁻¹ * M₁) (hs := hfinθ))
        ((hg_meas.comp_quasiMeasurePreserving hqmp).const_mul θ⁻¹)
        ((ae_restrict_mem hθΩ_open.measurableSet).mono fun y hy => ?_)
      rcases hy with ⟨p, hp, rfl⟩
      simp only [Real.norm_eq_abs, inv_smul_smul₀ hθ0.ne', abs_mul, abs_of_pos (inv_pos.mpr hθ0)]
      exact mul_le_mul_of_nonneg_left (hg_bound p hp) (inv_nonneg.mpr hθ0.le)
    let φseq := stdBumpSeq N ε₀ hε₀
    let ρ : ℕ → Eucl N → ℝ := fun n => (φseq n).normed volume
    let Lsm : ℝ →L[ℝ] Eucl N →L[ℝ] Eucl N := ContinuousLinearMap.lsmul ℝ ℝ
    let Lsc : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let φn : ℕ → Eucl N → Eucl N := fun n => convolution (ρ n) ψθ Lsm volume
    let gn : ℕ → Eucl N → ℝ := fun n => convolution (ρ n) gθ Lsc volume
    have hρ_cd : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => (φseq n).contDiff_normed
    have hρ_cs : ∀ n, HasCompactSupport (ρ n) := fun n => (φseq n).hasCompactSupport_normed
    have hrOut_le : ∀ n, (φseq n).rOut ≤ ε₀ := fun n =>
      div_le_self hε₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let Kset : Set (Eucl N) :=
      (fun p : Eucl N × Eucl N => p.1 + p.2) '' (closure (θ • Ω) ×ˢ closedBall (0 : Eucl N) ε₀)
    have hK_compact : IsCompact Kset :=
      ((hΩ_bdd.smul₀ θ).isCompact_closure.prod (isCompact_closedBall 0 ε₀)).image
        (continuous_fst.add continuous_snd)
    have hK_sub : Kset ⊆ Ω := by
      rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      exact hcompact_sub y hy z (by simpa using hz)
    have hφn_cd : ∀ n, ContDiff ℝ 1 (φn n) := fun n =>
      ((hρ_cs n).contDiff_convolution_left Lsm (hρ_cd n) hψθ_int.locallyIntegrable).of_le
        le_top₁
    have hφn_ts : ∀ n, tsupport (φn n) ⊆ Kset := fun n => by
      refine closure_minimal (fun x hx => ?_) hK_compact.isClosed
      rw [Function.mem_support] at hx
      have hex : ∃ s_v : Eucl N, ρ n s_v ≠ 0 ∧ ψθ (x - s_v) ≠ 0 := by
        by_contra hno; apply hx
        change ∫ s_v : Eucl N, ρ n s_v • ψθ (x - s_v) = 0
        exact integral_eq_zero_of_ae (Eventually.of_forall fun s_v => by
          by_cases h1 : ρ n s_v = 0
          · simp [h1]
          · have h2 : ψθ (x - s_v) = 0 := Classical.not_not.mp fun h2 => hno ⟨s_v, h1, h2⟩
            simp [h2])
      rcases hex with ⟨s_v, hs1, hs2⟩
      have hs_norm : ‖s_v‖ ≤ ε₀ := by
        have hm : s_v ∈ Function.support (ρ n) := hs1
        rw [(φseq n).support_normed_eq, mem_ball, dist_zero_right] at hm
        exact le_trans hm.le (hrOut_le n)
      exact ⟨(x - s_v, s_v), ⟨subset_closure (by by_contra hn; simp [ψθ,
        indicator_of_notMem hn] at hs2),
        by simpa using hs_norm⟩, sub_add_cancel x s_v⟩
    have hφn_cs : ∀ n, HasCompactSupport (φn n) := fun n =>
      HasCompactSupport.of_support_subset_isCompact hK_compact
        (Subset.trans subset_closure (hφn_ts n))
    have hφn_norm : ∀ n x, ‖φn n x‖ ≤ M₀ := fun n x => by
      calc ‖∫ s_v : Eucl N, ρ n s_v • ψθ (x - s_v)‖
          ≤ ∫ s_v : Eucl N, ‖ρ n s_v • ψθ (x - s_v)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s_v : Eucl N, ρ n s_v * M₀ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (((hρ_cd n).continuous.integrable_of_hasCompactSupport (hρ_cs n)).mul_const M₀)
              (Eventually.of_forall fun s_v => ?_)
            dsimp only
            have hnn : 0 ≤ ρ n s_v := (φseq n).nonneg_normed s_v
            rw [norm_smul, Real.norm_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hψθ_norm (x - s_v)) hnn
        _ = (∫ s_v : Eucl N, ρ n s_v) * M₀ := integral_mul_const M₀ _
        _ = M₀ := by rw [(φseq n).integral_normed, one_mul]
    have hφn_div : ∀ n x, divergence N (φn n) x = gn n x := by
      intro n x
      have hterm : ∀ i : Fin N, fderiv ℝ (fun z => φn n z i) x (stdBasis N i) =
          ∫ t in θ • Ω, ψ (θ⁻¹ • t) i * fderiv ℝ (ρ n) (x - t) (stdBasis N i) := by
        intro i
        have hfd := (hρ_cs n).hasFDerivAt_convolution_left Lsm
          ((hρ_cd n).of_le le_top₁) hψθ_int.locallyIntegrable x
        let pi_i : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj i
        have hfi := pi_i.hasFDerivAt.comp x hfd
        change fderiv ℝ (pi_i ∘ φn n) x (stdBasis N i) = _
        rw [hfi.fderiv]
        let ev : (Eucl N →L[ℝ] Eucl N) →L[ℝ] ℝ :=
          pi_i.comp (ContinuousLinearMap.apply ℝ (Eucl N) (stdBasis N i))
        have hint_c : Integrable (fun s_v : Eucl N =>
            (ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (ψθ (x - s_v)))
            volume :=
          ((hρ_cs n).fderiv ℝ).convolutionExists_left (ContinuousLinearMap.precompL (Eucl N) Lsm)
            (((hρ_cd n).of_le le_top₁).continuous_fderiv one_ne_zero)
            hψθ_int.locallyIntegrable x
        change ev (∫ s_v : Eucl N,
          (ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (ψθ (x - s_v))) = _
        rw [← ContinuousLinearMap.integral_comp_comm ev hint_c]
        have h1 : ∫ s_v : Eucl N,
            ev ((ContinuousLinearMap.precompL (Eucl N) Lsm) (fderiv ℝ (ρ n) s_v) (ψθ (x - s_v))) =
            ∫ s_v : Eucl N, fderiv ℝ (ρ n) s_v (stdBasis N i) * ψθ (x - s_v) i :=
          integral_congr_ae (Eventually.of_forall fun _ => rfl)
        rw [h1]
        have hsub : ∫ s_v : Eucl N,
            fderiv ℝ (ρ n) (x - (x - s_v)) (stdBasis N i) * ψθ (x - s_v) i =
            ∫ t : Eucl N, fderiv ℝ (ρ n) (x - t) (stdBasis N i) * ψθ t i :=
          integral_sub_left_eq_self
            (fun t : Eucl N => fderiv ℝ (ρ n) (x - t) (stdBasis N i) * ψθ t i) volume x
        rw [show (∫ s_v : Eucl N, fderiv ℝ (ρ n) s_v (stdBasis N i) * ψθ (x - s_v) i) =
            ∫ t : Eucl N, fderiv ℝ (ρ n) (x - t) (stdBasis N i) * ψθ t i by
          simpa only [sub_sub_cancel] using hsub]
        rw [← integral_indicator hθΩ_open.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ θ • Ω
        · simp only [ψθ, indicator_of_mem ht]; ring
        · simp [ψθ, indicator_of_notMem ht]
      unfold divergence
      simp_rw [hterm]
      have hint_i : ∀ i : Fin N, IntegrableOn
          (fun t : Eucl N => ψ (θ⁻¹ • t) i * fderiv ℝ (ρ n) (x - t) (stdBasis N i))
          (θ • Ω) volume := by
        intro i
        have hd_cont : Continuous (fun t : Eucl N => fderiv ℝ (ρ n) (x - t) (stdBasis N i)) :=
          ((((hρ_cd n).of_le le_top₁).continuous_fderiv one_ne_zero).comp
            (continuous_const.sub continuous_id)).clm_apply continuous_const
        have hd_cs : HasCompactSupport (fun t : Eucl N =>
          fderiv ℝ (ρ n) (x - t) (stdBasis N i)) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall x (φseq n).rOut) fun t ht => ?_
          rw [Function.mem_support] at ht
          by_contra hnot; apply ht
          have h0 : ρ n =ᶠ[𝓝 (x - t)] 0 := by
            have hmem : x - t ∈ (closedBall (0 : Eucl N) (φseq n).rOut)ᶜ := fun hm =>
              hnot (by simpa [mem_closedBall, dist_comm, dist_eq_norm] using hm)
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with q hq
            exact Function.notMem_support.mp fun hqs => hq (ball_subset_closedBall
              (by rwa [(φseq n).support_normed_eq] at hqs))
          rw [h0.fderiv_eq]; simp
        obtain ⟨B, hB⟩ := hd_cs.exists_bound_of_continuous hd_cont
        have hpi_int : IntegrableOn (fun t : Eucl N => ψ (θ⁻¹ • t) i) (θ • Ω) volume :=
          (eproj N i).integrable_comp
            ((integrable_indicator_iff hθΩ_open.measurableSet).mp hψθ_int)
        refine (hpi_int.norm.mul_const B).mono'
          (hpi_int.aestronglyMeasurable.mul hd_cont.aestronglyMeasurable)
          (Eventually.of_forall fun t => ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_mul]; simp only [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hB t) (abs_nonneg _)
      rw [← integral_finsetSum _ fun i _ => hint_i i]
      let η : Eucl N → ℝ := fun z => ρ n (x - θ • z)
      have hη_cd : ContDiff ℝ ∞ η :=
        (hρ_cd n).comp (contDiff_const.sub (contDiff_id.const_smul θ))
      have hη_cs : HasCompactSupport η := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (θ⁻¹ • x) (θ⁻¹ * (φseq n).rOut)) fun z hz => ?_
        have hm : x - θ • z ∈ Function.support (ρ n) := hz
        rw [(φseq n).support_normed_eq, mem_ball, dist_zero_right] at hm
        rw [mem_closedBall, dist_eq_norm]
        have hid : z - θ⁻¹ • x = -(θ⁻¹ • (x - θ • z)) := by
          rw [smul_sub, inv_smul_smul₀ hθ0.ne', neg_sub]
        rw [hid, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ0.le)]
        exact mul_le_mul_of_nonneg_left hm.le (inv_nonneg.mpr hθ0.le)
      have hη_fd : ∀ (z : Eucl N) (i : Fin N),
          fderiv ℝ η z (stdBasis N i) = -θ * fderiv ℝ (ρ n) (x - θ • z) (stdBasis N i) := by
        intro z i
        have hd1 := (((hρ_cd n).of_le le_top₁).differentiable one_ne_zero (x - θ • z)).hasFDerivAt
        have hd2 : HasFDerivAt (fun q : Eucl N => x - θ • q)
            (0 - θ • ContinuousLinearMap.id ℝ (Eucl N)) z :=
          (hasFDerivAt_const x z).sub ((hasFDerivAt_id z).const_smul θ)
        have hdc := hd1.comp z hd2
        change fderiv ℝ (ρ n ∘ fun q : Eucl N => x - θ • q) z (stdBasis N i) = _
        rw [hdc.fderiv]; simp
      have hrescale : ∀ F : Eucl N → ℝ,
          ∫ t in θ • Ω, F t = θ ^ Module.finrank ℝ (Eucl N) * ∫ z in Ω, F (θ • z) := by
        intro F
        have hpos_p : 0 < θ ^ Module.finrank ℝ (Eucl N) := pow_pos hθ0 _
        have hcomp := (volume : Measure (Eucl N)).integral_comp_smul (indicator (θ • Ω) F) θ
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hpos_p)] at hcomp
        have hind_eq : (fun z : Eucl N => indicator (θ • Ω) F (θ • z)) =
            indicator Ω (fun z => F (θ • z)) := by
          ext z
          by_cases hz : z ∈ Ω
          · simp [hz, smul_mem_smul_set hz]
          · have hnz : θ • z ∉ θ • Ω := by
              rintro ⟨p, hp, heq⟩
              exact hz (smul_right_injective (Eucl N) hθ0.ne' heq ▸ hp)
            simp [hz, hnz]
        rw [← integral_indicator hθΩ_open.measurableSet,
          ← integral_indicator hΩ_open.measurableSet, ← hind_eq, hcomp,
          mul_inv_cancel_left₀ hpos_p.ne']
      rw [hrescale]
      have hpull : ∫ z in Ω, ∑ i : Fin N,
          ψ (θ⁻¹ • θ • z) i * fderiv ℝ (ρ n) (x - θ • z) (stdBasis N i) =
          -θ⁻¹ * ∫ z in Ω, ∑ i : Fin N, ψ z i * fderiv ℝ η z (stdBasis N i) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [inv_smul_smul₀ hθ0.ne', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hη_fd z i]; field_simp
      rw [hpull, hweak η hη_cd hη_cs]
      have hgn_eq : gn n x = θ ^ Module.finrank ℝ (Eucl N) *
          (θ⁻¹ * ∫ z in Ω, g z * η z) := by
        change ∫ s_v : Eucl N, ρ n s_v * gθ (x - s_v) = _
        have hsub : ∫ s_v : Eucl N, ρ n (x - (x - s_v)) * gθ (x - s_v) =
            ∫ t : Eucl N, ρ n (x - t) * gθ t :=
          integral_sub_left_eq_self (fun t : Eucl N => ρ n (x - t) * gθ t) volume x
        have h2 : ∫ s_v : Eucl N, ρ n s_v * gθ (x - s_v) =
            ∫ t in θ • Ω, θ⁻¹ * g (θ⁻¹ • t) * ρ n (x - t) := by
          rw [show (∫ s_v : Eucl N, ρ n s_v * gθ (x - s_v)) = ∫ t : Eucl N, ρ n (x - t) * gθ t by
            simpa only [sub_sub_cancel] using hsub]
          rw [← integral_indicator hθΩ_open.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          by_cases ht : t ∈ θ • Ω
          · simp only [gθ, indicator_of_mem ht]; ring
          · simp [gθ, indicator_of_notMem ht]
        rw [h2, hrescale]; congr 1; rw [← integral_const_mul]
        exact setIntegral_congr_fun hΩ_open.measurableSet fun z _ => by
          dsimp only [η]; rw [inv_smul_smul₀ hθ0.ne', mul_assoc]
      rw [hgn_eq]; ring
    have hgn_bound : ∀ n x, |gn n x| ≤ θ⁻¹ * M₁ := fun n x => by
      calc |∫ s_v : Eucl N, ρ n s_v * gθ (x - s_v)|
          ≤ ∫ s_v : Eucl N, |ρ n s_v * gθ (x - s_v)| := by
            exact abs_integral_le_integral_abs
        _ ≤ ∫ s_v : Eucl N, ρ n s_v * (θ⁻¹ * M₁) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (((hρ_cd n).continuous.integrable_of_hasCompactSupport (hρ_cs n)).mul_const _)
              (Eventually.of_forall fun s_v => ?_)
            dsimp only; rw [abs_mul, abs_of_nonneg ((φseq n).nonneg_normed _)]
            exact mul_le_mul_of_nonneg_left (hgθ_norm (x - s_v)) ((φseq n).nonneg_normed _)
        _ = (∫ s_v : Eucl N, ρ n s_v) * (θ⁻¹ * M₁) := integral_mul_const _ _
        _ = θ⁻¹ * M₁ := by rw [(φseq n).integral_normed, one_mul]
    have hstep_n : ∀ n, ∫ x in Ω, (gn n x * u x + inner ℝ (w x) (φn n x)) ≤
        M₀ * tvGradSub N Ω u w := fun n => by
      have := pairing_le_mul_tvGradSub hb hM₀ (hφn_cd n) (hφn_cs n)
        (Subset.trans (hφn_ts n) hK_sub) (fun x _ => hφn_norm n x)
      refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) this
      dsimp only; rw [hφn_div n x, mul_comm]
    have hrOut_lim : Tendsto (fun n : ℕ => (φseq n).rOut) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 1
        (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))
    have hrRatio : ∀ᶠ n : ℕ in atTop, (φseq n).rOut ≤ (2 : ℝ) * (φseq n).rIn :=
      Eventually.of_forall fun n => by
        change ε₀ / ((n : ℝ) + 1) ≤ 2 * (ε₀ / (2 * ((n : ℝ) + 1)))
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp; linarith
    have hφ_ae := ae_restrict_of_ae (s := Ω)
      (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        hrOut_lim hrRatio hψθ_int.locallyIntegrable)
    have hg_ae := ae_restrict_of_ae (s := Ω)
      (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        hrOut_lim hrRatio hgθ_int.locallyIntegrable)
    have hdom : IntegrableOn (fun x => θ⁻¹ * M₁ * |u x| + M₀ * ‖w x‖) Ω volume :=
      (hu.1.norm.const_mul (θ⁻¹ * M₁)).add (hw.norm.const_mul M₀)
    have htend : Tendsto (fun n => ∫ x in Ω, (gn n x * u x + inner ℝ (w x) (φn n x))) atTop
        (𝓝 (∫ x in Ω, (gθ x * u x + inner ℝ (w x) (ψθ x)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => θ⁻¹ * M₁ * |u x| + M₀ * ‖w x‖)
        (fun n => ?_) hdom (fun n => Eventually.of_forall fun x => ?_) ?_
      · have hgc : Continuous (gn n) :=
          (((hρ_cs n).contDiff_convolution_left Lsc (hρ_cd n) hgθ_int.locallyIntegrable).of_le
            le_top₁ : ContDiff ℝ 1 (gn n)).continuous
        exact (hgc.aestronglyMeasurable.mul hu.1.aestronglyMeasurable).add
          (hw.aestronglyMeasurable.inner (hφn_cd n).continuous.aestronglyMeasurable)
      · rw [Real.norm_eq_abs]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hgn_bound n x) (abs_nonneg _)
        · calc |inner ℝ (w x) (φn n x)| ≤ ‖w x‖ * M₀ :=
                le_trans (abs_real_inner_le_norm _ _)
                  (mul_le_mul_of_nonneg_left (hφn_norm n x) (norm_nonneg _))
            _ = M₀ * ‖w x‖ := mul_comm _ _
      · filter_upwards [hg_ae, hφ_ae] with x hgx hφx
        exact (hgx.mul_const (u x)).add (tendsto_const_nhds.inner hφx)
    exact le_of_tendsto htend (Eventually.of_forall hstep_n)
  let θs : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hθs_half : ∀ k, (1 / 2 : ℝ) ≤ θs k := fun k => by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    change (1 / 2 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2); linarith
  have hθs_pos : ∀ k, 0 < θs k := fun k => lt_of_lt_of_le (by norm_num) (hθs_half k)
  have hθs_lt1 : ∀ k, θs k < 1 := fun k => by
    change 1 - 1 / ((k : ℝ) + 2) < 1
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hθs_lim : Tendsto θs atTop (𝓝 1) := by
    have h0' : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 2
        (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0'
    rw [sub_zero] at h1; exact h1
  have hmem_ev : ∀ x ∈ Ω, ∀ᶠ k : ℕ in atTop, x ∈ θs k • Ω := fun x hx => by
    have hinv : Tendsto (fun k : ℕ => (θs k)⁻¹ • x) atTop (𝓝 x) := by
      simpa using (hθs_lim.inv₀ one_ne_zero).smul_const x
    filter_upwards [hinv (hΩ_open.mem_nhds hx)] with k hk
    exact ⟨(θs k)⁻¹ • x, hk, smul_inv_smul₀ (hθs_pos k).ne' x⟩
  have hinner_tend : Tendsto
      (fun k => ∫ x in Ω, inner ℝ (w x) (indicator (θs k • Ω) (fun y => ψ ((θs k)⁻¹ • y)) x))
      atTop (𝓝 (∫ x in Ω, inner ℝ (w x) (ψ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M₀ * ‖w x‖)
      (fun k => ?_) (hw.norm.const_mul M₀) (fun k => Eventually.of_forall fun x => ?_) ?_
    · have hθo : IsOpen (θs k • Ω) := hΩ_open.smul₀ (hθs_pos k).ne'
      have hc : ContinuousOn (fun y : Eucl N => ψ ((θs k)⁻¹ • y)) (θs k • Ω) :=
        hψ_cont.comp (continuous_const_smul _).continuousOn fun y hy => by
          rcases hy with ⟨p, hp, rfl⟩; simpa [inv_smul_smul₀ (hθs_pos k).ne'] using hp
      have hm : AEStronglyMeasurable (indicator (θs k • Ω) (fun y => ψ ((θs k)⁻¹ • y)))
          volume := (aestronglyMeasurable_indicator_iff hθo.measurableSet).mpr
            (hc.aestronglyMeasurable hθo.measurableSet)
      exact hw.aestronglyMeasurable.inner hm.restrict
    · rw [Real.norm_eq_abs]
      have hn : ‖indicator (θs k • Ω) (fun y => ψ ((θs k)⁻¹ • y)) x‖ ≤ M₀ := by
        by_cases hx : x ∈ θs k • Ω
        · rcases hx with ⟨p, hp, rfl⟩
          have hm : (θs k • p : Eucl N) ∈ (θs k • Ω : Set (Eucl N)) := ⟨p, hp, rfl⟩
          simpa [indicator_of_mem hm, inv_smul_smul₀ (hθs_pos k).ne'] using hψ_norm p hp
        · simp [indicator_of_notMem hx, hM₀]
      calc |inner ℝ (w x) _| ≤ ‖w x‖ * M₀ :=
            le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
        _ = M₀ * ‖w x‖ := mul_comm _ _
    · filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
      refine tendsto_const_nhds.inner ?_
      have hinv : Tendsto (fun k : ℕ => (θs k)⁻¹ • x) atTop (𝓝 x) := by
        simpa using (hθs_lim.inv₀ one_ne_zero).smul_const x
      have hc : Tendsto (fun k : ℕ => ψ ((θs k)⁻¹ • x)) atTop (𝓝 (ψ x)) :=
        (hψ_cont.continuousAt (hΩ_open.mem_nhds hx)).tendsto.comp hinv
      exact hc.congr' ((hmem_ev x hx).mono fun k hk => (indicator_of_mem hk _).symm)
  have hint_gk : ∀ k, IntegrableOn
      (fun x => indicator (θs k • Ω) (fun y => (θs k)⁻¹ * g ((θs k)⁻¹ • y)) x * u x)
      Ω volume := fun k => by
    have hθo : IsOpen (θs k • Ω) := hΩ_open.smul₀ (hθs_pos k).ne'
    have hqmp : Measure.QuasiMeasurePreserving (fun y : Eucl N => (θs k)⁻¹ • y)
        (volume.restrict (θs k • Ω)) (volume.restrict Ω) :=
      Measure.QuasiMeasurePreserving.restrict
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (hθs_pos k).ne'))
        fun y hy => by rcases hy with ⟨p, hp, rfl⟩; simpa [inv_smul_smul₀ (hθs_pos k).ne'] using hp
    have hm : AEStronglyMeasurable
        (indicator (θs k • Ω) (fun y => (θs k)⁻¹ * g ((θs k)⁻¹ • y))) volume :=
      (aestronglyMeasurable_indicator_iff hθo.measurableSet).mpr
        ((hg_meas.comp_quasiMeasurePreserving hqmp).const_mul _)
    refine (hu.1.norm.const_mul ((θs k)⁻¹ * M₁)).mono'
      (hm.restrict.mul hu.1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]; simp only [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hx : x ∈ θs k • Ω
    · rcases hx with ⟨p, hp, rfl⟩
      have hm : (θs k • p : Eucl N) ∈ (θs k • Ω : Set (Eucl N)) := ⟨p, hp, rfl⟩
      simp only [indicator_of_mem hm, inv_smul_smul₀ (hθs_pos k).ne', abs_mul,
        abs_of_pos (inv_pos.mpr (hθs_pos k))]
      exact mul_le_mul_of_nonneg_left (hg_bound p hp) (inv_nonneg.mpr (hθs_pos k).le)
    · simp only [indicator_of_notMem hx, abs_zero]
      exact mul_nonneg (inv_nonneg.mpr (hθs_pos k).le) hM₁
  have hint_wk : ∀ k, IntegrableOn
      (fun x => inner ℝ (w x) (indicator (θs k • Ω) (fun y => ψ ((θs k)⁻¹ • y)) x))
      Ω volume := fun k => by
    have hθo : IsOpen (θs k • Ω) := hΩ_open.smul₀ (hθs_pos k).ne'
    have hc : ContinuousOn (fun y : Eucl N => ψ ((θs k)⁻¹ • y)) (θs k • Ω) :=
      hψ_cont.comp (continuous_const_smul _).continuousOn fun y hy => by
        rcases hy with ⟨p, hp, rfl⟩; simpa [inv_smul_smul₀ (hθs_pos k).ne'] using hp
    have hm : AEStronglyMeasurable (indicator (θs k • Ω) (fun y => ψ ((θs k)⁻¹ • y)))
        volume := (aestronglyMeasurable_indicator_iff hθo.measurableSet).mpr
          (hc.aestronglyMeasurable hθo.measurableSet)
    refine (hw.norm.const_mul M₀).mono' (hw.aestronglyMeasurable.inner hm.restrict)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have hn : ‖indicator (θs k • Ω) (fun y => ψ ((θs k)⁻¹ • y)) x‖ ≤ M₀ := by
      by_cases hx : x ∈ θs k • Ω
      · rcases hx with ⟨p, hp, rfl⟩
        have hm : (θs k • p : Eucl N) ∈ (θs k • Ω : Set (Eucl N)) := ⟨p, hp, rfl⟩
        simpa [indicator_of_mem hm, inv_smul_smul₀ (hθs_pos k).ne'] using hψ_norm p hp
      · simp [indicator_of_notMem hx, hM₀]
    calc |inner ℝ (w x) _| ≤ ‖w x‖ * M₀ :=
          le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
      _ = M₀ * ‖w x‖ := mul_comm _ _
  constructor
  · have hbound_k : ∀ k,
        ∫ x in Ω, inner ℝ (w x) (indicator (θs k • Ω) (fun y => ψ ((θs k)⁻¹ • y)) x) ≤
          M₀ * tvGradSub N Ω u w + (θs k)⁻¹ * M₁ * l1Norm N Ω u := fun k => by
      have hk := htheta (θs k) (hθs_pos k) (hθs_lt1 k)
      rw [integral_add (hint_gk k) (hint_wk k)] at hk
      have hgk_abs : |∫ x in Ω,
          indicator (θs k • Ω) (fun y => (θs k)⁻¹ * g ((θs k)⁻¹ • y)) x * u x| ≤
          (θs k)⁻¹ * M₁ * l1Norm N Ω u := by
        calc |∫ x in Ω, indicator (θs k • Ω) (fun y => (θs k)⁻¹ * g ((θs k)⁻¹ • y)) x * u x|
            ≤ ∫ x in Ω,
                |indicator (θs k • Ω) (fun y => (θs k)⁻¹ * g ((θs k)⁻¹ • y)) x * u x| := by
              exact abs_integral_le_integral_abs
          _ ≤ ∫ x in Ω, ((θs k)⁻¹ * M₁) * |u x| := by
              refine integral_mono (hint_gk k).norm (hu.1.norm.const_mul _) fun x => ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              by_cases hx : x ∈ θs k • Ω
              · rcases hx with ⟨p, hp, rfl⟩
                have hm : (θs k • p : Eucl N) ∈ (θs k • Ω : Set (Eucl N)) := ⟨p, hp, rfl⟩
                simp only [indicator_of_mem hm, inv_smul_smul₀ (hθs_pos k).ne', abs_mul,
                  abs_of_pos (inv_pos.mpr (hθs_pos k))]
                exact mul_le_mul_of_nonneg_left (hg_bound p hp) (inv_nonneg.mpr (hθs_pos k).le)
              · simp only [indicator_of_notMem hx, abs_zero]
                exact mul_nonneg (inv_nonneg.mpr (hθs_pos k).le) hM₁
          _ = (θs k)⁻¹ * M₁ * l1Norm N Ω u := integral_const_mul _ _
      linarith [(abs_le.mp hgk_abs).1]
    have hrhs : Tendsto (fun k => M₀ * tvGradSub N Ω u w + (θs k)⁻¹ * M₁ * l1Norm N Ω u) atTop
        (𝓝 (M₀ * tvGradSub N Ω u w + M₁ * l1Norm N Ω u)) := by
      have := ((hθs_lim.inv₀ one_ne_zero).mul_const M₁).mul_const (l1Norm N Ω u)
      simpa using tendsto_const_nhds.add this
    exact le_of_tendsto_of_tendsto hinner_tend hrhs (Eventually.of_forall hbound_k)
  · intro hg_cont_ae
    have hg_part : Tendsto
        (fun k => ∫ x in Ω,
          indicator (θs k • Ω) (fun y => (θs k)⁻¹ * g ((θs k)⁻¹ • y)) x * u x)
        atTop (𝓝 (∫ x in Ω, g x * u x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (2 * M₁) * |u x|)
        (fun k => (hint_gk k).aestronglyMeasurable) (hu.1.norm.const_mul (2 * M₁))
        (fun k => Eventually.of_forall fun x => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have hinv2 : (θs k)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (hθs_pos k) (by norm_num : (0 : ℝ) < 2)]
          linarith [hθs_half k]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        by_cases hx : x ∈ θs k • Ω
        · rcases hx with ⟨p, hp, rfl⟩
          have hm : (θs k • p : Eucl N) ∈ (θs k • Ω : Set (Eucl N)) := ⟨p, hp, rfl⟩
          simp only [indicator_of_mem hm, inv_smul_smul₀ (hθs_pos k).ne', abs_mul,
            abs_of_pos (inv_pos.mpr (hθs_pos k))]
          exact mul_le_mul hinv2 (hg_bound p hp) (abs_nonneg _) (by positivity)
        · simp only [indicator_of_notMem hx, abs_zero]; positivity
      · filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hg_cont_ae] with x hx hgx
        refine Tendsto.mul_const (u x) ?_
        have hinv : Tendsto (fun k : ℕ => (θs k)⁻¹ • x) atTop (𝓝 x) := by
          simpa using (hθs_lim.inv₀ one_ne_zero).smul_const x
        have hc : Tendsto (fun k : ℕ => (θs k)⁻¹ * g ((θs k)⁻¹ • x)) atTop (𝓝 (1⁻¹ * g x)) :=
          (hθs_lim.inv₀ one_ne_zero).mul (hgx.tendsto.comp hinv)
        rw [inv_one, one_mul] at hc
        exact hc.congr' ((hmem_ev x hx).mono fun k hk => (indicator_of_mem hk _).symm)
    have hsum := hg_part.add hinner_tend
    have hint_gu : IntegrableOn (fun x => g x * u x) Ω volume :=
      (hu.1.norm.const_mul M₁).mono' (hg_meas.mul hu.1.aestronglyMeasurable)
        ((ae_restrict_mem hΩ_open.measurableSet).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]; simp only [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hg_bound x hx) (abs_nonneg _))
    have hint_wψ : IntegrableOn (fun x => inner ℝ (w x) (ψ x)) Ω volume :=
      (hw.norm.const_mul M₀).mono'
        (hw.aestronglyMeasurable.inner (hψ_cont.aestronglyMeasurable hΩ_open.measurableSet))
        ((ae_restrict_mem hΩ_open.measurableSet).mono fun x hx => by
          rw [Real.norm_eq_abs]
          calc |inner ℝ (w x) (ψ x)| ≤ ‖w x‖ * M₀ :=
                le_trans (abs_real_inner_le_norm _ _)
                  (mul_le_mul_of_nonneg_left (hψ_norm x hx) (norm_nonneg _))
            _ = M₀ * ‖w x‖ := mul_comm _ _)
    rw [← integral_add hint_gu hint_wψ] at hsum
    have hswap : ∫ x in Ω, (g x * u x + inner ℝ (w x) (ψ x)) =
        ∫ x in Ω, (u x * g x + inner ℝ (w x) (ψ x)) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hswap] at hsum
    exact le_of_tendsto (hsum.congr fun k => (integral_add (hint_gk k) (hint_wk k)).symm)
      (Eventually.of_forall fun k => htheta (θs k) (hθs_pos k) (hθs_lt1 k))

/-! ### Planar Helpers, Rigid-Motion Invariance, and Exact Unit-Square Solution -/

@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

lemma nsq2 (v : Eucl 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma inn2 (u v : Eucl 2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma divergence_eucl2 (φ : Eucl 2 → Eucl 2) (x : Eucl 2) :
    divergence 2 φ x = fderiv ℝ (fun y => φ y 0) x (stdBasis 2 0) +
      fderiv ℝ (fun y => φ y 1) x (stdBasis 2 1) :=
  Fin.sum_univ_two _

lemma isOpen_uSq : IsOpen unitSquare := by
  have : unitSquare = (EuclideanSpace.proj (0 : Fin 2) : Eucl 2 →L[ℝ] ℝ) ⁻¹' Ioo (0 : ℝ) 1 ∩
      (EuclideanSpace.proj (1 : Fin 2) : Eucl 2 →L[ℝ] ℝ) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext z; simp [unitSquare, Fin.forall_fin_two]
  rw [this]
  exact (isOpen_Ioo.preimage (eproj 2 0).continuous).inter
    (isOpen_Ioo.preimage (eproj 2 1).continuous)

lemma isOpen_cSq : IsOpen centeredSquare := by
  have : centeredSquare =
      (EuclideanSpace.proj (0 : Fin 2) : Eucl 2 →L[ℝ] ℝ) ⁻¹' Ioo (-(1 / 2 : ℝ)) (1 / 2) ∩
      (EuclideanSpace.proj (1 : Fin 2) : Eucl 2 →L[ℝ] ℝ) ⁻¹' Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    ext z; simp [centeredSquare, Fin.forall_fin_two]
  rw [this]
  exact (isOpen_Ioo.preimage (eproj 2 0).continuous).inter
    (isOpen_Ioo.preimage (eproj 2 1).continuous)

lemma integral_eucl2_eq_prod {f : Eucl 2 → ℝ} (hf : Integrable f volume) :
    ∫ z : Eucl 2, f z = ∫ y : ℝ, ∫ x : ℝ, f (vec2 x y) := by
  let e1 : Eucl 2 ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let e : Eucl 2 ≃ᵐ ℝ × ℝ := e1.trans e2
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hint : Integrable (fun p : ℝ × ℝ => f (e.symm p)) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have h1 : ∫ z : Eucl 2, f z = ∫ p : ℝ × ℝ, f (e.symm p) ∂(volume.prod volume) := by
    rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
  rw [h1, integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun y =>
    integral_congr_ae (Eventually.of_forall fun x => ?_))
  have hpt : e.symm (x, y) = vec2 x y := by ext i; fin_cases i <;> rfl
  dsimp only; rw [hpt]

lemma int_cSq {f : Eucl 2 → ℝ}
    (hf : IntegrableOn f centeredSquare volume) :
    ∫ z in centeredSquare, f z =
      ∫ y in Ioo (-(1 / 2 : ℝ)) (1 / 2), ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), f (vec2 x y) := by
  have hind : Integrable (indicator centeredSquare f) volume :=
    (integrable_indicator_iff isOpen_cSq.measurableSet).mpr hf
  rw [← integral_indicator isOpen_cSq.measurableSet,
    integral_eucl2_eq_prod hind, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hmem : vec2 x y ∈ centeredSquare ↔ x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨fun h => h 0, fun hx i => by fin_cases i; exacts [hx, hy]⟩
    by_cases hx : x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
    · change centeredSquare.indicator f (vec2 x y) =
        (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun t => f (vec2 t y)) x
      rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    · have hnx : vec2 x y ∉ centeredSquare := fun h => hx (hmem.mp h)
      change centeredSquare.indicator f (vec2 x y) =
        (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun t => f (vec2 t y)) x
      rw [indicator_of_notMem hnx, indicator_of_notMem hx]
  · rw [indicator_of_notMem hy]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x => by
      have hnx : vec2 x y ∉ centeredSquare := fun h => hy (h 1)
      simp [hnx])

private lemma isom_pb {N : ℕ} (S : Eucl N ≃ₗᵢ[ℝ] Eucl N) (z₀ : Eucl N)
    (U : Set (Eucl N)) (u : Eucl N → ℝ) (w : Eucl N → Eucl N) :
    let V := (fun x => S x + z₀) '' U
    let u' : Eucl N → ℝ := fun x => u (S x + z₀)
    let w' : Eucl N → Eucl N := fun x => S.symm (w (S x + z₀))
    tvGradSet N V u = tvGradSet N U u' ∧
      tvGradSubSet N V u w = tvGradSubSet N U u' w' ∧
      l1Norm N V u = l1Norm N U u' ∧
      (IsBV N V u → IsBV N U u') ∧
      (IsInKerSymGrad N V w → IsInKerSymGrad N U w') := by
  intro V u' w'
  have hdiv_cov : ∀ (S : Eucl N ≃ₗᵢ[ℝ] Eucl N) (z₀ : Eucl N) (φ : Eucl N → Eucl N),
      ContDiff ℝ 1 φ → ∀ x : Eucl N,
        divergence N (fun y => S (φ (S.symm (y - z₀)))) (S x + z₀) = divergence N φ x := by
    intro S z₀ φ hφ x
    let ψ : Eucl N → Eucl N := fun y => S (φ (S.symm (y - z₀)))
    have hfd_φ := (hφ.differentiable one_ne_zero x).hasFDerivAt
    have hfd_sub : HasFDerivAt (fun y : Eucl N => S.symm (y - z₀))
        S.symm.toContinuousLinearMap (S x + z₀) := by
      have h1 : HasFDerivAt (fun y : Eucl N => y - z₀) (ContinuousLinearMap.id ℝ (Eucl N))
          (S x + z₀) := by simpa using (hasFDerivAt_id (S x + z₀)).sub_const z₀
      exact S.symm.toContinuousLinearMap.hasFDerivAt.comp (S x + z₀) h1
    have hpt : S.symm (S x + z₀ - z₀) = x := by simp
    have hfd_φ' : HasFDerivAt φ (fderiv ℝ φ x) (S.symm (S x + z₀ - z₀)) := hpt.symm ▸ hfd_φ
    have hfd_ψ : HasFDerivAt ψ
        (S.toContinuousLinearMap.comp ((fderiv ℝ φ x).comp S.symm.toContinuousLinearMap))
        (S x + z₀) :=
      S.toContinuousLinearMap.hasFDerivAt.comp (S x + z₀) (hfd_φ'.comp (S x + z₀) hfd_sub)
    have htr : ∀ L : Eucl N →L[ℝ] Eucl N,
        ∑ i : Fin N, inner ℝ (stdBasis N i) (L (stdBasis N i)) =
          ∑ i : Fin N, (L (stdBasis N i)) i := fun L =>
      Finset.sum_congr rfl fun i _ => by rw [PiLp.inner_apply]; simp [stdBasis]
    have hdiv_eq : ∀ (f : Eucl N → Eucl N) (z : Eucl N) (L : Eucl N →L[ℝ] Eucl N),
        HasFDerivAt f L z →
          divergence N f z = ∑ i : Fin N, inner ℝ (stdBasis N i) (L (stdBasis N i)) := by
      intro f z L hL
      rw [htr L]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := ((eproj N i).hasFDerivAt.comp z hL).fderiv
      change fderiv ℝ ((eproj N i) ∘ f) z (stdBasis N i) = _
      rw [hi]; rfl
    rw [hdiv_eq ψ (S x + z₀) _ hfd_ψ, hdiv_eq φ x _ hfd_φ]
    have hexp : ∀ u : Eucl N, u = ∑ j : Fin N, inner ℝ (stdBasis N j) u • stdBasis N j := by
      intro u; ext m
      let pm : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj m
      change u m = pm (∑ j : Fin N, inner ℝ (stdBasis N j) u • stdBasis N j)
      rw [map_sum]
      have : ∑ j : Fin N, pm (inner ℝ (stdBasis N j) u • stdBasis N j) =
          ∑ j : Fin N, u j * (if m = j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hin : inner ℝ (stdBasis N j) u = u j := by
          rw [PiLp.inner_apply]; simp [stdBasis]
        change inner ℝ (stdBasis N j) u * (EuclideanSpace.single j (1 : ℝ)) m = _
        rw [hin, PiLp.single_apply]
      rw [this]; simp
    have hstep : ∑ i : Fin N, inner ℝ (stdBasis N i) (S (fderiv ℝ φ x (S.symm (stdBasis N i)))) =
        ∑ i : Fin N, ∑ j : Fin N, inner ℝ (stdBasis N j) (S.symm (stdBasis N i)) *
          inner ℝ (S.symm (stdBasis N i)) (fderiv ℝ φ x (stdBasis N j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hadj : inner ℝ (stdBasis N i) (S (fderiv ℝ φ x (S.symm (stdBasis N i)))) =
          inner ℝ (S.symm (stdBasis N i)) (fderiv ℝ φ x (S.symm (stdBasis N i))) := by
        simpa using (S.symm.inner_map_map (stdBasis N i)
          (S (fderiv ℝ φ x (S.symm (stdBasis N i))))).symm
      rw [hadj]
      have heq_f : fderiv ℝ φ x (S.symm (stdBasis N i)) =
          ∑ j : Fin N, inner ℝ (S.symm (stdBasis N i)) (stdBasis N j) •
            fderiv ℝ φ x (stdBasis N j) := by
        let L : Eucl N →L[ℝ] Eucl N := fderiv ℝ φ x
        have h1 : L (S.symm (stdBasis N i)) =
            L (∑ j : Fin N, inner ℝ (stdBasis N j) (S.symm (stdBasis N i)) • stdBasis N j) :=
          congrArg L (hexp (S.symm (stdBasis N i)))
        rw [map_sum] at h1
        exact h1.trans (Finset.sum_congr rfl fun j _ => by
          rw [real_inner_comm]; exact map_smul L _ _)
      rw [heq_f, inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right,
        real_inner_comm (stdBasis N j)]
    refine hstep.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : ∑ i : Fin N, inner ℝ (stdBasis N j) (S.symm (stdBasis N i)) *
        inner ℝ (S.symm (stdBasis N i)) (fderiv ℝ φ x (stdBasis N j)) =
        inner ℝ (∑ i : Fin N, inner ℝ (stdBasis N i) (S (stdBasis N j)) • stdBasis N i)
          (S (fderiv ℝ φ x (stdBasis N j))) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]
      have h1 : inner ℝ (stdBasis N j) (S.symm (stdBasis N i)) =
          inner ℝ (stdBasis N i) (S (stdBasis N j)) := by
        conv_rhs => rw [real_inner_comm]
        simpa using (S.inner_map_map (stdBasis N j) (S.symm (stdBasis N i))).symm
      have h2 : inner ℝ (S.symm (stdBasis N i)) (fderiv ℝ φ x (stdBasis N j)) =
          inner ℝ (stdBasis N i) (S (fderiv ℝ φ x (stdBasis N j))) := by
        simpa using (S.inner_map_map (S.symm (stdBasis N i)) (fderiv ℝ φ x (stdBasis N j))).symm
      rw [h1, h2]
    rw [hcol, ← hexp (S (stdBasis N j)), S.inner_map_map]
  let TS : Eucl N ≃ᵢ Eucl N := S.toIsometryEquiv.trans (IsometryEquiv.addRight z₀)
  have hTS_mp : MeasurePreserving TS volume volume :=
    (measurePreserving_add_right volume z₀).comp S.measurePreserving
  have hV_pre : TS ⁻¹' V = U := TS.toEquiv.preimage_image U
  have hadm_pull : ∀ ψ : Eucl N → Eucl N, IsAdmissibleTest N V ψ →
      IsAdmissibleTest N U (fun x => S.symm (ψ (S x + z₀))) := by
    intro ψ ⟨hc, hcs, hts, hn⟩
    let φ : Eucl N → Eucl N := fun x => S.symm (ψ (TS x))
    have hts_sub : tsupport φ ⊆ TS.toHomeomorph ⁻¹' tsupport ψ :=
      closure_minimal (fun x hx => subset_tsupport ψ fun h0 =>
        hx (by change S.symm (ψ (TS.toHomeomorph x)) = 0; rw [h0, map_zero]))
        ((isClosed_tsupport ψ).preimage TS.continuous)
    exact ⟨S.symm.toContinuousLinearMap.contDiff.comp
      (hc.comp (S.toContinuousLinearMap.contDiff.add contDiff_const)),
      HasCompactSupport.of_support_subset_isCompact
        (TS.toHomeomorph.isCompact_preimage.mpr hcs.isCompact)
        (Subset.trans subset_closure hts_sub),
      Subset.trans hts_sub fun x hx => by
        have : TS x ∈ V := hts hx; rwa [← mem_preimage, hV_pre] at this,
      fun x hx => by
        change ‖S.symm (ψ (TS x))‖ ≤ 1; rw [S.symm.norm_map]; exact hn (TS x) ⟨x, hx, rfl⟩⟩
  have hadm_push : ∀ φ : Eucl N → Eucl N, IsAdmissibleTest N U φ →
      IsAdmissibleTest N V (fun y => S (φ (S.symm (y - z₀)))) := by
    intro φ ⟨hc, hcs, hts, hn⟩
    let ψ : Eucl N → Eucl N := fun y => S (φ (TS.symm y))
    have hts_sub : tsupport ψ ⊆ TS.toHomeomorph.symm ⁻¹' tsupport φ :=
      closure_minimal (fun y hy => subset_tsupport φ fun h0 =>
        hy (by change S (φ (TS.toHomeomorph.symm y)) = 0; rw [h0, map_zero]))
        ((isClosed_tsupport φ).preimage TS.symm.continuous)
    exact ⟨S.toContinuousLinearMap.contDiff.comp
      (hc.comp (S.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))),
      HasCompactSupport.of_support_subset_isCompact
        (TS.toHomeomorph.symm.isCompact_preimage.mpr hcs.isCompact)
        (Subset.trans subset_closure hts_sub),
      Subset.trans hts_sub fun y hy => ⟨TS.symm y, hts hy, TS.apply_symm_apply y⟩,
      fun y hy => by
        rcases hy with ⟨x, hx, rfl⟩
        change ‖S (φ (TS.symm (TS x)))‖ ≤ 1
        rw [TS.symm_apply_apply, S.norm_map]; exact hn x hx⟩
  have hset_int : ∀ F : Eucl N → ℝ, ∫ y in V, F y = ∫ x in U, F (S x + z₀) := fun F =>
    hTS_mp.setIntegral_image_emb TS.toHomeomorph.measurableEmbedding F U
  have htv_eq : tvGradSet N V u = tvGradSet N U u' := by
    ext r; constructor
    · rintro ⟨ψ, hψ, rfl⟩
      let φ : Eucl N → Eucl N := fun x => S.symm (ψ (S x + z₀))
      refine ⟨φ, hadm_pull ψ hψ, ?_⟩
      rw [hset_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [u']
      have hcd := hdiv_cov S.symm (-S.symm z₀) ψ hψ.1 (S x + z₀)
      have hfn : (fun y : Eucl N => S.symm (ψ (S.symm.symm (y - -S.symm z₀)))) = φ := by
        funext y; change S.symm (ψ (S (y - -S.symm z₀))) = S.symm (ψ (S y + z₀))
        rw [sub_neg_eq_add]
        rw [map_add, S.apply_symm_apply]
      have hpt : S.symm (S x + z₀) + -S.symm z₀ = x := by
        rw [map_add, S.symm_apply_apply, add_neg_cancel_right]
      rw [hfn, hpt] at hcd; rw [hcd]
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨fun y => S (φ (S.symm (y - z₀))), hadm_push φ hφ, ?_⟩
      rw [hset_int]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only [u']; rw [hdiv_cov S z₀ φ hφ.1 x])
  have htvsub_eq : tvGradSubSet N V u w = tvGradSubSet N U u' w' := by
    ext r; constructor
    · rintro ⟨ψ, hψ, rfl⟩
      let φ : Eucl N → Eucl N := fun x => S.symm (ψ (S x + z₀))
      refine ⟨φ, hadm_pull ψ hψ, ?_⟩
      rw [hset_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [u', w']
      have hcd := hdiv_cov S.symm (-S.symm z₀) ψ hψ.1 (S x + z₀)
      have hfn : (fun y : Eucl N => S.symm (ψ (S.symm.symm (y - -S.symm z₀)))) = φ := by
        funext y; change S.symm (ψ (S (y - -S.symm z₀))) = S.symm (ψ (S y + z₀))
        rw [sub_neg_eq_add]
        rw [map_add, S.apply_symm_apply]
      have hpt : S.symm (S x + z₀) + -S.symm z₀ = x := by
        rw [map_add, S.symm_apply_apply, add_neg_cancel_right]
      rw [hfn, hpt] at hcd; rw [hcd, S.symm.inner_map_map]
    · rintro ⟨φ, hφ, rfl⟩
      let ψ : Eucl N → Eucl N := fun y => S (φ (S.symm (y - z₀)))
      refine ⟨ψ, hadm_push φ hφ, ?_⟩
      rw [hset_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [u', w']
      rw [hdiv_cov S z₀ φ hφ.1 x]
      have hpt : ψ (S x + z₀) = S (φ x) := by simp [ψ]
      have hin : inner ℝ (w (S x + z₀)) (S (φ x)) = inner ℝ (S.symm (w (S x + z₀))) (φ x) := by
        simpa using (S.symm.inner_map_map (w (S x + z₀)) (S (φ x))).symm
      rw [hpt, hin]
  have hl1_eq : l1Norm N V u = l1Norm N U u' := hset_int (fun y => |u y|)
  refine ⟨htv_eq, htvsub_eq, hl1_eq, fun hu => ⟨by
    have := (hTS_mp.integrableOn_comp_preimage TS.toHomeomorph.measurableEmbedding
      (f := u) (s := V)).mpr hu.1
    rwa [hV_pre] at this, htv_eq ▸ hu.2⟩, fun hw => by
    have hw'_loc : LocallyIntegrableOn w' U volume := fun x hx => by
      obtain ⟨K, hK_nhds, hK_int⟩ := hw.1 (TS x) ⟨x, hx, rfl⟩
      have hpre : TS ⁻¹' K ∈ 𝓝[U] x := by
        rw [mem_nhdsWithin] at hK_nhds ⊢
        rcases hK_nhds with ⟨O, hO_open, hxO, hOK⟩
        exact ⟨TS ⁻¹' O, hO_open.preimage TS.continuous, hxO, fun z ⟨hzO, hzU⟩ =>
          hOK ⟨hzO, ⟨z, hzU, rfl⟩⟩⟩
      have hint_w : IntegrableOn (fun z => w (TS z)) (TS ⁻¹' K) volume :=
        (hTS_mp.integrableOn_comp_preimage TS.toHomeomorph.measurableEmbedding).mpr hK_int
      exact ⟨TS ⁻¹' K, hpre, S.symm.toContinuousLinearMap.integrable_comp hint_w⟩
    refine ⟨hw'_loc, fun Φ hΦ hcs hts hsym => ?_⟩
    let sMat : Matrix (Fin N) (Fin N) ℝ := fun a i => (S (stdBasis N i)) a
    let Ψ : Eucl N → Matrix (Fin N) (Fin N) ℝ := fun y =>
      sMat * Φ (S.symm (y - z₀)) * sMat.transpose
    have hΨ_cd : ∀ a b : Fin N, ContDiff ℝ ∞ (fun y => Ψ y a b) := fun a b => by
      change ContDiff ℝ ∞ (fun y => ∑ i : Fin N,
        (∑ k : Fin N, sMat a k * Φ (S.symm (y - z₀)) k i) * sMat b i)
      exact ContDiff.sum (s := Finset.univ) fun i _ =>
        (ContDiff.sum (s := Finset.univ) fun k _ => contDiff_const.mul
          ((hΦ k i).comp (S.symm.toContinuousLinearMap.contDiff.comp
            (contDiff_id.sub contDiff_const)))).mul contDiff_const
    let KΦ : Set (Eucl N) := ⋃ k : Fin N, ⋃ i : Fin N, tsupport (fun x => Φ x k i)
    have hKΦ_compact : IsCompact KΦ :=
      isCompact_iUnion fun k => isCompact_iUnion fun i => (hcs k i).isCompact
    have hKΦ_sub : KΦ ⊆ U := iUnion_subset fun k => iUnion_subset fun i => hts k i
    have hΨ_ts_sub : ∀ a b : Fin N, tsupport (fun y => Ψ y a b) ⊆ TS '' KΦ := fun a b => by
      refine closure_minimal (fun y hy => ?_) (hKΦ_compact.image TS.continuous).isClosed
      rw [Function.mem_support] at hy
      have hmem : TS.symm y ∈ KΦ := by
        by_contra hnot; apply hy
        have h0 : ∀ k i : Fin N, Φ (TS.symm y) k i = 0 := fun k i =>
          Function.notMem_support.mp fun hs =>
            hnot (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, subset_tsupport _ hs⟩⟩)
        change ∑ i : Fin N, (∑ k : Fin N, sMat a k * Φ (TS.symm y) k i) * sMat b i = 0
        simp [h0]
      exact ⟨TS.symm y, hmem, TS.apply_symm_apply y⟩
    have hΨ_cs : ∀ a b : Fin N, HasCompactSupport (fun y => Ψ y a b) := fun a b =>
      HasCompactSupport.of_support_subset_isCompact (hKΦ_compact.image TS.continuous)
        (Subset.trans subset_closure (hΨ_ts_sub a b))
    have hΨ_ts : ∀ a b : Fin N, tsupport (fun y => Ψ y a b) ⊆ V := fun a b =>
      Subset.trans (hΨ_ts_sub a b) (image_mono hKΦ_sub)
    have hΨ_sym : ∀ y, (Ψ y).transpose = Ψ y := fun y => by
      simp only [Ψ, Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
    have htest := hw.2 Ψ hΨ_cd hΨ_cs hΨ_ts hΨ_sym
    rw [hset_int] at htest
    have hident : ∀ x : Eucl N,
        ∑ a : Fin N, w (S x + z₀) a * matrixDivergence N Ψ (S x + z₀) a =
          ∑ k : Fin N, w' x k * matrixDivergence N Φ x k := by
      intro x
      have hmd_Ψ : ∀ a : Fin N, matrixDivergence N Ψ (S x + z₀) a =
          ∑ k : Fin N, sMat a k * matrixDivergence N Φ x k := by
        intro a
        have hrow : ∀ k : Fin N,
            divergence N (fun y => S ((toE N)
              (fun i => Φ (S.symm (y - z₀)) k i))) (S x + z₀) = matrixDivergence N Φ x k :=
          fun k => hdiv_cov S z₀ (fun z => (toE N) (fun i => Φ z k i))
            (cd_eucl.mpr fun i => (hΦ k i).of_le le_top₁) x
        have hS_coord : ∀ (v : Eucl N) (b : Fin N), (S v) b = ∑ i : Fin N, v i * sMat b i := by
          intro v b
          have hv : v = ∑ i : Fin N, v i • stdBasis N i := by
            ext m
            let pm : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj m
            change v m = pm (∑ i : Fin N, v i • stdBasis N i)
            rw [map_sum]
            have : ∑ i : Fin N, pm (v i • stdBasis N i) =
                ∑ i : Fin N, v i * (if m = i then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              change v i * (EuclideanSpace.single i (1 : ℝ)) m = _
              rw [PiLp.single_apply]
            rw [this]; simp
          conv_lhs => rw [hv]
          let pb : Eucl N →L[ℝ] ℝ := EuclideanSpace.proj b
          change pb (S.toContinuousLinearMap (∑ i : Fin N, v i • stdBasis N i)) = _
          rw [map_sum, map_sum]
          exact Finset.sum_congr rfl fun i _ => by simp [pb, sMat]
        have hΨ_entry : ∀ b y, Ψ y a b = ∑ k : Fin N, sMat a k *
            (S ((toE N) (fun i => Φ (S.symm (y - z₀)) k i))) b := by
          intro b y
          simp_rw [hS_coord]
          change ∑ i : Fin N, (∑ k : Fin N, sMat a k * Φ (S.symm (y - z₀)) k i) * sMat b i =
            ∑ k : Fin N, sMat a k * ∑ i : Fin N, Φ (S.symm (y - z₀)) k i * sMat b i
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        unfold matrixDivergence
        have hfd_b : ∀ b : Fin N, fderiv ℝ (fun y => Ψ y a b) (S x + z₀) (stdBasis N b) =
            ∑ k : Fin N, sMat a k * fderiv ℝ (fun y =>
              (S ((toE N) (fun i => Φ (S.symm (y - z₀)) k i))) b)
              (S x + z₀) (stdBasis N b) := by
          intro b
          rw [funext (hΨ_entry b)]
          have hsum_fd : HasFDerivAt (fun y => ∑ k : Fin N, sMat a k *
              (S ((toE N) (fun i => Φ (S.symm (y - z₀)) k i))) b)
              (∑ k : Fin N, sMat a k • fderiv ℝ (fun y =>
                (S ((toE N) (fun i => Φ (S.symm (y - z₀)) k i))) b)
                (S x + z₀)) (S x + z₀) :=
            HasFDerivAt.fun_sum fun k _ =>
              (by
                have hinner_k : ContDiff ℝ 1 (fun z : Eucl N =>
                    (toE N) (fun i => Φ z k i)) :=
                  cd_eucl.mpr fun i => (hΦ k i).of_le le_top₁
                have hshift_k : ContDiff ℝ 1 (fun y : Eucl N => S.symm (y - z₀)) :=
                  S.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
                have hvec_k : ContDiff ℝ 1 (fun y : Eucl N =>
                    S ((toE N) (fun i => Φ (S.symm (y - z₀)) k i))) :=
                  S.toContinuousLinearMap.contDiff.comp (hinner_k.comp hshift_k)
                exact ((cd_coord hvec_k b).differentiable one_ne_zero
                  (S x + z₀)).hasFDerivAt.const_mul (sMat a k))
          rw [hsum_fd.fderiv]; simp
        simp_rw [hfd_b]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (∑ j : Fin N, sMat a k * fderiv ℝ (fun y : Eucl N =>
            (S ((toE N)
              (fun i => Φ (S.symm (y - z₀)) k i))) j) (S x + z₀) (stdBasis N j)) =
            sMat a k * matrixDivergence N Φ x k := by
          rw [← Finset.mul_sum, ← hrow k]; rfl
        exact h1
      simp_rw [hmd_Ψ, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
      have hw'k : w' x k = inner ℝ (stdBasis N k) (S.symm (w (S x + z₀))) := by
        rw [PiLp.inner_apply]; simp [stdBasis, PiLp.single_apply, w']
      have hadj : inner ℝ (stdBasis N k) (S.symm (w (S x + z₀))) =
          inner ℝ (S (stdBasis N k)) (w (S x + z₀)) := by
        simpa using (S.inner_map_map (stdBasis N k) (S.symm (w (S x + z₀)))).symm
      rw [hw'k, hadj, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun a _ => by simp [sMat]
    rw [← htest]
    exact (integral_congr_ae (Eventually.of_forall fun x => hident x)).symm⟩

/-- Euclidean rigid-motion invariance of `admissibleConstants N Ω` on any open set `Ω`. -/
theorem admissibleConstants_isometry_eq {N : ℕ} (R : Eucl N ≃ₗᵢ[ℝ] Eucl N) (x₀ : Eucl N)
    (Ω : Set (Eucl N)) (hΩ : IsOpen Ω) :
    admissibleConstants N ((fun x => R x + x₀) '' Ω) = admissibleConstants N Ω := by
  let _ := hΩ
  have htr : ∀ (S : Eucl N ≃ₗᵢ[ℝ] Eucl N) (z₀ : Eucl N) (U : Set (Eucl N)),
      admissibleConstants N U ⊆ admissibleConstants N ((fun x => S x + z₀) '' U) :=
    fun S z₀ U C ⟨hC0, hC⟩ => ⟨hC0, fun u w hu hw => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := isom_pb S z₀ U u w
      unfold tvGrad tvGradSub; rw [h1, h2, h3]; exact hC _ _ (h4 hu) (h5 hw)⟩
  refine Subset.antisymm (fun C hC => ?_) (htr R x₀ Ω)
  have hb := htr R.symm (-R.symm x₀) ((fun x => R x + x₀) '' Ω) hC
  have himg : (fun y => R.symm y + -R.symm x₀) '' ((fun x => R x + x₀) '' Ω) = Ω := by
    ext x; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [map_add] using hz,
      fun hx => ⟨R x + x₀, ⟨x, hx, rfl⟩, by simp [map_add]⟩⟩
  rwa [himg] at hb

/-- **Theorem 2a (Euclidean rigid-motion invariance of `bestConstant`)**:
`C*(R(Ω) + x₀) = C*(Ω)` for every orthogonal map `R ∈ O(N)` and translation `x₀ ∈ ℝ^N`. -/
theorem bestConstant_isometry_invariant {N : ℕ} (R : Eucl N ≃ₗᵢ[ℝ] Eucl N) (x₀ : Eucl N)
    (Ω : Set (Eucl N)) (hΩ : IsOpen Ω) :
    bestConstant N ((fun x => R x + x₀) '' Ω) = bestConstant N Ω := by
  rw [bestConstant, bestConstant, admissibleConstants_isometry_eq R x₀ Ω hΩ]

/-- Signed permutation isometries in the dihedral symmetry group `D_4 ⊂ O(2)`. -/
private noncomputable def orth2 (s₀ s₁ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (swap : Bool) :
    Eucl 2 ≃ₗᵢ[ℝ] Eucl 2 where
  toFun x := if swap then vec2 (s₀ * x 1) (s₁ * x 0) else vec2 (s₀ * x 0) (s₁ * x 1)
  invFun y := if swap then vec2 (s₁ * y 1) (s₀ * y 0) else vec2 (s₀ * y 0) (s₁ * y 1)
  left_inv x := by
    cases swap <;> (ext i; fin_cases i <;> dsimp <;>
      simp only [← mul_assoc, ← sq, hs₀, hs₁, one_mul])
  right_inv y := by
    cases swap <;> (ext i; fin_cases i <;> dsimp <;>
      simp only [← mul_assoc, ← sq, hs₀, hs₁, one_mul])
  map_add' x y := by cases swap <;> (ext i; fin_cases i <;> dsimp <;> ring)
  map_smul' c x := by cases swap <;> (ext i; fin_cases i <;> dsimp <;> ring)
  norm_map' x := by
    have hsq : ‖if swap then vec2 (s₀ * x 1) (s₁ * x 0) else vec2 (s₀ * x 0) (s₁ * x 1)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [nsq2, nsq2]
      cases swap
      · simp only [Bool.false_eq_true, ite_false, vec2_zero, vec2_one, mul_pow, hs₀, hs₁, one_mul]
      · simp only [ite_true, vec2_zero, vec2_one, mul_pow, hs₀, hs₁, one_mul]; ring
    exact by rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hsq

lemma convex_centeredSquare : Convex ℝ centeredSquare := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hx1, hx2⟩; rcases hy i with ⟨hy1, hy2⟩
  have h1 : -(1 / 2 : ℝ) < a * x i + b * y i := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add]; rw [zero_add] at hab; rw [hab, one_mul]; exact hy1
    · nlinarith
  have h2 : a * x i + b * y i < 1 / 2 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add]; rw [zero_add] at hab; rw [hab, one_mul]; exact hy2
    · nlinarith
  exact ⟨h1, h2⟩

lemma isBdd_cSq : Bornology.IsBounded centeredSquare := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Eucl 2)]
  refine ⟨1, fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have h0 := hx 0; have h1 := hx 1; rw [mem_Ioo] at h0 h1
  have : ‖x‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
  nlinarith [norm_nonneg x]

lemma isConn_cSq : IsConnected centeredSquare :=
  ⟨⟨0, fun _ => by change (0 : ℝ) ∈ Ioo _ _; norm_num⟩, convex_centeredSquare.isPreconnected⟩

lemma uSq_eq_tr :
    unitSquare = (fun z : Eucl 2 => z + vec2 (1 / 2) (1 / 2)) '' centeredSquare := by
  ext x; constructor
  · intro hx
    refine ⟨x - vec2 (1 / 2) (1 / 2), fun i => ?_, sub_add_cancel _ _⟩
    fin_cases i
    · have h0 := hx 0; rw [mem_Ioo] at h0
      change -(1 / 2 : ℝ) < x 0 - 1 / 2 ∧ x 0 - 1 / 2 < 1 / 2; exact ⟨by linarith, by linarith⟩
    · have h1 := hx 1; rw [mem_Ioo] at h1
      change -(1 / 2 : ℝ) < x 1 - 1 / 2 ∧ x 1 - 1 / 2 < 1 / 2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨z, hz, rfl⟩ i
    have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
    fin_cases i
    · change 0 < z 0 + 1 / 2 ∧ z 0 + 1 / 2 < 1; exact ⟨by linarith, by linarith⟩
    · change 0 < z 1 + 1 / 2 ∧ z 1 + 1 / 2 < 1; exact ⟨by linarith, by linarith⟩

lemma mem_kerSymGrad_centeredSquare_iff (w : Eucl 2 → Eucl 2) :
    IsInKerSymGrad 2 centeredSquare w ↔
      ∃ (b : Eucl 2) (a : ℝ), ∀ᵐ z ∂(volume.restrict centeredSquare),
        w z = pKill b a z := by
  rw [mem_kerSymGrad_iff isOpen_cSq isConn_cSq]
  constructor
  · rintro ⟨A, b, hA, hae⟩
    have h00 : A 0 0 = 0 := by
      have := congr_fun (congr_fun hA 0) 0; simp [Matrix.transpose_apply] at this; linarith
    have h11 : A 1 1 = 0 := by
      have := congr_fun (congr_fun hA 1) 1; simp [Matrix.transpose_apply] at this; linarith
    have h01 : A 0 1 = -A 1 0 := by
      have := congr_fun (congr_fun hA 1) 0; simp [Matrix.transpose_apply] at this; linarith
    refine ⟨b, A 1 0, hae.mono fun z hz => ?_⟩
    rw [hz]; ext i; fin_cases i
    · have hkf : killingField 2 A b z 0 = A 0 0 * z 0 + A 0 1 * z 1 + b 0 := by
        simp [killingField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change killingField 2 A b z 0 = b 0 - A 1 0 * z 1; rw [hkf, h00, h01]; ring
    · have hkf : killingField 2 A b z 1 = A 1 0 * z 0 + A 1 1 * z 1 + b 1 := by
        simp [killingField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change killingField 2 A b z 1 = b 1 + A 1 0 * z 0; rw [hkf, h11]; ring
  · rintro ⟨b, a, hae⟩
    refine ⟨!![0, -a; a, 0], b, by ext i j; fin_cases i <;> fin_cases j <;> simp,
      hae.mono fun z hz => ?_⟩
    rw [hz]; ext i; fin_cases i
    · simp [killingField, pKill, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [killingField, pKill, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **Sharp Divergence-Free Rotation Estimate on `(-1/2, 1/2)^2`**:
`|a| ≤ 3 * ‖Du - w‖_{M((-1/2, 1/2)^2)}` for all `u ∈ BV((-1/2, 1/2)^2)` and
`w(z) = (b_0 - a z_1, b_1 + a z_0)`. -/
theorem centeredSquare_rotation_bound {u : Eucl 2 → ℝ} (hu : IsBV 2 centeredSquare u)
    (b : Eucl 2) (a : ℝ) :
    |a| ≤ 3 * tvGradSub 2 centeredSquare u (pKill b a) := by
  let w := pKill b a
  have hsub_K : centeredSquare ⊆ closedBall (0 : Eucl 2) 1 := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
    have : ‖z‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
    nlinarith [norm_nonneg z]
  have hw_cont : Continuous w := ((cd_eucl (n := ∞)).mpr (fun i => by
    fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul (eproj 2 1).contDiff)
    · exact contDiff_const.add (contDiff_const.mul (eproj 2 0).contDiff))).continuous
  have hw_int : IntegrableOn w centeredSquare volume :=
    (hw_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hsub_K
  have hb_sub := bdd_tvSub isOpen_cSq.measurableSet hu hw_int
  have hdelta : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      2 * |a| * ((1 - 2 * δ) ^ 3 / 6) ≤ tvGradSub 2 centeredSquare u w := by
    intro δ hδ0 hδ1
    let d : Eucl 2 → ℝ := fun z => max (1 / 2 - δ - max |z 0| |z 1|) 0
    have hd_lip : ∀ z₁ z₂ : Eucl 2, |d z₁ - d z₂| ≤ ‖z₁ - z₂‖ := by
      intro z₁ z₂
      have h0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := PiLp.norm_apply_le (z₁ - z₂) 0
      have h1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := PiLp.norm_apply_le (z₁ - z₂) 1
      have ha0 : |(|z₁ 0| - |z₂ 0|)| ≤ ‖z₁ - z₂‖ := le_trans (abs_abs_sub_abs_le_abs_sub _ _) h0
      have ha1 : |(|z₁ 1| - |z₂ 1|)| ≤ ‖z₁ - z₂‖ := le_trans (abs_abs_sub_abs_le_abs_sub _ _) h1
      rw [abs_le] at ha0 ha1
      have hm : |max |z₁ 0| |z₁ 1| - (max |z₂ 0| |z₂ 1|)| ≤ ‖z₁ - z₂‖ := by
        rw [abs_le]; refine ⟨?_, ?_⟩
        · rcases le_total |z₂ 0| |z₂ 1| with h | h
          · rw [max_eq_right h]; linarith [le_max_right |z₁ 0| |z₁ 1|]
          · rw [max_eq_left h]; linarith [le_max_left |z₁ 0| |z₁ 1|]
        · rcases le_total |z₁ 0| |z₁ 1| with h | h
          · rw [max_eq_right h]; linarith [le_max_right |z₂ 0| |z₂ 1|]
          · rw [max_eq_left h]; linarith [le_max_left |z₂ 0| |z₂ 1|]
      dsimp only [d]; rw [abs_le] at hm ⊢
      refine ⟨?_, ?_⟩ <;>
        (rcases le_total (1 / 2 - δ - max |z₁ 0| |z₁ 1|) 0 with hA | hA <;>
          rcases le_total (1 / 2 - δ - max |z₂ 0| |z₂ 1|) 0 with hB | hB)
      · rw [max_eq_right hA, max_eq_right hB]; linarith [norm_nonneg (z₁ - z₂)]
      · rw [max_eq_right hA, max_eq_left hB]; linarith
      · rw [max_eq_left hA, max_eq_right hB]; linarith
      · rw [max_eq_left hA, max_eq_left hB]; linarith
      · rw [max_eq_right hA, max_eq_right hB]; linarith [norm_nonneg (z₁ - z₂)]
      · rw [max_eq_right hA, max_eq_left hB]; linarith
      · rw [max_eq_left hA, max_eq_right hB]; linarith
      · rw [max_eq_left hA, max_eq_left hB]; linarith
    have hd_cont : Continuous d := (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact hd_lip z₁ z₂).continuous
    have hd_supp : ∀ z : Eucl 2, d z ≠ 0 → |z 0| ≤ 1 / 2 - δ ∧ |z 1| ≤ 1 / 2 - δ := by
      intro z hz
      have hpos : 0 < 1 / 2 - δ - max |z 0| |z 1| := by
        by_contra hle; exact hz (max_eq_right (not_lt.mp hle))
      have hm : max |z 0| |z 1| ≤ 1 / 2 - δ := by linarith
      exact ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm⟩
    let Kδ : Set (Eucl 2) := {z | |z 0| ≤ 1 / 2 - δ / 2 ∧ |z 1| ≤ 1 / 2 - δ / 2}
    have hKδ_closed : IsClosed Kδ :=
      (isClosed_le (continuous_abs.comp (eproj 2 0).continuous)
        continuous_const).inter
      (isClosed_le (continuous_abs.comp (eproj 2 1).continuous)
        continuous_const)
    have hKδ_sub : Kδ ⊆ centeredSquare := fun z ⟨h0, h1⟩ i => by
      rw [abs_le] at h0 h1; fin_cases i
      · change -(1 / 2 : ℝ) < z 0 ∧ z 0 < 1 / 2; exact ⟨by linarith, by linarith⟩
      · change -(1 / 2 : ℝ) < z 1 ∧ z 1 < 1 / 2; exact ⟨by linarith, by linarith⟩
    have hKδ_compact : IsCompact Kδ :=
      (isCompact_closedBall (0 : Eucl 2) 1).of_isClosed_subset hKδ_closed
        (Subset.trans hKδ_sub hsub_K)
    let φb : ContDiffBump (0 : Eucl 2) := stdBumpSeq 2 (δ / 2) (half_pos hδ0) 0
    have hrOut : φb.rOut = δ / 2 := by simp [φb, stdBumpSeq]
    let ρ : Eucl 2 → ℝ := φb.normed volume
    let Lsc : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let g : Eucl 2 → ℝ := convolution ρ d Lsc volume
    have hg_cd : ContDiff ℝ ∞ g :=
      φb.hasCompactSupport_normed.contDiff_convolution_left Lsc φb.contDiff_normed
        hd_cont.locallyIntegrable
    have hg_ts : tsupport g ⊆ Kδ := by
      refine closure_minimal (fun z hz => ?_) hKδ_closed
      rw [Function.mem_support] at hz
      have hex : ∃ s_v : Eucl 2, ρ s_v ≠ 0 ∧ d (z - s_v) ≠ 0 := by
        by_contra hno; apply hz
        exact integral_eq_zero_of_ae (Eventually.of_forall fun s_v => by
          by_cases h1 : ρ s_v = 0
          · simp [h1]
          · have h2 : d (z - s_v) = 0 := Classical.not_not.mp fun h2 => hno ⟨s_v, h1, h2⟩
            simp [h2])
      rcases hex with ⟨s_v, hs1, hs2⟩
      have hsn : ‖s_v‖ < δ / 2 := by
        have hm : s_v ∈ Function.support ρ := hs1
        rwa [φb.support_normed_eq, hrOut, mem_ball, dist_zero_right] at hm
      have hs0 : |s_v 0| ≤ δ / 2 :=
        le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le s_v 0) hsn.le
      have hs1' : |s_v 1| ≤ δ / 2 :=
        le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le s_v 1) hsn.le
      rcases hd_supp (z - s_v) hs2 with ⟨hd0, hd1⟩
      rw [abs_le] at hs0 hs1' hd0 hd1
      have hz0 : (z - s_v) 0 = z 0 - s_v 0 := rfl
      have hz1 : (z - s_v) 1 = z 1 - s_v 1 := rfl
      rw [hz0] at hd0; rw [hz1] at hd1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact hKδ_compact
        (Subset.trans subset_closure hg_ts)
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun z₁ z₂ => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      have hi1 : Integrable (fun s_v : Eucl 2 => ρ s_v * d (z₁ - s_v)) volume :=
        φb.hasCompactSupport_normed.convolutionExists_left Lsc
          φb.continuous_normed hd_cont.locallyIntegrable z₁
      have hi2 : Integrable (fun s_v : Eucl 2 => ρ s_v * d (z₂ - s_v)) volume :=
        φb.hasCompactSupport_normed.convolutionExists_left Lsc
          φb.continuous_normed hd_cont.locallyIntegrable z₂
      change |(∫ s_v, ρ s_v * d (z₁ - s_v)) - ∫ s_v, ρ s_v * d (z₂ - s_v)| ≤ ‖z₁ - z₂‖
      rw [← integral_sub hi1 hi2]
      calc |∫ s_v, (ρ s_v * d (z₁ - s_v) - ρ s_v * d (z₂ - s_v))|
          ≤ ∫ s_v, |ρ s_v * (d (z₁ - s_v) - d (z₂ - s_v))| := by
            simp_rw [← mul_sub]; exact abs_integral_le_integral_abs
        _ ≤ ∫ s_v, ρ s_v * ‖z₁ - z₂‖ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              ((φb.continuous_normed.integrable_of_hasCompactSupport
                φb.hasCompactSupport_normed).mul_const _)
              (Eventually.of_forall fun s_v => ?_)
            dsimp only; rw [abs_mul, abs_of_nonneg (φb.nonneg_normed _)]
            have hsub : (z₁ - s_v) - (z₂ - s_v) = z₁ - z₂ := sub_sub_sub_cancel_right z₁ z₂ s_v
            exact mul_le_mul_of_nonneg_left (hsub ▸ hd_lip (z₁ - s_v) (z₂ -
              s_v)) (φb.nonneg_normed s_v)
        _ = (∫ s_v, ρ s_v) * ‖z₁ - z₂‖ := integral_mul_const _ _
        _ = ‖z₁ - z₂‖ := by rw [φb.integral_normed, one_mul]
    let φ : Eucl 2 → Eucl 2 := fun z =>
      vec2 (fderiv ℝ g z (stdBasis 2 1)) (-fderiv ℝ g z (stdBasis 2 0))
    have hg2 : ContDiff ℝ 2 g := hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    have hfd1 : ContDiff ℝ 1 (fderiv ℝ g) :=
      hg2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hφ_cd : ContDiff ℝ 1 φ := cd_eucl.mpr fun i => by
      fin_cases i
      · exact hfd1.clm_apply contDiff_const
      · exact (hfd1.clm_apply contDiff_const).neg
    have hφ_ts : tsupport φ ⊆ Kδ := by
      refine closure_minimal (fun z hz => ?_) hKδ_closed
      rw [Function.mem_support] at hz
      by_contra hnot; apply hz
      have h0 : g =ᶠ[𝓝 z] 0 := by
        filter_upwards [hKδ_closed.isOpen_compl.mem_nhds hnot] with q hq
        exact Function.notMem_support.mp fun hqs => hq (hg_ts (subset_tsupport _ hqs))
      ext i; fin_cases i <;> (dsimp [φ]; rw [h0.fderiv_eq]; simp)
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact hKδ_compact
        (Subset.trans subset_closure hφ_ts)
    have hφ_norm : ∀ z ∈ centeredSquare, ‖φ z‖ ≤ 1 := fun z _ => by
      have hop : ‖fderiv ℝ g z‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ hg_lip
      let v : Eucl 2 := (fderiv ℝ g z (stdBasis 2 1)) • stdBasis 2 1 +
        fderiv ℝ g z (stdBasis 2 0) • stdBasis 2 0
      have hv_norm : ‖v‖ = ‖φ z‖ := by
        have : ‖v‖ ^ 2 = ‖φ z‖ ^ 2 := by
          rw [nsq2, nsq2]
          have hv0 : v 0 = fderiv ℝ g z (stdBasis 2 0) := by
            simp [v, stdBasis]
          have hv1 : v 1 = fderiv ℝ g z (stdBasis 2 1) := by
            simp [v, stdBasis]
          rw [hv0, hv1]; dsimp [φ]; ring
        nlinarith [norm_nonneg v, norm_nonneg (φ z)]
      have happ : fderiv ℝ g z v = ‖φ z‖ ^ 2 := by
        rw [nsq2]
        have h1 : fderiv ℝ g z v = fderiv ℝ g z (stdBasis 2 1) * fderiv ℝ g z (stdBasis 2 1) +
            fderiv ℝ g z (stdBasis 2 0) * fderiv ℝ g z (stdBasis 2 0) := by
          change (fderiv ℝ g z) (fderiv ℝ g z (stdBasis 2 1) • stdBasis 2 1 +
            fderiv ℝ g z (stdBasis 2 0) • stdBasis 2 0) = _
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h2 : φ z 0 = fderiv ℝ g z (stdBasis 2 1) := rfl
        have h3 : φ z 1 = -fderiv ℝ g z (stdBasis 2 0) := rfl
        rw [h1, h2, h3]; ring
      have hle : ‖φ z‖ ^ 2 ≤ ‖φ z‖ := by
        calc ‖φ z‖ ^ 2 = fderiv ℝ g z v := happ.symm
          _ ≤ ‖fderiv ℝ g z v‖ := le_abs_self _
          _ ≤ ‖fderiv ℝ g z‖ * ‖v‖ := (fderiv ℝ g z).le_opNorm v
          _ ≤ 1 * ‖φ z‖ := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right hop (norm_nonneg _)
          _ = ‖φ z‖ := one_mul _
      nlinarith [norm_nonneg (φ z)]
    have hφ_adm : IsAdmissibleTest 2 centeredSquare φ :=
      ⟨hφ_cd, hφ_cs, Subset.trans hφ_ts hKδ_sub, hφ_norm⟩
    have hφ_div : ∀ z : Eucl 2, divergence 2 φ z = 0 := fun z => by
      rw [divergence_eucl2]
      have hd0 : HasFDerivAt (fun y => fderiv ℝ g y (stdBasis 2 1))
          ((ContinuousLinearMap.apply ℝ ℝ (stdBasis 2 1)).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
        (ContinuousLinearMap.apply ℝ ℝ (stdBasis 2 1)).hasFDerivAt.comp z
          (hfd1.differentiable one_ne_zero z).hasFDerivAt
      have hd1 : HasFDerivAt (fun y => -fderiv ℝ g y (stdBasis 2 0))
          (-((ContinuousLinearMap.apply ℝ ℝ (stdBasis 2 0)).comp (fderiv ℝ (fderiv ℝ g) z))) z :=
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis 2 0)).hasFDerivAt.comp z
          (hfd1.differentiable one_ne_zero z).hasFDerivAt).neg
      change fderiv ℝ (fun y => fderiv ℝ g y (stdBasis 2 1)) z (stdBasis 2 0) +
        fderiv ℝ (fun y => -fderiv ℝ g y (stdBasis 2 0)) z (stdBasis 2 1) = 0
      rw [hd0.fderiv, hd1.fderiv]
      have hsym := ((hg2.contDiffAt (x :=
        z)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq
        (stdBasis 2 0) (stdBasis 2 1)
      have he0 : ((ContinuousLinearMap.apply ℝ ℝ (stdBasis 2 1)).comp
          (fderiv ℝ (fderiv ℝ g) z)) (stdBasis 2 0) =
          fderiv ℝ (fderiv ℝ g) z (stdBasis 2 0) (stdBasis 2 1) := rfl
      have he1 : (-((ContinuousLinearMap.apply ℝ ℝ (stdBasis 2 0)).comp
          (fderiv ℝ (fderiv ℝ g) z))) (stdBasis 2 1) =
          -(fderiv ℝ (fderiv ℝ g) z (stdBasis 2 1) (stdBasis 2 0)) := rfl
      linarith [he0, he1, hsym]
    have hpair_val : ∫ z in centeredSquare, inner ℝ (w z) (φ z) = 2 * a * ∫ z : Eucl 2, g z := by
      rw [setInt_tsupp isOpen_cSq.measurableSet
        fun z hz => by
          have : φ z = 0 := Function.notMem_support.mp fun hs =>
            hz (hKδ_sub (hφ_ts (subset_tsupport _ hs)))
          simp [this]]
      have hexp : ∀ z : Eucl 2, inner ℝ (w z) (φ z) =
          (b 0 - a * z 1) * fderiv ℝ g z (stdBasis 2 1) -
            (b 1 + a * z 0) * fderiv ℝ g z (stdBasis 2 0) := fun z => by
        rw [inn2]; dsimp [w, pKill, φ]; ring
      simp_rw [hexp]
      have hc1 : ContDiff ℝ 1 (fun z : Eucl 2 => b 0 - a * z 1) :=
        contDiff_const.sub (contDiff_const.mul (eproj 2 1).contDiff)
      have hc2 : ContDiff ℝ 1 (fun z : Eucl 2 => b 1 + a * z 0) :=
        contDiff_const.add (contDiff_const.mul (eproj 2 0).contDiff)
      have hg1 : ContDiff ℝ 1 g := hg_cd.of_le le_top₁
      have hd1_cs : HasCompactSupport (fun z => fderiv ℝ g z (stdBasis 2 1)) :=
        (hg_cs.fderiv ℝ).comp_left (g := fun L : Eucl 2 →L[ℝ] ℝ => L (stdBasis 2 1)) rfl
      have hd0_cs : HasCompactSupport (fun z => fderiv ℝ g z (stdBasis 2 0)) :=
        (hg_cs.fderiv ℝ).comp_left (g := fun L : Eucl 2 →L[ℝ] ℝ => L (stdBasis 2 0)) rfl
      have hi1 : Integrable (fun z => (b 0 - a * z 1) * fderiv ℝ g z (stdBasis 2 1)) volume :=
        (hc1.continuous.mul ((hg1.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport hd1_cs.mul_left
      have hi2 : Integrable (fun z => (b 1 + a * z 0) * fderiv ℝ g z (stdBasis 2 0)) volume :=
        (hc2.continuous.mul ((hg1.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport hd0_cs.mul_left
      rw [integral_sub hi1 hi2, ibp_e 1 hc1 hg1 hg_cs,
        ibp_e 0 hc2 hg1 hg_cs]
      have hfd_c1 : ∀ z : Eucl 2,
          fderiv ℝ (fun y : Eucl 2 => b 0 - a * y 1) z (stdBasis 2 1) = -a := fun z => by
        have hd : HasFDerivAt (fun y : Eucl 2 => b 0 - a * y 1)
            (0 - a • (eproj 2 1)) z :=
          (hasFDerivAt_const (b 0) z).sub
            ((eproj 2 1).hasFDerivAt.const_mul a)
        rw [hd.fderiv]; change 0 - a * (stdBasis 2 1) 1 = -a
        simp [stdBasis]
      have hfd_c2 : ∀ z : Eucl 2,
          fderiv ℝ (fun y : Eucl 2 => b 1 + a * y 0) z (stdBasis 2 0) = a := fun z => by
        have hd : HasFDerivAt (fun y : Eucl 2 => b 1 + a * y 0)
            (0 + a • (eproj 2 0)) z :=
          (hasFDerivAt_const (b 1) z).add
            ((eproj 2 0).hasFDerivAt.const_mul a)
        rw [hd.fderiv]; change 0 + a * (stdBasis 2 0) 0 = a
        simp [stdBasis]
      simp_rw [hfd_c1, hfd_c2, neg_mul, integral_neg, integral_const_mul]; ring
    have hd_cs : HasCompactSupport d := HasCompactSupport.of_support_subset_isCompact hKδ_compact
      (fun z hz => by rcases hd_supp z hz with ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩)
    have hd_int : Integrable d volume := hd_cont.integrable_of_hasCompactSupport hd_cs
    have hρ_int : Integrable ρ volume :=
      φb.continuous_normed.integrable_of_hasCompactSupport φb.hasCompactSupport_normed
    have hint_g_eq : ∫ z : Eucl 2, g z = ∫ z : Eucl 2, d z := by
      have := integral_convolution Lsc hρ_int hd_int
      simpa only [g, ρ, Lsc, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        φb.integral_normed, one_mul] using this
    have hint_d_eq : ∫ z : Eucl 2, d z = (1 - 2 * δ) ^ 3 / 6 := by
      let r : ℝ := 1 / 2 - δ
      have hr : 0 < r := by dsimp only [r]; linarith
      rw [integral_eucl2_eq_prod hd_int]
      have hinner : ∀ y : ℝ, ∫ x : ℝ, d (vec2 x y) =
          if y ∈ Ioc (-r) r then r ^ 2 - y ^ 2 else 0 := by
        intro y
        by_cases hy : |y| < r
        · have hy_ioc : y ∈ Ioc (-r) r := ⟨by linarith [(abs_lt.mp hy).1], (abs_lt.mp hy).2.le⟩
          rw [if_pos hy_ioc]
          have hsupp_x : ∀ x : ℝ, x ∉ Ioc (-r) r → d (vec2 x y) = 0 := fun x hx => by
            have hge : r ≤ |x| := by
              rcases le_or_gt x (-r) with h1 | h1
              · rw [abs_of_neg (by linarith)]; linarith
              · have h2 : r < x := lt_of_not_ge fun hle => hx ⟨h1, hle⟩
                rw [abs_of_pos (by linarith)]; linarith
            exact max_eq_right (by
              have := le_max_left |x| |y|; change r - max |x| |y| ≤ 0; linarith)
          have hcx : Continuous (fun x : ℝ => d (vec2 x y)) := hd_cont.comp
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
              fin_cases i <;> [exact continuous_id; exact continuous_const]))
          have hioc : ∫ x : ℝ, d (vec2 x y) = ∫ x in (-r)..r, d (vec2 x y) := by
            rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
            change ∫ x : ℝ, d (vec2 x y) = ∫ x in Ioc (-r) r, d (vec2 x y) ∂volume
            rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (-r) r))]
            exact integral_congr_ae (Eventually.of_forall fun x => by
              by_cases hx : x ∈ Ioc (-r) r <;> simp [hx, hsupp_x x])
          rw [hioc]
          have hs1 := hcx.intervalIntegrable (μ := volume) (-r) (-|y|)
          have hs2 := hcx.intervalIntegrable (μ := volume) (-|y|) |y|
          have hs3 := hcx.intervalIntegrable (μ := volume) |y| r
          rw [← intervalIntegral.integral_add_adjacent_intervals (hs1.trans hs2) hs3,
            ← intervalIntegral.integral_add_adjacent_intervals hs1 hs2]
          have hp1 : ∫ x in (-r)..(-|y|), d (vec2 x y) = (r - |y|) ^ 2 / 2 := by
            rw [intervalIntegral.integral_congr (g := fun x => r + x) (by
              rw [uIcc_of_le (by linarith)]
              intro x ⟨hx1, hx2⟩
              have hax : |x| = -x := abs_of_nonpos (by linarith [abs_nonneg y])
              have hmx : max |x| |y| = -x := by rw [hax]; exact max_eq_left (by linarith)
              change max (r - max |x| |y|) 0 = r + x
              rw [hmx, max_eq_left (by linarith)]; ring),
              intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun x => r * x + x ^ 2 / 2) (f' := fun x => r + x)
                (fun x _ => by
                  have := ((hasDerivAt_id' x).const_mul r).add ((hasDerivAt_pow 2 x).div_const 2)
                  exact this.congr_deriv (by ring))
                ((continuous_const.add continuous_id).intervalIntegrable _ _)]
            ring
          have hp2 : ∫ x in (-|y|)..|y|, d (vec2 x y) = 2 * |y| * (r - |y|) := by
            rw [intervalIntegral.integral_congr (g := fun _ => r - |y|) (by
              rw [uIcc_of_le (by linarith [abs_nonneg y])]
              intro x ⟨hx1, hx2⟩
              change max (r - max |x| |y|) 0 = r - |y|
              rw [max_eq_right (abs_le.mpr ⟨hx1, hx2⟩), max_eq_left (by linarith)]),
              intervalIntegral.integral_const, smul_eq_mul]
            ring
          have hp3 : ∫ x in |y|..r, d (vec2 x y) = (r - |y|) ^ 2 / 2 := by
            rw [intervalIntegral.integral_congr (g := fun x => r - x) (by
              rw [uIcc_of_le hy.le]
              intro x ⟨hx1, hx2⟩
              have hax : |x| = x := abs_of_nonneg (le_trans (abs_nonneg y) hx1)
              change max (r - max |x| |y|) 0 = r - x
              rw [hax, max_eq_left hx1, max_eq_left (by linarith)]),
              intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun x => r * x - x ^ 2 / 2) (f' := fun x => r - x)
                (fun x _ => by
                  have := ((hasDerivAt_id' x).const_mul r).sub ((hasDerivAt_pow 2 x).div_const 2)
                  exact this.congr_deriv (by ring))
                ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
            ring
          rw [hp1, hp2, hp3]; nlinarith [sq_abs y]
        · have hge : r ≤ |y| := not_lt.mp hy
          have h0_i : ∫ x : ℝ, d (vec2 x y) = 0 :=
            integral_eq_zero_of_ae (Eventually.of_forall fun x => max_eq_right
              (by have := le_max_right |x| |y|; change r - max |x| |y| ≤ 0; linarith))
          rw [h0_i]
          by_cases hyi : y ∈ Ioc (-r) r
          · have hyeq : y = r := by
              rcases hyi with ⟨h1, h2⟩
              rcases le_or_gt 0 y with hp | hn
              · rw [abs_of_nonneg hp] at hge; linarith
              · rw [abs_of_neg hn] at hge; linarith
            rw [if_pos hyi, hyeq, sub_self]
          · rw [if_neg hyi]
      simp_rw [hinner]
      have hiy : ∫ y : ℝ, (if y ∈ Ioc (-r) r then r ^ 2 - y ^ 2 else 0) =
          ∫ y in (-r)..r, (r ^ 2 - y ^ 2) := by
        rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
        rw [(integral_indicator measurableSet_Ioc
          (f := fun y => r ^ 2 - y ^ 2)).symm]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          by_cases hy : y ∈ Ioc (-r) r <;> simp [hy])
      rw [hiy, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => r ^ 2 * y - y ^ 3 / 3) (f' := fun y => r ^ 2 - y ^ 2)
        (fun y _ => by
          have := ((hasDerivAt_id' y).const_mul (r ^ 2)).sub ((hasDerivAt_pow 3 y).div_const 3)
          exact this.congr_deriv (by ring))
        ((continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _)]
      have hr_def : 1 - 2 * δ = 2 * r := by dsimp [r]; ring
      rw [hr_def]; ring
    have htest := pairing_le_tvGradSub hb_sub hφ_adm
    have hsimp : ∫ z in centeredSquare, (u z * divergence 2 φ z + inner ℝ (w z) (φ z)) =
        2 * a * ((1 - 2 * δ) ^ 3 / 6) := by
      have : ∫ z in centeredSquare, (u z * divergence 2 φ z + inner ℝ (w z) (φ z)) =
          ∫ z in centeredSquare, inner ℝ (w z) (φ z) :=
        integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hφ_div z]; ring)
      rw [this, hpair_val, hint_g_eq, hint_d_eq]
    have hpos3 : 0 < (1 - 2 * δ) ^ 3 / 6 := by
      have : 0 < 1 - 2 * δ := by linarith
      positivity
    rw [hsimp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hpos3] at htest
    linarith
  have hlim : Tendsto (fun k : ℕ => 2 * |a| * ((1 - 2 * (1 / ((k : ℝ) + 5))) ^ 3 / 6)) atTop
      (𝓝 (2 * |a| * ((1 - 2 * 0) ^ 3 / 6))) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 5)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 5
        (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))
    exact tendsto_const_nhds.mul (((tendsto_const_nhds.sub (h0.const_mul 2)).pow 3).div_const 6)
  have hle := le_of_tendsto hlim (Eventually.of_forall fun k =>
    hdelta (1 / ((k : ℝ) + 5)) (by positivity) (one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  linarith

/-! ### Continuous Even Polynomial-Corrected Calibration `ψ^{(s)}` on `(-1/2, 1/2)^2` -/

/-- Directional reciprocal-mean factor `C_s = 12 √(1 + s^2) / (3 + s^2)` for `s ∈ [0, 1]`. -/
noncomputable def sqFac (s : ℝ) : ℝ :=
  12 * Real.sqrt (1 + s ^ 2) / (3 + s ^ 2)

lemma squareCalibFactor_nonneg (s : ℝ) : 0 ≤ sqFac s :=
  div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity)

lemma squareCalibFactor_le (s : ℝ) : sqFac s ≤ 3 * Real.sqrt 2 := by
  unfold sqFac
  rw [div_le_iff₀ (by positivity)]
  have hsq : (12 * Real.sqrt (1 + s ^ 2)) ^ 2 ≤ (3 * Real.sqrt 2 * (3 + s ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (s ^ 2 - 1)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Continuous even zero-normal-trace vector field `ψ^{(s)}` on `[-1/2, 1/2]^2` (with stream
correction weight `γ = (5/2) s^2`), satisfying `div ψ^{(s)} = -C_s sgn(x + s y)` and global
pointwise Euclidean bound `‖ψ^{(s)}(z)‖ ≤ 2`. -/
noncomputable def squareCalibField (s : ℝ) (z : Eucl 2) : Eucl 2 :=
  let x := z 0
  let y := z 1
  let h := if 0 ≤ x + s * y then (1 - 2 * s * y) * (1 / 2 - x)
    else (1 + 2 * s * y) * (1 / 2 + x)
  let c := sqFac s
  let γ := (5 / 2 : ℝ) * s ^ 2
  vec2 (c * (h - γ * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)))
    (c * ((1 / 4 - y ^ 2) * (s - 2 * γ * x * y)))

lemma squareCalibField_even (s : ℝ) (z : Eucl 2) :
    squareCalibField s (-z) = squareCalibField s z := by
  have hx : (-z) 0 = -z 0 := rfl
  have hy : (-z) 1 = -z 1 := rfl
  ext i; fin_cases i
  · dsimp only [squareCalibField, vec2_zero, hx, hy]
    by_cases h1 : 0 ≤ z 0 + s * z 1
    · by_cases h2 : 0 ≤ (-z) 0 + s * (-z) 1
      · have hz0 : z 0 = -s * z 1 := by change 0 ≤ -z 0 + s * -z 1 at h2; linarith
        rw [if_pos h2, if_pos h1]
        simp only [PiLp.neg_apply, hz0]; ring
      · rw [if_neg h2, if_pos h1]
        simp only [PiLp.neg_apply]; ring
    · have h2 : 0 ≤ (-z) 0 + s * (-z) 1 := by change 0 ≤ -z 0 + s * -z 1; linarith
      rw [if_pos h2, if_neg h1]
      simp only [PiLp.neg_apply]; ring
  · change sqFac s * ((1 / 4 - (-z) 1 ^ 2) *
        (s - 2 * ((5 / 2 : ℝ) * s ^ 2) * (-z) 0 * (-z) 1)) =
      sqFac s * ((1 / 4 - z 1 ^ 2) *
        (s - 2 * ((5 / 2 : ℝ) * s ^ 2) * z 0 * z 1))
    simp only [PiLp.neg_apply]; ring

lemma squareCalib_low_cvx {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t)
    (htl : t ≤ 1 / 12) :
    36 * (1 + u) * ((1 / 2 - (5 / 32 : ℝ) * u + (1 / 2 : ℝ) * u * t) ^ 2 +
      u * (1 / 4 - (1 - (5 / 4 : ℝ) * u) * t) ^ 2) ≤ (3 + u) ^ 2 := by
  let A : ℝ → ℝ := fun τ => 1 / 2 - (5 / 32 : ℝ) * u + (1 / 2 : ℝ) * u * τ
  let B : ℝ → ℝ := fun τ => 1 / 4 - (1 - (5 / 4 : ℝ) * u) * τ
  have hE0 : 36 * (1 + u) * (A 0 ^ 2 + u * B 0 ^ 2) ≤ (3 + u) ^ 2 := by
    have hid0 : (3 + u) ^ 2 - 36 * (1 + u) * (A 0 ^ 2 + u * B 0 ^ 2) =
        u * ((3 / 8 : ℝ) + (895 / 256 : ℝ) * u - (225 / 256 : ℝ) * u ^ 2) := by
      dsimp only [A, B]; ring
    have hu2 : u ^ 2 ≤ u := by
      simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right hu1 hu0.le
    rw [← sub_nonneg, hid0]; exact mul_nonneg hu0.le (by linarith)
  have hE1 : 36 * (1 + u) * (A (1 / 12) ^ 2 + u * B (1 / 12) ^ 2) ≤ (3 + u) ^ 2 := by
    have hid1 : (3 + u) ^ 2 - 36 * (1 + u) * (A (1 / 12) ^ 2 + u * B (1 / 12) ^ 2) =
        u * ((3 / 128 : ℝ) + (1 - u) * ((13 / 128 : ℝ) + (641 / 256 : ℝ) * u +
          (25 / 64 : ℝ) * u ^ 2)) := by dsimp only [A, B]; ring
    rw [← sub_nonneg, hid1]
    exact mul_nonneg hu0.le (add_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity)))
  have hcv : A t ^ 2 + u * B t ^ 2 ≤
      (1 - 12 * t) * (A 0 ^ 2 + u * B 0 ^ 2) + 12 * t * (A (1 / 12) ^ 2 + u * B (1 / 12) ^ 2) := by
    rw [← sub_nonneg]
    have hid : (1 - 12 * t) * (A 0 ^ 2 + u * B 0 ^ 2) +
        12 * t * (A (1 / 12) ^ 2 + u * B (1 / 12) ^ 2) - (A t ^ 2 + u * B t ^ 2) =
        t * (1 / 12 - t) * ((1 / 4 : ℝ) * u ^ 2 + u * (1 - (5 / 4 : ℝ) * u) ^ 2) := by
      dsimp only [A, B]; ring
    rw [hid]
    exact mul_nonneg (mul_nonneg ht0 (by linarith))
      (add_nonneg (by positivity) (mul_nonneg hu0.le (sq_nonneg _)))
  calc 36 * (1 + u) * (A t ^ 2 + u * B t ^ 2)
      ≤ 36 * (1 + u) * ((1 - 12 * t) * (A 0 ^ 2 + u * B 0 ^ 2) +
          12 * t * (A (1 / 12) ^ 2 + u * B (1 / 12) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcv (by positivity)
    _ = (1 - 12 * t) * (36 * (1 + u) * (A 0 ^ 2 + u * B 0 ^ 2)) +
          12 * t * (36 * (1 + u) * (A (1 / 12) ^ 2 + u * B (1 / 12) ^ 2)) := by ring
    _ ≤ (1 - 12 * t) * (3 + u) ^ 2 + 12 * t * (3 + u) ^ 2 := add_le_add
          (mul_le_mul_of_nonneg_left hE0 (by linarith))
          (mul_le_mul_of_nonneg_left hE1 (by linarith))
    _ = (3 + u) ^ 2 := by ring

lemma sqPoly_lo {s x y : ℝ} (hs_pos : 0 < s) (hs1 : s ≤ 1)
    (hx1 : x ≤ 1 / 2) (hpos : 0 ≤ x + s * y) (htl : y ^ 2 ≤ 1 / 12)
    (hp1_nn : 0 ≤ (1 - 2 * s * y) * (1 / 2 - x) -
      (5 / 2 : ℝ) * s ^ 2 * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)) :
    36 * (1 + s ^ 2) *
      (((1 - 2 * s * y) * (1 / 2 - x) -
          (5 / 2 : ℝ) * s ^ 2 * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)) ^ 2 +
        ((1 / 4 - y ^ 2) * (s - 5 * s ^ 2 * x * y)) ^ 2) ≤ (3 + s ^ 2) ^ 2 := by
  set u : ℝ := s ^ 2
  set t : ℝ := y ^ 2
  have hu0 : 0 < u := sq_pos_of_pos hs_pos
  have hu1 : u ≤ 1 := by nlinarith
  have ht0 : 0 ≤ t := sq_nonneg y
  set p1 : ℝ :=
    (1 - 2 * s * y) * (1 / 2 - x) - (5 / 2 : ℝ) * u * (1 / 4 - x ^ 2) * (1 / 4 - 3 * t)
  set p2 : ℝ := (1 / 4 - t) * (s - 5 * u * x * y)
  let q1 : ℝ → ℝ := fun z =>
    (1 - 2 * s * y) * (1 / 2 - z) - (5 / 2 : ℝ) * u * (1 / 4 - z ^ 2) * (1 / 4 - 3 * t)
  let q2 : ℝ → ℝ := fun z => (1 / 4 - t) * (s - 5 * u * z * y)
  have hsy3 : |s * y| ≤ 3 / 10 := abs_le_of_sq_le_sq
    (by have : (s * y) ^ 2 = u * t := by dsimp only [u, t]; ring
        nlinarith) (by norm_num)
  have h_right : 36 * (1 + u) * (q1 (1 / 2) ^ 2 + q2 (1 / 2) ^ 2) ≤ (3 + u) ^ 2 := by
    have hq1 : q1 (1 / 2) = 0 := by dsimp only [q1]; ring
    have hq2_abs : |q2 (1 / 2)| ≤ (7 / 16 : ℝ) * s := by
      have hrew : q2 (1 / 2) = s * ((1 / 4 - t) * (1 - (5 / 2 : ℝ) * (s * y))) := by
        dsimp only [q2, u]; ring
      rw [hrew, abs_mul, abs_of_pos hs_pos, mul_comm (7 / 16 : ℝ) s]
      refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 / 4 - t)]
      have hb1 : |1 - (5 / 2 : ℝ) * (s * y)| ≤ 7 / 4 := by
        have := abs_le.mp hsy3; exact abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (1 - (5 / 2 : ℝ) * (s * y))]
    have hq2_sq : q2 (1 / 2) ^ 2 ≤ (49 / 256 : ℝ) * u := by
      have hms : q2 (1 / 2) ^ 2 ≤ ((7 / 16 : ℝ) * s) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (7 / 16) * s)])
      have heq : ((7 / 16 : ℝ) * s) ^ 2 = (49 / 256 : ℝ) * u := by dsimp only [u]; ring
      linarith
    rw [hq1]; nlinarith [sq_nonneg u]
  have h_left : 36 * (1 + u) * (q1 (-s * y) ^ 2 + q2 (-s * y) ^ 2) ≤ (3 + u) ^ 2 := by
    have hq1_nn : 0 ≤ q1 (-s * y) := by
      have hfac : q1 (-s * y) = (1 / 2 + s * y) *
          (1 - 2 * s * y - (5 / 2 : ℝ) * u * (1 / 2 - s * y) * (1 / 4 - 3 * t)) := by
        dsimp only [q1]; ring
      rw [hfac]
      have hs3 := abs_le.mp hsy3
      refine mul_nonneg (by linarith) ?_
      have h1 : u * (1 / 2 - s * y) ≤ 4 / 5 := by
        have := mul_le_mul_of_nonneg_left
          (show 1 / 2 - s * y ≤ 4 / 5 by linarith [(abs_le.mp hsy3).1]) hu0.le
        have := mul_le_mul_of_nonneg_right hu1 (by norm_num : (0 : ℝ) ≤ 4 / 5)
        linarith
      have h2 : 0 ≤ 1 / 4 - 3 * t := by linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 : (5 / 2 : ℝ) * (u * (1 / 2 - s * y) * (1 / 4 - 3 * t)) ≤
          (5 / 2 : ℝ) * (4 / 5 * (1 / 4 - 3 * t)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h5 : (5 / 2 : ℝ) * u * (1 / 2 - s * y) * (1 / 4 - 3 * t) ≤ 1 / 2 - 6 * t :=
        le_trans (le_of_eq (by ring)) (le_trans h4 (le_of_eq (by ring)))
      have hsy_bd : -2 * s * y ≤ 3 / 5 := by linarith [hs3.1]
      have ht_nn : 0 ≤ t := ht0
      have : 1 - 2 * s * y ≥ 2 / 5 := by linarith [hs3.2]
      have h1' : u * (1 / 2 - s * y) ≤ 4 / 5 := h1
      have huty : (s * y) ^ 2 ≤ t := by
        have : (s * y) ^ 2 = u * t := by dsimp only [u, t]; ring
        rw [this]; exact mul_le_of_le_one_left ht0 hu1
      have hsq1 : 0 ≤ (s * y - 1 / 6) ^ 2 := sq_nonneg _
      linarith
    have hq1_ub : q1 (-s * y) ≤ 1 / 2 - (5 / 32 : ℝ) * u + (1 / 2 : ℝ) * u * t := by
      have hid : q1 (-s * y) = 1 / 2 - (5 / 32 : ℝ) * u - (1 / 8 : ℝ) * u * t +
          (5 / 8 : ℝ) * u ^ 2 * t - (15 / 2 : ℝ) * u ^ 2 * t ^ 2 := by
        dsimp only [q1, u, t]; ring
      rw [hid]; have : u ^ 2 * t ≤ u * t := by nlinarith
      nlinarith [sq_nonneg (u * t)]
    have hq2_sq : q2 (-s * y) ^ 2 ≤ u * (1 / 4 - (1 - (5 / 4 : ℝ) * u) * t) ^ 2 := by
      have hid : q2 (-s * y) = s * ((1 / 4 - t) * (1 + 5 * u * t)) := by
        dsimp only [q2, u, t]; ring
      have hnn : 0 ≤ (1 / 4 - t) * (1 + 5 * u * t) := mul_nonneg (by linarith) (by positivity)
      have hub : (1 / 4 - t) * (1 + 5 * u * t) ≤ 1 / 4 - (1 - (5 / 4 : ℝ) * u) * t := by
        nlinarith [sq_nonneg t]
      rw [hid, mul_pow]
      have hsq_b : ((1 / 4 - t) * (1 + 5 * u * t)) ^ 2 ≤ (1 / 4 - (1 - (5 / 4 : ℝ) * u) * t) ^ 2 :=
        by simpa only [sq] using mul_self_le_mul_self hnn hub
      exact mul_le_mul_of_nonneg_left hsq_b hu0.le
    have hp1_sq : q1 (-s * y) ^ 2 ≤ (1 / 2 - (5 / 32 : ℝ) * u + (1 / 2 : ℝ) * u * t) ^ 2 :=
      by simpa only [sq] using mul_self_le_mul_self hq1_nn hq1_ub
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hp1_sq hq2_sq) (by positivity))
      (squareCalib_low_cvx hu0 hu1 ht0 htl)
  rcases eq_or_lt_of_le (show -s * y ≤ 1 / 2 by linarith [(abs_le.mp hsy3).1]) with heq | hlt
  · have hx_eq : x = 1 / 2 := by linarith
    subst hx_eq; exact h_right
  · let lam : ℝ := (x + s * y) / (1 / 2 + s * y)
    have hden : 0 < 1 / 2 + s * y := by linarith
    have hlam0 : 0 ≤ lam := div_nonneg hpos hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hx_rep : x = (1 - lam) * (-s * y) + lam * (1 / 2) := by
      have hlm : lam * (1 / 2 + s * y) = x + s * y := div_mul_cancel₀ _ hden.ne'
      linear_combination -hlm
    have hq1_le : p1 ≤ (1 - lam) * q1 (-s * y) + lam * q1 (1 / 2) := by
      have hid : (1 - lam) * q1 (-s * y) + lam * q1 (1 / 2) - p1 =
          (5 / 2 : ℝ) * u * (1 / 4 - 3 * t) * lam * (1 - lam) * (1 / 2 + s * y) ^ 2 := by
        change (1 - lam) * q1 (-s * y) + lam * q1 (1 / 2) - q1 x = _
        rw [hx_rep]; dsimp only [q1]; ring
      have hnn : 0 ≤ (5 / 2 : ℝ) * u * (1 / 4 - 3 * t) * lam * (1 - lam) *
          (1 / 2 + s * y) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hlam0)
          (by linarith)) (sq_nonneg _)
      linarith
    have hq2_eq : p2 = (1 - lam) * q2 (-s * y) + lam * q2 (1 / 2) := by
      change q2 x = _; rw [hx_rep]; dsimp only [q2]; ring
    have hsq_cvx : ∀ a b : ℝ,
        ((1 - lam) * a + lam * b) ^ 2 ≤ (1 - lam) * a ^ 2 + lam * b ^ 2 := fun a b => by
      have : (1 - lam) * a ^ 2 + lam * b ^ 2 - ((1 - lam) * a + lam * b) ^ 2 =
          lam * (1 - lam) * (a - b) ^ 2 := by ring
      linarith [mul_nonneg (mul_nonneg hlam0 (show 0 ≤ 1 - lam by linarith)) (sq_nonneg (a - b))]
    have hp1_conv : p1 ^ 2 ≤ (1 - lam) * q1 (-s * y) ^ 2 + lam * q1 (1 / 2) ^ 2 :=
      le_trans (by simpa only [sq] using mul_self_le_mul_self hp1_nn hq1_le) (hsq_cvx _ _)
    have hp2_conv : p2 ^ 2 ≤ (1 - lam) * q2 (-s * y) ^ 2 + lam * q2 (1 / 2) ^ 2 :=
      hq2_eq ▸ hsq_cvx _ _
    calc 36 * (1 + u) * (p1 ^ 2 + p2 ^ 2)
        ≤ (1 - lam) * (36 * (1 + u) * (q1 (-s * y) ^ 2 + q2 (-s * y) ^ 2)) +
            lam * (36 * (1 + u) * (q1 (1 / 2) ^ 2 + q2 (1 / 2) ^ 2)) :=
          le_trans (mul_le_mul_of_nonneg_left (add_le_add hp1_conv hp2_conv) (by positivity))
            (le_of_eq (by ring))
      _ ≤ (1 - lam) * (3 + u) ^ 2 + lam * (3 + u) ^ 2 := add_le_add
          (mul_le_mul_of_nonneg_left h_left (by linarith))
          (mul_le_mul_of_nonneg_left h_right hlam0)
      _ = (3 + u) ^ 2 := by ring

lemma squareCalib_aux_p1 {s : ℝ} (hs0 : 0 ≤ s) (hsl : s ≤ 7 / 10) :
    36 * (1 + s ^ 2) *
      ((1 / 2 - (1 / 6 : ℝ) * s ^ 2) ^ 2 + (s * (1 + (5 / 4 : ℝ) * s) / 6) ^ 2) ≤
      (3 + s ^ 2) ^ 2 := by
  rw [← sub_nonneg]
  have hid : (3 + s ^ 2) ^ 2 - 36 * (1 + s ^ 2) *
      ((1 / 2 - (1 / 6 : ℝ) * s ^ 2) ^ 2 + (s * (1 + (5 / 4 : ℝ) * s) / 6) ^ 2) =
      s ^ 2 * (2 - (5 / 2 : ℝ) * s + (55 / 16 : ℝ) * s ^ 2 - (5 / 2 : ℝ) * s ^ 3 -
        (41 / 16 : ℝ) * s ^ 4) := by ring
  rw [hid]; refine mul_nonneg (sq_nonneg s) ?_
  have hs3 : s ^ 3 ≤ (7 / 10 : ℝ) * s ^ 2 := by
    simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right hsl (sq_nonneg s)
  have hs2 : s ^ 2 ≤ 49 / 100 := by nlinarith
  have hs4 : s ^ 4 ≤ (49 / 100 : ℝ) * s ^ 2 := by
    simpa [show s ^ 4 = s ^ 2 * s ^ 2 by ring] using
      mul_le_mul_of_nonneg_right hs2 (sq_nonneg s)
  have h1 : 0 ≤ 2 - (5 / 2 : ℝ) * s + (319 / 400 : ℝ) * s ^ 2 := by
    nlinarith [sq_nonneg (s - 7 / 10)]
  linarith

lemma squareCalib_aux_p2 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    36 * (1 + s ^ 2) *
      ((1 / 2 - (1 / 6 : ℝ) * s ^ 2) ^ 2 + (s * (1 + (5 / 4 : ℝ) * s) / 8) ^ 2) ≤
      (3 + s ^ 2) ^ 2 := by
  rw [← sub_nonneg]
  have hid : (3 + s ^ 2) ^ 2 - 36 * (1 + s ^ 2) *
      ((1 / 2 - (1 / 6 : ℝ) * s ^ 2) ^ 2 + (s * (1 + (5 / 4 : ℝ) * s) / 8) ^ 2) =
      s ^ 2 * ((39 / 16 : ℝ) - (45 / 32 : ℝ) * s + (1167 / 256 : ℝ) * s ^ 2 -
        (45 / 32 : ℝ) * s ^ 3 - (481 / 256 : ℝ) * s ^ 4) := by ring
  rw [hid]; refine mul_nonneg (sq_nonneg s) ?_
  have hs3 : s ^ 3 ≤ s ^ 2 := by
    simpa [pow_succ, mul_comm, one_mul] using mul_le_mul_of_nonneg_right hs1 (sq_nonneg s)
  have hs4 : s ^ 4 ≤ s ^ 2 := by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    simpa [show s ^ 4 = s ^ 2 * s ^ 2 by ring, one_mul] using
      mul_le_mul_of_nonneg_right hs2 (sq_nonneg s)
  linarith [sq_nonneg (s - 1 / 2)]

lemma squareCalib_aux_p3 {s : ℝ} (hsh : 7 / 10 < s) (hs1 : s ≤ 1) :
    36 * (1 + s ^ 2) *
      ((1 / 2 - (1 / 6 : ℝ) * s ^ 2) ^ 2 + (s * (1 + (9 / 10 : ℝ) * s) / 6) ^ 2) ≤
      (3 + s ^ 2) ^ 2 := by
  rw [← sub_nonneg]
  have hid : (3 + s ^ 2) ^ 2 - 36 * (1 + s ^ 2) *
      ((1 / 2 - (1 / 6 : ℝ) * s ^ 2) ^ 2 + (s * (1 + (9 / 10 : ℝ) * s) / 6) ^ 2) =
      s ^ 2 * (2 - (9 / 5 : ℝ) * s + (419 / 100 : ℝ) * s ^ 2 - (9 / 5 : ℝ) * s ^ 3 -
        (181 / 100 : ℝ) * s ^ 4) := by ring
  rw [hid]; refine mul_nonneg (sq_nonneg s) ?_
  have hs0 : 0 ≤ s := by linarith
  have hs3 : s ^ 3 ≤ s ^ 2 := by
    simpa [pow_succ, mul_comm, one_mul] using mul_le_mul_of_nonneg_right hs1 (sq_nonneg s)
  have hs4 : s ^ 4 ≤ s ^ 2 := by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    simpa [show s ^ 4 = s ^ 2 * s ^ 2 by ring, one_mul] using
      mul_le_mul_of_nonneg_right hs2 (sq_nonneg s)
  linarith [sq_nonneg (s - 9 / 10)]

lemma sqPoly_hi {s x y : ℝ} (hs_pos : 0 < s) (hs1 : s ≤ 1)
    (hx0 : -(1 / 2 : ℝ) ≤ x) (hx1 : x ≤ 1 / 2)
    (hy0 : -(1 / 2 : ℝ) ≤ y) (hy1 : y ≤ 1 / 2) (hpos : 0 ≤ x + s * y) (hth : 1 / 12 < y ^ 2)
    (hp1_nn : 0 ≤ (1 - 2 * s * y) * (1 / 2 - x) -
      (5 / 2 : ℝ) * s ^ 2 * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)) :
    36 * (1 + s ^ 2) *
      (((1 - 2 * s * y) * (1 / 2 - x) -
          (5 / 2 : ℝ) * s ^ 2 * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)) ^ 2 +
        ((1 / 4 - y ^ 2) * (s - 5 * s ^ 2 * x * y)) ^ 2) ≤ (3 + s ^ 2) ^ 2 := by
  set u : ℝ := s ^ 2
  set t : ℝ := y ^ 2
  have hu0 : 0 < u := sq_pos_of_pos hs_pos
  have hu1 : u ≤ 1 := by nlinarith
  have ht1 : t ≤ 1 / 4 := by nlinarith
  have h1m2sy : 0 ≤ 1 - 2 * s * y := by
    rcases le_or_gt y 0 with h | h <;> nlinarith
  set p1 : ℝ :=
    (1 - 2 * s * y) * (1 / 2 - x) - (5 / 2 : ℝ) * u * (1 / 4 - x ^ 2) * (1 / 4 - 3 * t)
  set p2 : ℝ := (1 / 4 - t) * (s - 5 * u * x * y)
  have hp1_ub : p1 ≤ 1 / 2 - (1 / 6 : ℝ) * u := by
    have h1 : (1 - 2 * s * y) * (1 / 2 - x) ≤ 1 / 2 - 2 * u * t := by
      have := mul_le_mul_of_nonneg_left (show 1 / 2 - x ≤ 1 / 2 + s * y by linarith) h1m2sy
      have hid : (1 - 2 * s * y) * (1 / 2 + s * y) = 1 / 2 - 2 * u * t := by
        dsimp only [u, t]; ring
      linarith
    have h2 : -(5 / 2 : ℝ) * u * (1 / 4 - x ^ 2) * (1 / 4 - 3 * t) ≤
        (5 / 8 : ℝ) * u * (3 * t - 1 / 4) := by
      have hx2 : 1 / 4 - x ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg x]
      have ht3 : 0 ≤ (5 / 2 : ℝ) * u * (3 * t - 1 / 4) :=
        mul_nonneg (by positivity) (by linarith)
      exact le_trans (le_of_eq (by ring))
        (le_trans (mul_le_mul_of_nonneg_right hx2 ht3) (le_of_eq (by ring)))
    calc p1 = (1 - 2 * s * y) * (1 / 2 - x) +
            (-(5 / 2 : ℝ) * u * (1 / 4 - x ^ 2) * (1 / 4 - 3 * t)) := by dsimp only [p1]; ring
      _ ≤ (1 / 2 - 2 * u * t) + (5 / 8 : ℝ) * u * (3 * t - 1 / 4) := add_le_add h1 h2
      _ = 1 / 2 - (1 / 6 : ℝ) * u - (1 / 8 : ℝ) * u * (t - 1 / 12) := by ring
      _ ≤ 1 / 2 - (1 / 6 : ℝ) * u := by
          have : 0 ≤ (1 / 8 : ℝ) * u * (t - 1 / 12) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
  have hp1_sq : p1 ^ 2 ≤ (1 / 2 - (1 / 6 : ℝ) * s ^ 2) ^ 2 := by
    have := mul_self_le_mul_self hp1_nn hp1_ub
    dsimp only [u] at this; simpa only [← sq] using this
  have h1msxy : |1 - 5 * s * x * y| ≤ 1 + (5 / 4 : ℝ) * s := by
    have hax : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx0, hx1⟩
    have hay : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy0, hy1⟩
    have : |s * (x * y)| ≤ (1 / 4 : ℝ) * s := by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      have : |x| * |y| ≤ 1 / 4 := by nlinarith [abs_nonneg x, abs_nonneg y]
      nlinarith
    have hb := abs_le.mp this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp2_rew : p2 = (1 / 4 - t) * s * (1 - 5 * s * x * y) := by dsimp only [p2, u]; ring
  rcases le_or_gt s (7 / 10) with hsl | hsh
  · have hp2_ub : |p2| ≤ s * (1 + (5 / 4 : ℝ) * s) / 6 := by
      rw [hp2_rew, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hs_pos]
      have : (1 / 4 - t) * s ≤ s / 6 := by nlinarith
      nlinarith [abs_nonneg (1 - 5 * s * x * y)]
    have hp2_sq : p2 ^ 2 ≤ (s * (1 + (5 / 4 : ℝ) * s) / 6) ^ 2 := by
      have h1 := mul_self_le_mul_self (abs_nonneg p2) hp2_ub
      simpa only [← sq, sq_abs] using h1
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hp1_sq hp2_sq) (by positivity))
      (squareCalib_aux_p1 hs_pos.le hsl)
  · rcases le_or_gt (1 / 8 : ℝ) t with htb | htm
    · have hp2_ub : |p2| ≤ s * (1 + (5 / 4 : ℝ) * s) / 8 := by
        rw [hp2_rew, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hs_pos]
        have hts : (1 / 4 - t) * s ≤ s / 8 := by
          have := mul_le_mul_of_nonneg_right (show 1 / 4 - t ≤ 1 / 8 by linarith) hs_pos.le
          linarith
        calc (1 / 4 - t) * s * |1 - 5 * s * x * y|
            ≤ (s / 8) * (1 + (5 / 4 : ℝ) * s) :=
              mul_le_mul hts h1msxy (abs_nonneg _) (by positivity)
          _ = s * (1 + (5 / 4 : ℝ) * s) / 8 := by ring
      have hp2_sq : p2 ^ 2 ≤ (s * (1 + (5 / 4 : ℝ) * s) / 8) ^ 2 := by
        have h1 := mul_self_le_mul_self (abs_nonneg p2) hp2_ub
        simpa only [← sq, sq_abs] using h1
      exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hp1_sq hp2_sq) (by positivity))
        (squareCalib_aux_p2 hs_pos.le hs1)
    · have hy9 : |y| ≤ 9 / 25 :=
        abs_le_of_sq_le_sq (by dsimp only [t] at htm; linarith) (by norm_num)
      have h9 : |1 - 5 * s * x * y| ≤ 1 + (9 / 10 : ℝ) * s := by
        have hax : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx0, hx1⟩
        have : |s * (x * y)| ≤ (9 / 50 : ℝ) * s := by
          rw [abs_mul, abs_mul, abs_of_pos hs_pos, mul_comm s]
          refine mul_le_mul_of_nonneg_right ?_ hs_pos.le
          exact le_trans (mul_le_mul hax hy9 (abs_nonneg y) (by norm_num)) (le_of_eq (by norm_num))
        have hb := abs_le.mp this
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hp2_ub : |p2| ≤ s * (1 + (9 / 10 : ℝ) * s) / 6 := by
        rw [hp2_rew, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hs_pos]
        have hts : (1 / 4 - t) * s ≤ s / 6 := by
          have := mul_le_mul_of_nonneg_right (show 1 / 4 - t ≤ 1 / 6 by linarith) hs_pos.le
          linarith
        exact le_trans (mul_le_mul hts (by assumption) (abs_nonneg _) (by positivity))
          (le_of_eq (by ring))
      have hp2_sq : p2 ^ 2 ≤ (s * (1 + (9 / 10 : ℝ) * s) / 6) ^ 2 := by
        have h1 := mul_self_le_mul_self (abs_nonneg p2) hp2_ub
        simpa only [← sq, sq_abs] using h1
      exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hp1_sq hp2_sq) (by positivity))
        (squareCalib_aux_p3 hsh hs1)

lemma squareCalib_poly_bound {s x y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx0 : -(1 / 2 : ℝ) ≤ x) (hx1 : x ≤ 1 / 2)
    (hy0 : -(1 / 2 : ℝ) ≤ y) (hy1 : y ≤ 1 / 2) (hpos : 0 ≤ x + s * y) :
    36 * (1 + s ^ 2) *
      (((1 - 2 * s * y) * (1 / 2 - x) -
          (5 / 2 : ℝ) * s ^ 2 * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)) ^ 2 +
        ((1 / 4 - y ^ 2) * (s - 5 * s ^ 2 * x * y)) ^ 2) ≤ (3 + s ^ 2) ^ 2 := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · nlinarith
  set u : ℝ := s ^ 2
  set t : ℝ := y ^ 2
  have hu0 : 0 < u := sq_pos_of_pos hs_pos
  have hu1 : u ≤ 1 := by nlinarith
  have ht0 : 0 ≤ t := sq_nonneg y
  have ht1 : t ≤ 1 / 4 := by nlinarith
  have hsy_le : |s * y| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hs_pos]
    have : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy0, hy1⟩
    nlinarith [abs_nonneg y]
  have h1m2sy : 0 ≤ 1 - 2 * s * y := by linarith [(abs_le.mp hsy_le).2]
  set p1 : ℝ :=
    (1 - 2 * s * y) * (1 / 2 - x) - (5 / 2 : ℝ) * u * (1 / 4 - x ^ 2) * (1 / 4 - 3 * t)
  set p2 : ℝ := (1 / 4 - t) * (s - 5 * u * x * y)
  have hp1_nn : 0 ≤ p1 := by
    have hfac : p1 = (1 / 2 - x) *
        (1 - 2 * s * y - (5 / 2 : ℝ) * u * (1 / 2 + x) * (1 / 4 - 3 * t)) := by
      dsimp only [p1]; ring
    rw [hfac]
    refine mul_nonneg (by linarith) ?_
    rcases le_or_gt t (1 / 12) with htl | hth
    · have h1 : (5 / 2 : ℝ) * u * (1 / 2 + x) * (1 / 4 - 3 * t) ≤
          (5 / 2 : ℝ) * u * (1 / 4 - 3 * t) := by
        have h1x : 1 / 2 + x ≤ 1 := by linarith
        have h1t : 0 ≤ (5 / 2 : ℝ) * u * (1 / 4 - 3 * t) :=
          mul_nonneg (mul_nonneg (by norm_num) hu0.le) (by linarith)
        have := mul_le_mul_of_nonneg_right h1x h1t
        linarith
      have hut : u * t = (s * y) ^ 2 := by dsimp only [u, t]; ring
      nlinarith [sq_nonneg (s * y - 2 / 15)]
    · have : (5 / 2 : ℝ) * u * (1 / 2 + x) * (1 / 4 - 3 * t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (by norm_num) hu0.le) (by linarith)) (by linarith)
      linarith
  rcases le_or_gt t (1 / 12) with htl | hth
  · exact sqPoly_lo hs_pos hs1 hx1 hpos htl hp1_nn
  · exact sqPoly_hi hs_pos hs1 hx0 hx1 hy0 hy1 hpos hth hp1_nn

lemma squareCalibField_norm_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : Eucl 2} (hz : z ∈ centeredSquare) :
    ‖squareCalibField s z‖ ≤ 2 := by
  have hwlog : ∀ q : Eucl 2, q ∈ centeredSquare → 0 ≤ q 0 + s * q 1 →
      ‖squareCalibField s q‖ ≤ 2 := by
    intro q hq hpos
    have h0 := hq 0; have h1 := hq 1; rw [mem_Ioo] at h0 h1
    have hpoly := squareCalib_poly_bound hs0 hs1 h0.1.le h0.2.le h1.1.le h1.2.le hpos
    have hsq : ‖squareCalibField s q‖ ^ 2 ≤ 4 := by
      rw [nsq2]
      simp only [squareCalibField, if_pos hpos, vec2_zero, vec2_one]
      have hrew : (sqFac s * ((1 - 2 * s * q 1) * (1 / 2 - q 0) -
          (5 / 2 : ℝ) * s ^ 2 * (1 / 4 - q 0 ^ 2) * (1 / 4 - 3 * q 1 ^ 2))) ^ 2 +
          (sqFac s * ((1 / 4 - q 1 ^ 2) *
            (s - 2 * ((5 / 2 : ℝ) * s ^ 2) * q 0 * q 1))) ^ 2 =
          sqFac s ^ 2 * (((1 - 2 * s * q 1) * (1 / 2 - q 0) -
            (5 / 2 : ℝ) * s ^ 2 * (1 / 4 - q 0 ^ 2) * (1 / 4 - 3 * q 1 ^ 2)) ^ 2 +
            ((1 / 4 - q 1 ^ 2) * (s - 5 * s ^ 2 * q 0 * q 1)) ^ 2) := by ring
      rw [hrew]
      have hcf : sqFac s ^ 2 = 144 * (1 + s ^ 2) / (3 + s ^ 2) ^ 2 := by
        unfold sqFac
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [hcf, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    nlinarith [norm_nonneg (squareCalibField s q)]
  rcases le_or_gt 0 (z 0 + s * z 1) with hpos | hneg
  · exact hwlog z hz hpos
  · rw [← squareCalibField_even s z]
    have hnz : -z ∈ centeredSquare := fun i => by
      have hi := hz i; rw [mem_Ioo] at hi
      change -(1 / 2 : ℝ) < -z i ∧ -z i < 1 / 2; exact ⟨by linarith, by linarith⟩
    exact hwlog (-z) hnz (by change 0 ≤ -z 0 + s * -z 1; linarith)

lemma sqCal_cont (s : ℝ) : Continuous (squareCalibField s) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  have hx : Continuous (fun z : Eucl 2 => z 0) :=
    (eproj 2 0).continuous
  have hy : Continuous (fun z : Eucl 2 => z 1) :=
    (eproj 2 1).continuous
  fin_cases i
  · have hh : Continuous (fun z : Eucl 2 =>
        if 0 ≤ z 0 + s * z 1 then (1 - 2 * s * z 1) * (1 / 2 - z 0)
        else (1 + 2 * s * z 1) * (1 / 2 + z 0)) :=
      Continuous.if_le
        ((continuous_const.sub (continuous_const.mul hy)).mul (continuous_const.sub hx))
        ((continuous_const.add (continuous_const.mul hy)).mul (continuous_const.add hx))
        continuous_const (hx.add (continuous_const.mul hy))
        (fun z hz => by
          have h0 : z 0 = -s * z 1 := by
            have : (0 : ℝ) = z 0 + s * z 1 := hz; linarith
          dsimp only; rw [h0]; ring)
    exact continuous_const.mul (hh.sub ((continuous_const.mul
      (continuous_const.sub (hx.pow 2))).mul (continuous_const.sub
        (continuous_const.mul (hy.pow 2)))))
  · exact continuous_const.mul ((continuous_const.sub (hy.pow 2)).mul
      (continuous_const.sub ((continuous_const.mul hx).mul hy)))

private lemma seg_ibp {a b : ℝ} (hab : a ≤ b) {p p' q q' P P' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) (hPc : Continuous P) (hP'c : Continuous P')
    (hq : ∀ t, HasDerivAt q (q' t) t) (hqc : Continuous q) (hq'c : Continuous q')
    (heq : ∀ t ∈ Ioo a b, p t = P t ∧ p' t = P' t) :
    ∫ t in a..b, (p t * q' t + p' t * q t) = P b * q b - P a * q a := by
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → p t * q' t + p' t * q t = P t * q' t + P' t * q t := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne] with t htb ht
    rw [uIoc_of_le hab] at ht
    obtain ⟨e1, e2⟩ := heq t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩; rw [e1, e2]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => P t * q t)
      (f' := fun t => P t * q' t + P' t * q t)
      (fun t _ => ((hP t).mul (hq t)).congr_deriv (by ring))
      (((hPc.mul hq'c).add (hP'c.mul hqc)).intervalIntegrable a b)]

private lemma bdd_mul_ii {g q : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgm : Measurable g)
    (hqc : Continuous q) (a b : ℝ) (hgb : ∀ t ∈ uIoc a b, |g t| ≤ M) :
    IntervalIntegrable (fun t => g t * q t) volume a b := by
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hqc.continuousOn
  refine intervalIntegrable_iff.mpr ((integrableOn_const (C := M * max B 0)
    (hs := measure_Ioc_lt_top.ne)).mono' (hgm.mul hqc.measurable).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t (ht : t ∈ uIoc a b)
  rw [Real.norm_eq_abs, abs_mul]
  have hqB : |q t| ≤ B := by simpa [Real.norm_eq_abs] using hB t (uIoc_subset_uIcc ht)
  exact mul_le_mul (hgb t ht) (le_trans hqB (le_max_left B 0)) (abs_nonneg _) hM

lemma squareCalibField_weak_div {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (η : Eucl 2 → ℝ) (hη : ContDiff ℝ ∞ η) (hcs : HasCompactSupport η) :
    ∫ z in centeredSquare, ∑ i : Fin 2,
      squareCalibField s z i * fderiv ℝ η z (stdBasis 2 i) =
      -∫ z in centeredSquare,
        (if 0 ≤ z 0 + s * z 1 then -sqFac s else sqFac s) * η z := by
  let _ := hcs
  let c := sqFac s
  let γ := (5 / 2 : ℝ) * s ^ 2
  have hη1 : ContDiff ℝ 1 η := hη.of_le le_top₁
  let F0 : Eucl 2 → ℝ := fun z => squareCalibField s z 0 * fderiv ℝ η z (stdBasis 2 0)
  let F1 : Eucl 2 → ℝ := fun z => squareCalibField s z 1 * fderiv ℝ η z (stdBasis 2 1)
  have hF0_cont : Continuous F0 := ((eproj 2 0).continuous.comp
    (sqCal_cont s)).mul
    ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hF1_cont : Continuous F1 := ((eproj 2 1).continuous.comp
    (sqCal_cont s)).mul
    ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hsub_K : centeredSquare ⊆ closedBall (0 : Eucl 2) 1 := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
    have : ‖z‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
    nlinarith [norm_nonneg z]
  have hF0_int : IntegrableOn F0 centeredSquare volume :=
    (hF0_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hsub_K
  have hF1_int : IntegrableOn F1 centeredSquare volume :=
    (hF1_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hsub_K
  simp_rw [Fin.sum_univ_two]
  change ∫ z in centeredSquare, (F0 z + F1 z) = _
  rw [integral_add hF0_int hF1_int, int_cSq hF0_int,
    int_cSq hF1_int]
  have hint_x : ∀ y ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2),
      ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), F0 (vec2 x y) =
        -∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2),
          c * ((if 0 ≤ x + s * y then -1 + 2 * s * y else 1 + 2 * s * y) +
            2 * γ * x * (1 / 4 - 3 * y ^ 2)) * η (vec2 x y) := by
    intro y hy
    rw [mem_Ioo] at hy
    have hsy_in : -(1 / 2 : ℝ) ≤ -s * y ∧ -s * y ≤ 1 / 2 := ⟨by nlinarith, by nlinarith⟩
    let p : ℝ → ℝ := fun x => squareCalibField s (vec2 x y) 0
    let q : ℝ → ℝ := fun x => η (vec2 x y)
    let p' : ℝ → ℝ := fun x =>
      c * ((if 0 ≤ x + s * y then -1 + 2 * s * y else 1 + 2 * s * y) +
        2 * γ * x * (1 / 4 - 3 * y ^ 2))
    let q' : ℝ → ℝ := fun x => fderiv ℝ η (vec2 x y) (stdBasis 2 0)
    have hq_deriv : ∀ x : ℝ, HasDerivAt q (q' x) x := fun x => by
      have hline : HasDerivAt (fun t : ℝ => vec2 t y) (stdBasis 2 0) x := by
        let L0 : (Fin 2 → ℝ) →L[ℝ] Eucl 2 :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
        have hpi : HasDerivAt (fun t : ℝ => ![t, y]) (fun j : Fin 2 => (stdBasis 2 0) j) x := by
          rw [hasDerivAt_pi]; intro j; fin_cases j
          · simpa [stdBasis, PiLp.single_apply] using hasDerivAt_id' x
          · simpa [stdBasis, PiLp.single_apply] using hasDerivAt_const x y
        exact L0.hasFDerivAt.comp_hasDerivAt x hpi
      exact (hη1.differentiable one_ne_zero (vec2 x y)).hasFDerivAt.comp_hasDerivAt x hline
    have hvec_cont : Continuous (fun x : ℝ => vec2 x y) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
        fin_cases j <;> [exact continuous_id; exact continuous_const])
    have hF0_ii : ∀ a b : ℝ, IntervalIntegrable (fun x => p x * q' x) volume a b :=
      fun a b => (hF0_cont.comp hvec_cont).intervalIntegrable a b
    have hqc : Continuous q := hη1.continuous.comp hvec_cont
    have hq'c : Continuous q' :=
      ((hη1.continuous_fderiv one_ne_zero).comp hvec_cont).clm_apply continuous_const
    have hseg : ∀ (a b σ : ℝ), a ≤ b →
        (∀ x ∈ Ioo a b, (if 0 ≤ x + s * y then (1 - 2 * s * y) * (1 / 2 - x)
          else (1 + 2 * s * y) * (1 / 2 + x)) = (1 - σ * 2 * s * y) * (1 / 2 - σ * x) ∧
          (if 0 ≤ x + s * y then -1 + 2 * s * y else 1 + 2 * s * y) = -σ + 2 * s * y) →
        σ ^ 2 = 1 →
        ∫ x in a..b, (p x * q' x + p' x * q x) =
          (fun x => c * ((1 - σ * 2 * s * y) * (1 / 2 - σ * x) -
            γ * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2))) b * q b -
          (fun x => c * ((1 - σ * 2 * s * y) * (1 / 2 - σ * x) -
            γ * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2))) a * q a :=
      fun a b σ hab hbr hσ2 => seg_ibp hab
        (P := fun x => c * ((1 - σ * 2 * s * y) * (1 / 2 - σ * x) -
          γ * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)))
        (P' := fun x => c * ((-σ + 2 * s * y) + 2 * γ * x * (1 / 4 - 3 * y ^ 2)))
        (fun x => (((((hasDerivAt_const x (1 / 2 : ℝ)).sub
          ((hasDerivAt_id' x).const_mul σ)).const_mul (1 - σ * 2 * s * y)).sub
          ((((hasDerivAt_const x (1 / 4 : ℝ)).sub (hasDerivAt_pow 2 x)).const_mul γ).mul_const
            (1 / 4 - 3 * y ^ 2))).const_mul c).congr_deriv
          (by linear_combination c * 2 * s * y * hσ2))
        (continuous_const.mul ((continuous_const.mul (continuous_const.sub
          (continuous_const.mul continuous_id))).sub ((continuous_const.mul
          (continuous_const.sub (continuous_pow 2))).mul continuous_const)))
        (continuous_const.mul (continuous_const.add
          ((continuous_const.mul continuous_id).mul continuous_const)))
        hq_deriv hqc hq'c fun x hx => ⟨by
          change c * ((if 0 ≤ x + s * y then (1 - 2 * s * y) * (1 / 2 - x)
            else (1 + 2 * s * y) * (1 / 2 + x)) -
            γ * (1 / 4 - x ^ 2) * (1 / 4 - 3 * y ^ 2)) = _
          rw [(hbr x hx).1],
          by dsimp only [p']; rw [(hbr x hx).2]⟩
    have hleft : ∫ x in (-(1 / 2 : ℝ))..(-s * y), (p x * q' x + p' x * q x) =
        p (-s * y) * q (-s * y) := by
      rw [hseg _ _ (-1) hsy_in.1 (fun x hx => by
        have hn : ¬(0 ≤ x + s * y) := by linarith [hx.2]
        exact ⟨by rw [if_neg hn]; ring, by rw [if_neg hn]; ring⟩) (by norm_num)]
      have he : p (-s * y) = c * ((1 - -1 * 2 * s * y) * (1 / 2 - -1 * (-s * y)) -
          γ * (1 / 4 - (-s * y) ^ 2) * (1 / 4 - 3 * y ^ 2)) := by
        dsimp only [p, squareCalibField, c, γ]
        simp only [vec2_zero, vec2_one, neg_mul, neg_add_cancel, if_pos le_rfl]; ring
      rw [he]; ring
    have hright : ∫ x in (-s * y)..(1 / 2 : ℝ), (p x * q' x + p' x * q x) =
        -(p (-s * y) * q (-s * y)) := by
      rw [hseg _ _ 1 hsy_in.2 (fun x hx => by
        have hp0 : 0 ≤ x + s * y := by linarith [hx.1]
        exact ⟨by rw [if_pos hp0]; ring, by rw [if_pos hp0]⟩) (by norm_num)]
      have he : p (-s * y) = c * ((1 - 1 * 2 * s * y) * (1 / 2 - 1 * (-s * y)) -
          γ * (1 / 4 - (-s * y) ^ 2) * (1 / 4 - 3 * y ^ 2)) := by
        dsimp only [p, squareCalibField, c, γ]
        simp only [vec2_zero, vec2_one, neg_mul, neg_add_cancel, if_pos le_rfl]; ring
      rw [he]; ring
    have hp'q_ii : ∀ a b : ℝ, IntervalIntegrable (fun x => p' x * q x) volume a b :=
      fun a b => bdd_mul_ii (M := |c| * (2 + 4 * |γ| * (|a| + |b|))) (by positivity)
        (Measurable.const_mul ((Measurable.ite (measurableSet_le measurable_const
          (measurable_id.add measurable_const)) measurable_const measurable_const).add
          ((measurable_const.mul measurable_id).mul measurable_const)) c) hqc a b
        fun x hx => by
          have hxc := uIoc_subset_uIcc hx
          have hax : |x| ≤ |a| + |b| := abs_le.mpr
            ⟨by rcases le_total a b with h | h <;>
                [rw [uIcc_of_le h] at hxc; rw [uIcc_of_ge h] at hxc] <;>
                linarith [hxc.1, neg_abs_le a, neg_abs_le b, abs_nonneg a, abs_nonneg b],
             by rcases le_total a b with h | h <;>
                [rw [uIcc_of_le h] at hxc; rw [uIcc_of_ge h] at hxc] <;>
                linarith [hxc.2, le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b]⟩
          have hy2 : |1 / 4 - 3 * y ^ 2| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have hif : |if 0 ≤ x + s * y then -1 + 2 * s * y else 1 + 2 * s * y| ≤ 2 := by
            split_ifs <;> exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add hif ?_))
            (abs_nonneg c)
          change |2 * γ * x * (1 / 4 - 3 * y ^ 2)| ≤ 4 * |γ| * (|a| + |b|)
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hxm := mul_le_mul hax hy2 (abs_nonneg _) (by positivity)
          linarith [mul_le_mul_of_nonneg_left hxm (abs_nonneg γ)]
    have htot : ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (p x * q' x + p' x * q x) = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hF0_ii _ _).add (hp'q_ii _ _)) ((hF0_ii _ _).add (hp'q_ii _ _)), hleft, hright]; ring
    rw [intervalIntegral.integral_add (hF0_ii _ _) (hp'q_ii _ _)] at htot
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
    change ∫ x in (-(1 / 2 : ℝ))..(1 / 2), p x * q' x =
      -∫ x in (-(1 / 2 : ℝ))..(1 / 2), p' x * q x
    linarith
  have hswap : ∀ H : Eucl 2 → ℝ, Continuous H →
      (∫ y in Ioo (-(1 / 2 : ℝ)) (1 / 2), ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), H (vec2 x y)) =
      ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), ∫ y in Ioo (-(1 / 2 : ℝ)) (1 / 2), H (vec2 x y) :=
    fun H hHc => by
      have hK : IntegrableOn (fun p : ℝ × ℝ => H (vec2 p.1 p.2))
          (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) (volume.prod volume) :=
        (hHc.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j =>
          by fin_cases j <;> [exact continuous_fst; exact continuous_snd]))
          ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, ← Measure.prod_restrict] at hK
      exact (integral_integral_swap (hK.mono_measure (Measure.prod_mono
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)))).symm
  have hF1_swap := hswap F1 hF1_cont
  have hint_y : ∀ x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2),
      ∫ y in Ioo (-(1 / 2 : ℝ)) (1 / 2), F1 (vec2 x y) =
        -∫ y in Ioo (-(1 / 2 : ℝ)) (1 / 2),
          c * (-2 * s * y - 2 * γ * x * (1 / 4 - 3 * y ^ 2)) * η (vec2 x y) := by
    intro x _
    let r : ℝ → ℝ := fun y => c * ((1 / 4 - y ^ 2) * (s - 2 * γ * x * y))
    let r' : ℝ → ℝ := fun y => c * (-2 * s * y - 2 * γ * x * (1 / 4 - 3 * y ^ 2))
    let q : ℝ → ℝ := fun y => η (vec2 x y)
    let q' : ℝ → ℝ := fun y => fderiv ℝ η (vec2 x y) (stdBasis 2 1)
    have hr_d : ∀ y : ℝ, HasDerivAt r (r' y) y := fun y => by
      have h1 : HasDerivAt (fun t : ℝ => 1 / 4 - t ^ 2) (-2 * y) y := by
        have := (hasDerivAt_const y (1 / 4 : ℝ)).sub (hasDerivAt_pow 2 y)
        exact this.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => s - 2 * γ * x * t) (-2 * γ * x) y := by
        have := (hasDerivAt_const y s).sub ((hasDerivAt_id' y).const_mul (2 * γ * x))
        exact this.congr_deriv (by ring)
      have := (h1.mul h2).const_mul c
      exact this.congr_deriv (by ring)
    have hq_d : ∀ y : ℝ, HasDerivAt q (q' y) y := fun y => by
      have hline : HasDerivAt (fun t : ℝ => vec2 x t) (stdBasis 2 1) y := by
        let L0 : (Fin 2 → ℝ) →L[ℝ] Eucl 2 :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
        have hpi : HasDerivAt (fun t : ℝ => ![x, t]) (fun j : Fin 2 => (stdBasis 2 1) j) y := by
          rw [hasDerivAt_pi]; intro j; fin_cases j
          · simpa [stdBasis, PiLp.single_apply] using hasDerivAt_const y x
          · simpa [stdBasis, PiLp.single_apply] using hasDerivAt_id' y
        exact L0.hasFDerivAt.comp_hasDerivAt y hpi
      exact (hη1.differentiable one_ne_zero (vec2 x y)).hasFDerivAt.comp_hasDerivAt y hline
    have hvc : Continuous (fun y : ℝ => vec2 x y) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
        fin_cases j <;> [exact continuous_const; exact continuous_id])
    have hc1 : Continuous (fun y => r y * q' y) := hF1_cont.comp hvc
    have hc2 : Continuous (fun y => r' y * q y) :=
      (continuous_const.mul ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_const.sub (continuous_const.mul
          (continuous_pow 2)))))).mul
        (hη1.continuous.comp hvc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => r y * q y) (f' := fun y => r y * q' y + r' y * q y)
      (fun y _ => by exact ((hr_d y).mul (hq_d y)).congr_deriv (by ring))
      ((hc1.add hc2).intervalIntegrable (-(1 / 2)) (1 / 2))
    have hr1 : r (-(1 / 2)) = 0 := by dsimp only [r]; ring
    have hr2 : r (1 / 2) = 0 := by dsimp only [r]; ring
    rw [hr1, hr2, zero_mul, zero_mul, sub_self,
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      at hftc
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
    change ∫ y in (-(1 / 2 : ℝ))..(1 / 2), r y * q' y =
      -∫ y in (-(1 / 2 : ℝ))..(1 / 2), r' y * q y
    linarith
  let G0 : Eucl 2 → ℝ := fun z =>
    c * ((if 0 ≤ z 0 + s * z 1 then -1 + 2 * s * z 1 else 1 + 2 * s * z 1) +
      2 * γ * z 0 * (1 / 4 - 3 * z 1 ^ 2)) * η z
  let G1 : Eucl 2 → ℝ := fun z =>
    c * (-2 * s * z 1 - 2 * γ * z 0 * (1 / 4 - 3 * z 1 ^ 2)) * η z
  have hG1_cont : Continuous G1 := by
    have hx := (eproj 2 0).continuous
    have hy := (eproj 2 1).continuous
    exact (continuous_const.mul ((continuous_const.mul hy).sub
      ((continuous_const.mul hx).mul (continuous_const.sub
        (continuous_const.mul (hy.pow 2)))))).mul hη1.continuous
  have hG1_int : IntegrableOn G1 centeredSquare volume :=
    (hG1_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hsub_K
  have hG0_int : IntegrableOn G0 centeredSquare volume := by
    have hx := (eproj 2 0).continuous.measurable
    have hy := (eproj 2 1).continuous.measurable
    have hmeas : Measurable G0 :=
      (measurable_const.mul ((Measurable.ite (measurableSet_le measurable_const
        (hx.add (measurable_const.mul hy))) (measurable_const.add (measurable_const.mul hy))
        (measurable_const.add (measurable_const.mul hy))).add
        ((measurable_const.mul hx).mul (measurable_const.sub
          (measurable_const.mul (hy.pow_const 2)))))).mul hη1.continuous.measurable
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Eucl 2) 1).exists_bound_of_continuousOn
      hη1.continuous.continuousOn
    refine (integrableOn_const (C := |c| * (2 + 2 * |γ|) * max B 0)
      (hs := isBdd_cSq.measure_lt_top.ne)).mono' hmeas.aestronglyMeasurable
      ((ae_restrict_mem isOpen_cSq.measurableSet).mono fun z hz => ?_)
    have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
    dsimp only [G0]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hqb : |η z| ≤ max B 0 :=
      le_trans (by simpa only [Real.norm_eq_abs] using hB z (hsub_K hz)) (le_max_left B 0)
    have hmid : |(if 0 ≤ z 0 + s * z 1 then -1 + 2 * s * z 1 else 1 + 2 * s * z 1) +
        2 * γ * z 0 * (1 / 4 - 3 * z 1 ^ 2)| ≤ 2 + 2 * |γ| := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · by_cases h : 0 ≤ z 0 + s * z 1
        · rw [if_pos h, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
        · rw [if_neg h, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hz0b : |z 0| ≤ 1 / 2 := abs_le.mpr ⟨h0.1.le, h0.2.le⟩
        have hz1b : |1 / 4 - 3 * z 1 ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have h1 : |γ| * |z 0| ≤ |γ| * (1 / 2) := mul_le_mul_of_nonneg_left hz0b (abs_nonneg γ)
        have h2 : (2 * (|γ| * |z 0|)) * |1 / 4 - 3 * z 1 ^ 2| ≤ |γ| := by
          have := mul_le_mul (show 2 * (|γ| * |z 0|) ≤ 2 * (|γ| * (1 / 2)) by linarith)
            hz1b (abs_nonneg _) (by positivity)
          linarith
        have he1 : 2 * |γ| * |z 0| * |1 / 4 - 3 * z 1 ^ 2| =
            (2 * (|γ| * |z 0|)) * |1 / 4 - 3 * z 1 ^ 2| := by ring
        rw [he1]; linarith [abs_nonneg γ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmid (abs_nonneg c)) hqb (abs_nonneg _)
      (mul_nonneg (abs_nonneg c) (by positivity))
  have h1_eq : (∫ y in Ioo (-(1 / 2 : ℝ)) (1 / 2), ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2),
      F0 (vec2 x y)) = -∫ z in centeredSquare, G0 z := by
    rw [int_cSq hG0_int, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun y hy => hint_x y hy
  have hG1_swap := (hswap G1 hG1_cont).symm
  have h2_eq : (∫ y in Ioo (-(1 / 2 : ℝ)) (1 / 2), ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2),
      F1 (vec2 x y)) = -∫ z in centeredSquare, G1 z := by
    rw [hF1_swap, int_cSq hG1_int, ← hG1_swap, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => hint_y x hx
  rw [h1_eq, h2_eq, ← neg_add, ← integral_add hG0_int hG1_int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [G0, G1, c]
  by_cases h : 0 ≤ z 0 + s * z 1
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

lemma integral_abs_linear_centeredSquare {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ z in centeredSquare, |z 0 + s * z 1| = (3 + s ^ 2) / 12 := by
  have hc : Continuous (fun z : Eucl 2 => |z 0 + s * z 1|) :=
    continuous_abs.comp ((eproj 2 0).continuous.add
      (continuous_const.mul (eproj 2 1).continuous))
  have hint : IntegrableOn (fun z : Eucl 2 => |z 0 + s * z 1|) centeredSquare volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set fun z hz => by
      rw [mem_closedBall, dist_zero_right]
      have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
      have : ‖z‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
      nlinarith [norm_nonneg z]
  rw [int_cSq hint]
  have hinner : ∀ y ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2),
      ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), |x + s * y| = 1 / 4 + s ^ 2 * y ^ 2 := by
    intro y hy
    rw [mem_Ioo] at hy
    have hsy : -(1 / 2 : ℝ) ≤ -s * y ∧ -s * y ≤ 1 / 2 := ⟨by nlinarith, by nlinarith⟩
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
    have hcx : Continuous (fun x : ℝ => |x + s * y|) :=
      continuous_abs.comp (continuous_id.add continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcx.intervalIntegrable (-(1 / 2)) (-s * y)) (hcx.intervalIntegrable (-s * y) (1 / 2))]
    have hL : ∫ x in (-(1 / 2 : ℝ))..(-s * y), |x + s * y| = (1 / 2 - s * y) ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => -(x + s * y)) (by
        rw [uIcc_of_le hsy.1]; intro x ⟨_, hx2⟩; exact abs_of_nonpos (by linarith)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => -(x ^ 2 / 2 + s * y * x)) (f' := fun x => -(x + s * y))
          (fun x _ => by
            have := (((hasDerivAt_pow 2 x).div_const 2).add
              ((hasDerivAt_id' x).const_mul (s * y))).neg
            exact this.congr_deriv (by ring))
          ((continuous_id.add continuous_const).neg.intervalIntegrable _ _)]
      ring
    have hR : ∫ x in (-s * y)..(1 / 2 : ℝ), |x + s * y| = (1 / 2 + s * y) ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => x + s * y) (by
        rw [uIcc_of_le hsy.2]; intro x ⟨hx1, _⟩; exact abs_of_nonneg (by linarith)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => x ^ 2 / 2 + s * y * x) (f' := fun x => x + s * y)
          (fun x _ => by
            have := ((hasDerivAt_pow 2 x).div_const 2).add
              ((hasDerivAt_id' x).const_mul (s * y))
            exact this.congr_deriv (by ring))
          ((continuous_id.add continuous_const).intervalIntegrable _ _)]
      ring
    rw [hL, hR]; ring
  simp only [vec2_zero, vec2_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => y / 4 + s ^ 2 * (y ^ 3 / 3)) (f' := fun y => 1 / 4 + s ^ 2 * y ^ 2)
      (fun y _ => by
        have := ((hasDerivAt_id' y).div_const 4).add
          (((hasDerivAt_pow 3 y).div_const 3).const_mul (s ^ 2))
        exact this.congr_deriv (by ring))
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _)]
  ring

/-- **Sharp Translation Estimate on `(-1/2, 1/2)^2`**:
`‖b‖ ≤ 2 * ‖Du - w‖_{M(Q)} + 3√2 * ‖u‖_{L^1(Q)}` for every `u ∈ BV(Q)` and
`w(z) = (b_0 - a z_1, b_1 + a z_0)`. -/
theorem centeredSquare_translation_bound {u : Eucl 2 → ℝ} (hu : IsBV 2 centeredSquare u)
    (b : Eucl 2) (a : ℝ) :
    ‖b‖ ≤ 2 * tvGradSub 2 centeredSquare u (pKill b a) +
      3 * Real.sqrt 2 * l1Norm 2 centeredSquare u := by
  have hsub_K : centeredSquare ⊆ closedBall (0 : Eucl 2) 1 := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
    have : ‖z‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
    nlinarith [norm_nonneg z]
  have hpk_int : ∀ (q : Eucl 2) (β : ℝ), IntegrableOn (pKill q β) centeredSquare volume :=
    fun q β => ((((cd_eucl (n := ∞)).mpr (fun i => by
      fin_cases i
      · exact contDiff_const.sub
          (contDiff_const.mul (eproj 2 1).contDiff)
      · exact contDiff_const.add
          (contDiff_const.mul
            (eproj 2 0).contDiff))).continuous).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set hsub_K
  have hcore : ∀ (v : Eucl 2) (α : ℝ) (f : Eucl 2 → ℝ),
      IsBV 2 centeredSquare f → 0 < v 0 → 0 ≤ v 1 → v 1 ≤ v 0 →
        ‖v‖ ≤ 2 * tvGradSub 2 centeredSquare f (pKill v α) +
          3 * Real.sqrt 2 * l1Norm 2 centeredSquare f := by
    intro v α f hf hv0 hv1 hle
    let s : ℝ := v 1 / v 0
    have hs0 : 0 ≤ s := div_nonneg hv1 hv0.le
    have hs1 : s ≤ 1 := (div_le_one hv0).mpr hle
    have hv_norm : ‖v‖ = v 0 * Real.sqrt (1 + s ^ 2) := by
      have hsq : ‖v‖ ^ 2 = (v 0 * Real.sqrt (1 + s ^ 2)) ^ 2 := by
        rw [nsq2, mul_pow, Real.sq_sqrt (by positivity)]
        dsimp only [s]; field_simp
      nlinarith [norm_nonneg v, mul_nonneg hv0.le (Real.sqrt_nonneg (1 + s ^ 2))]
    let ψ := squareCalibField s
    let g : Eucl 2 → ℝ := fun z =>
      if 0 ≤ z 0 + s * z 1 then -sqFac s else sqFac s
    have hg_meas : Measurable g := Measurable.ite
      (measurableSet_le measurable_const
        ((eproj 2 0).continuous.measurable.add
          (measurable_const.mul (eproj 2 1).continuous.measurable)))
      measurable_const measurable_const
    have hg_bound : ∀ z ∈ centeredSquare, |g z| ≤ 3 * Real.sqrt 2 := fun z _ => by
      dsimp only [g]
      by_cases h : 0 ≤ z 0 + s * z 1
      · rw [if_pos h, abs_neg, abs_of_nonneg (squareCalibFactor_nonneg s)]
        exact squareCalibFactor_le s
      · rw [if_neg h, abs_of_nonneg (squareCalibFactor_nonneg s)]
        exact squareCalibFactor_le s
    have hcal := (star_calibration_pairing isOpen_cSq isBdd_cSq
      convex_centeredSquare (fun _ => by change (0 : ℝ) ∈ Ioo _ _; norm_num)
      (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 3 * Real.sqrt 2)
      (sqCal_cont s).continuousOn
      (fun z hz => squareCalibField_norm_le hs0 hs1 hz)
      hg_meas.aestronglyMeasurable hg_bound (squareCalibField_weak_div hs0 hs1) hf
      (hpk_int v α)).1
    suffices hpair : ∫ z in centeredSquare, inner ℝ (pKill v α z) (ψ z) = ‖v‖ by linarith
    have hi_b : IntegrableOn (fun z => inner ℝ v (ψ z)) centeredSquare volume :=
      ((continuous_const.inner (sqCal_cont s)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set hsub_K
    have hi_rot : IntegrableOn (fun z => α * (-z 1 * ψ z 0 + z 0 * ψ z 1))
        centeredSquare volume :=
      ((continuous_const.mul ((((eproj 2 1).continuous.neg).mul
        ((eproj 2 0).continuous.comp
          (sqCal_cont s))).add
        (((eproj 2 0).continuous).mul
          ((eproj 2 1).continuous.comp
            (sqCal_cont s))))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set hsub_K
    have hsplit : ∫ z in centeredSquare, inner ℝ (pKill v α z) (ψ z) =
        (∫ z in centeredSquare, inner ℝ v (ψ z)) +
          ∫ z in centeredSquare, α * (-z 1 * ψ z 0 + z 0 * ψ z 1) := by
      rw [← integral_add hi_b hi_rot]
      exact integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only [pKill]; rw [inn2, inn2]; dsimp; ring)
    have hrot_zero : ∫ z in centeredSquare, α * (-z 1 * ψ z 0 + z 0 * ψ z 1) = 0 := by
      let F : Eucl 2 → ℝ := indicator centeredSquare
        (fun z => α * (-z 1 * ψ z 0 + z 0 * ψ z 1))
      have hneg_mem : ∀ z : Eucl 2, -z ∈ centeredSquare ↔ z ∈ centeredSquare := fun z =>
        forall_congr' fun i => by
          simp only [mem_Ioo]; change (-(1 / 2 : ℝ) < -z i ∧ -z i < 1 / 2) ↔ _
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hodd : ∀ z : Eucl 2, F (-z) = -F z := fun z => by
        by_cases hz : z ∈ centeredSquare
        · simp only [F, indicator_of_mem hz, indicator_of_mem ((hneg_mem z).mpr hz),
            ψ, squareCalibField_even s z]
          have h0 : (-z) 0 = -z 0 := rfl; have h1 : (-z) 1 = -z 1 := rfl
          rw [h0, h1]; ring
        · simp [F, indicator_of_notMem hz,
            indicator_of_notMem (fun h => hz ((hneg_mem z).mp h))]
      have hself : ∫ z : Eucl 2, F z = -(∫ z : Eucl 2, F z) := by
        conv_lhs => rw [← integral_neg_eq_self F volume]
        simp_rw [hodd]; exact integral_neg F
      rw [← integral_indicator isOpen_cSq.measurableSet]
      exact CharZero.eq_neg_self_iff.mp hself
    have htrans_val : ∫ z in centeredSquare, inner ℝ v (ψ z) = ‖v‖ := by
      let φcut : ContDiffBump (0 : Eucl 2) := ⟨2, 3, by norm_num, by norm_num⟩
      let η : Eucl 2 → ℝ := fun z => φcut z * (z 0 + s * z 1)
      have hη_cd : ContDiff ℝ ∞ η := φcut.contDiff.mul
        ((eproj 2 0).contDiff.add
          (contDiff_const.mul (eproj 2 1).contDiff))
      have hη_cs : HasCompactSupport η := φcut.hasCompactSupport.mul_right
      have hQ_sub : centeredSquare ⊆ ball (0 : Eucl 2) 2 := fun z hz => by
        rw [mem_ball, dist_zero_right]
        have h1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hsub_K hz
        linarith
      have hη_eq : ∀ z ∈ ball (0 : Eucl 2) 2, η z = z 0 + s * z 1 := fun z hz => by
        dsimp only [η]; rw [φcut.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
      have hwk := squareCalibField_weak_div hs0 hs1 η hη_cd hη_cs
      have hlhs : ∫ z in centeredSquare, ∑ i : Fin 2, ψ z i * fderiv ℝ η z (stdBasis 2 i) =
          ∫ z in centeredSquare, (ψ z 0 + s * ψ z 1) := by
        refine setIntegral_congr_fun isOpen_cSq.measurableSet fun z hz => ?_
        have hev : η =ᶠ[𝓝 z] fun q : Eucl 2 => q 0 + s * q 1 := by
          filter_upwards [isOpen_ball.mem_nhds (hQ_sub hz)] with q hq; exact hη_eq q hq
        have hfd : HasFDerivAt (fun q : Eucl 2 => q 0 + s * q 1)
            ((eproj 2 0) +
              s • (eproj 2 1)) z :=
          (eproj 2 0).hasFDerivAt.add
            ((eproj 2 1).hasFDerivAt.const_mul s)
        dsimp only; rw [Fin.sum_univ_two, hev.fderiv_eq, hfd.fderiv]
        have h0 : ((eproj 2 0) +
            s • (eproj 2 1)) (stdBasis 2 0) = 1 := by
          change (stdBasis 2 0) 0 + s * (stdBasis 2 0) 1 = 1
          simp [stdBasis]
        have h1 : ((eproj 2 0) +
            s • (eproj 2 1)) (stdBasis 2 1) = s := by
          change (stdBasis 2 1) 0 + s * (stdBasis 2 1) 1 = s
          simp [stdBasis]
        rw [h0, h1]; ring
      have hrhs : -∫ z in centeredSquare, g z * η z =
          sqFac s * ∫ z in centeredSquare, |z 0 + s * z 1| := by
        rw [← integral_neg, ← integral_const_mul]
        refine setIntegral_congr_fun isOpen_cSq.measurableSet fun z hz => ?_
        dsimp only [g]; rw [hη_eq z (hQ_sub hz)]
        by_cases h : 0 ≤ z 0 + s * z 1
        · rw [if_pos h, abs_of_nonneg h]; ring
        · rw [if_neg h, abs_of_neg (not_le.mp h)]; ring
      rw [hlhs, hrhs, integral_abs_linear_centeredSquare hs0 hs1] at hwk
      have hv_in : ∫ z in centeredSquare, inner ℝ v (ψ z) =
          v 0 * ∫ z in centeredSquare, (ψ z 0 + s * ψ z 1) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [s]; rw [inn2]
        have : v 1 = v 0 * (v 1 / v 0) := by field_simp
        conv_lhs => rw [this]
        ring
      rw [hv_in, hwk, hv_norm]; unfold sqFac
      have : 0 < 3 + s ^ 2 := by positivity
      field_simp
    rw [hsplit, hrot_zero, add_zero, htrans_val]
  by_cases hb0 : b = 0
  · subst hb0; rw [norm_zero]
    have h1 := tvSub_nn
      (bdd_tvSub isOpen_cSq.measurableSet hu (hpk_int 0 a))
    have h2 := l1Norm_nonneg 2 centeredSquare u
    have h3 : 0 ≤ 3 * Real.sqrt 2 := by positivity
    nlinarith
  · let s₀ : ℝ := if 0 ≤ b 0 then 1 else -1
    let s₁ : ℝ := if 0 ≤ b 1 then 1 else -1
    have hs₀ : s₀ ^ 2 = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hs₁ : s₁ ^ 2 = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
    have hs₀b : s₀ * b 0 = |b 0| := by
      dsimp only [s₀]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hs₁b : s₁ * b 1 = |b 1| := by
      dsimp only [s₁]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    let sw : Bool := if |b 0| < |b 1| then true else false
    let S : Eucl 2 ≃ₗᵢ[ℝ] Eucl 2 :=
      if sw then orth2 s₁ s₀ hs₁ hs₀ true else orth2 s₀ s₁ hs₀ hs₁ false
    have hSQ : ∀ z : Eucl 2, S z ∈ centeredSquare ↔ z ∈ centeredSquare := fun z => by
      have hfl : ∀ (σ t : ℝ), σ ^ 2 = 1 →
          (σ * t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ↔ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
        intro σ t hσ; rcases sq_eq_one_iff.mp hσ with rfl | rfl
        · simp
        · simp only [mem_Ioo, neg_one_mul]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hsw : sw = true
      · dsimp only [S]; rw [if_pos hsw]
        change (∀ i : Fin 2, orth2 s₁ s₀ hs₁ hs₀ true z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ↔
          ∀ i : Fin 2, z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
        rw [Fin.forall_fin_two, Fin.forall_fin_two]
        change (s₁ * z 1 ∈ _ ∧ s₀ * z 0 ∈ _) ↔ _
        rw [hfl s₁ (z 1) hs₁, hfl s₀ (z 0) hs₀, and_comm]
      · dsimp only [S]; rw [if_neg hsw]
        change (∀ i : Fin 2, orth2 s₀ s₁ hs₀ hs₁ false z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ↔
          ∀ i : Fin 2, z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
        rw [Fin.forall_fin_two, Fin.forall_fin_two]
        change (s₀ * z 0 ∈ _ ∧ s₁ * z 1 ∈ _) ↔ _
        rw [hfl s₀ (z 0) hs₀, hfl s₁ (z 1) hs₁]
    let v : Eucl 2 := S b
    have hv_props : 0 < v 0 ∧ 0 ≤ v 1 ∧ v 1 ≤ v 0 := by
      have hmax_pos : 0 < max |b 0| |b 1| := by
        by_contra hle; apply hb0; ext i; fin_cases i
        · exact abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (not_lt.mp hle))
            (abs_nonneg _))
        · exact abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (not_lt.mp hle))
            (abs_nonneg _))
      by_cases hlt : |b 0| < |b 1|
      · have hsw : sw = true := if_pos hlt
        have hv0 : v 0 = |b 1| := by simp [v, S, hsw, orth2, hs₁b]
        have hv1 : v 1 = |b 0| := by simp [v, S, hsw, orth2, hs₀b]
        rw [hv0, hv1]; rw [max_eq_right hlt.le] at hmax_pos
        exact ⟨hmax_pos, abs_nonneg _, hlt.le⟩
      · have hsw : sw = false := if_neg hlt
        have hge : |b 1| ≤ |b 0| := not_lt.mp hlt
        have hv0 : v 0 = |b 0| := by simp [v, S, hsw, orth2, hs₀b]
        have hv1 : v 1 = |b 1| := by simp [v, S, hsw, orth2, hs₁b]
        rw [hv0, hv1]; rw [max_eq_left hge] at hmax_pos
        exact ⟨hmax_pos, abs_nonneg _, hge⟩
    let α : ℝ := (if sw then -(s₀ * s₁) else s₀ * s₁) * a
    have hkill_eq : ∀ z : Eucl 2, S (pKill b a (S.symm z)) = pKill v α z := by
      intro z
      by_cases hsw : sw = true
      · have hS_ap : ∀ q, S q = vec2 (s₁ * q 1) (s₀ * q 0) := fun q => by
          dsimp only [S]; rw [if_pos hsw]; rfl
        have hS_sy : ∀ q, S.symm q = vec2 (s₀ * q 1) (s₁ * q 0) := fun q => by
          dsimp only [S]; rw [if_pos hsw]; rfl
        rw [hS_ap]; dsimp only [pKill, v, α]; rw [hS_sy, hS_ap]
        ext i; fin_cases i
        · simp only [vec2_zero, vec2_one, hsw, ite_true]; ring
        · simp only [vec2_zero, vec2_one, hsw, ite_true]; ring
      · have hS_ap : ∀ q, S q = vec2 (s₀ * q 0) (s₁ * q 1) := fun q => by
          dsimp only [S]; rw [if_neg hsw]; rfl
        have hS_sy : ∀ q, S.symm q = vec2 (s₀ * q 0) (s₁ * q 1) := fun q => by
          dsimp only [S]; rw [if_neg hsw]; rfl
        rw [hS_ap]; dsimp only [pKill, v, α]; rw [hS_sy, hS_ap]
        ext i; fin_cases i
        · simp only [vec2_zero, vec2_one, hsw, Bool.false_eq_true, ite_false]; ring
        · simp only [vec2_zero, vec2_one, hsw, Bool.false_eq_true, ite_false]; ring
    let f : Eucl 2 → ℝ := fun z => u (S.symm z)
    have hpre_Q : S.symm ⁻¹' centeredSquare = centeredSquare := by
      ext z; simpa using (hSQ (S.symm z)).symm
    have himg_S : (fun x => S.symm x) '' centeredSquare = centeredSquare := by
      ext z; simp only [mem_image]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hSQ (S.symm x)).mp (by simpa using hx),
        fun hz => ⟨S z, (hSQ z).mpr hz, S.symm_apply_apply z⟩⟩
    obtain ⟨_, h2, h3, h4, _⟩ := isom_pb S.symm 0 centeredSquare u (pKill b a)
    simp only [add_zero, himg_S, LinearIsometryEquiv.symm_symm] at h2 h3 h4
    have hf_bv : IsBV 2 centeredSquare f := h4 hu
    have hsub_eq : tvGradSub 2 centeredSquare f (pKill v α) =
        tvGradSub 2 centeredSquare u (pKill b a) := by
      have hwk : (fun x => S (pKill b a (S.symm x))) = pKill v α :=
        funext hkill_eq
      unfold tvGradSub; rw [h2, hwk]
    have hsub_le : tvGradSub 2 centeredSquare f (pKill v α) ≤
        tvGradSub 2 centeredSquare u (pKill b a) := hsub_eq.le
    have hl1_f : l1Norm 2 centeredSquare f = l1Norm 2 centeredSquare u := h3.symm
    have hres := hcore v α f hf_bv hv_props.1 hv_props.2.1 hv_props.2.2
    rw [show ‖v‖ = ‖b‖ from S.norm_map b, hl1_f] at hres
    linarith

lemma vol_cSq : volume.real centeredSquare = 1 := by
  have hint_1 : IntegrableOn (fun _ : Eucl 2 => (1 : ℝ)) centeredSquare volume :=
    integrableOn_const (hs := isBdd_cSq.measure_lt_top.ne)
  have h1 : ∫ _ in centeredSquare, (1 : ℝ) = volume.real centeredSquare := by simp
  rw [← h1, int_cSq hint_1]
  have hx : ∀ _y : ℝ, ∫ _x in Ioo (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) = 1 := fun _ => by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioo fun y _ => hx y, hx 0]

lemma int_norm_centeredSquare_le :
    ∫ z in centeredSquare, ‖z‖ ≤ 1 / Real.sqrt 6 := by
  have hsub_K : centeredSquare ⊆ closedBall (0 : Eucl 2) 1 := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
    have : ‖z‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
    nlinarith [norm_nonneg z]
  let c : ℝ := 1 / Real.sqrt 6
  have hc_pos : 0 < c := by positivity
  have hint_norm : IntegrableOn (fun z : Eucl 2 => ‖z‖) centeredSquare volume :=
    (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hsub_K
  have hint_sq : IntegrableOn (fun z : Eucl 2 => ‖z‖ ^ 2) centeredSquare volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set hsub_K
  have hint_1 : IntegrableOn (fun _ : Eucl 2 => (1 : ℝ)) centeredSquare volume :=
    integrableOn_const (hs := isBdd_cSq.measure_lt_top.ne)
  have hmono : ∫ z in centeredSquare, ‖z‖ ≤
      (1 / (2 * c)) * (∫ z in centeredSquare, ‖z‖ ^ 2) +
        (c / 2) * ∫ _ in centeredSquare, (1 : ℝ) := by
    calc ∫ z in centeredSquare, ‖z‖
        ≤ ∫ z in centeredSquare, ((1 / (2 * c)) * ‖z‖ ^ 2 + (c / 2) * 1) :=
          integral_mono hint_norm ((hint_sq.const_mul _).add (hint_1.const_mul _)) fun z => by
            rw [show (1 / (2 * c)) * ‖z‖ ^ 2 + (c / 2) * 1 = (‖z‖ ^ 2 + c ^ 2) / (2 * c) by
              field_simp, le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg (‖z‖ - c)]
      _ = _ := by
          rw [integral_add (hint_sq.const_mul _) (hint_1.const_mul _),
            integral_const_mul, integral_const_mul]
  have hvol1 : ∫ _ in centeredSquare, (1 : ℝ) = 1 := by simp [vol_cSq]
  have hsq_val : ∫ z in centeredSquare, ‖z‖ ^ 2 = 1 / 6 := by
    rw [int_cSq hint_sq]
    have hx : ∀ y : ℝ, ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), ‖vec2 x y‖ ^ 2 = 1 / 12 + y ^ 2 := by
      intro y
      have heq : ∀ x : ℝ, ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := fun x => by rw [nsq2]; rfl
      simp_rw [heq]
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => x ^ 3 / 3 + y ^ 2 * x) (f' := fun x => x ^ 2 + y ^ 2)
          (fun x _ => by
            have := ((hasDerivAt_pow 3 x).div_const 3).add ((hasDerivAt_id' x).const_mul (y ^ 2))
            exact this.congr_deriv (by ring))
          (((continuous_pow 2).add continuous_const).intervalIntegrable _ _)]
      ring
    simp_rw [hx]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => y / 12 + y ^ 3 / 3) (f' := fun y => 1 / 12 + y ^ 2)
        (fun y _ => by
          have := ((hasDerivAt_id' y).div_const 12).add ((hasDerivAt_pow 3 y).div_const 3)
          exact this.congr_deriv (by ring))
        ((continuous_const.add (continuous_pow 2)).intervalIntegrable _ _)]
    ring
  rw [hsq_val, hvol1] at hmono
  have hsimp : (1 / (2 * c)) * (1 / 6 : ℝ) + (c / 2) * 1 = 1 / Real.sqrt 6 := by
    have h6 : (0 : ℝ) < Real.sqrt 6 := by positivity
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    dsimp only [c]; field_simp; nlinarith
  rwa [hsimp] at hmono

/-- Elementary arithmetic gap `3 + √6 / 2 < 3 √2` (equivalent to `12 √2 < 17`, i.e. `288 < 289`). -/
lemma three_add_half_sqrt_six_lt : 3 + Real.sqrt 6 / 2 < 3 * Real.sqrt 2 := by
  have h1 : 12 * Real.sqrt 2 < 17 := by
    have : (12 * Real.sqrt 2) ^ 2 < (17 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h2 : (Real.sqrt 6 / 2) ^ 2 < (3 * Real.sqrt 2 - 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h3 : 0 < 3 * Real.sqrt 2 - 3 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith [Real.sqrt_nonneg 6]

lemma cSq_dec {u : Eucl 2 → ℝ} {w : Eucl 2 → Eucl 2}
    (hu : IsBV 2 centeredSquare u) (hw : IsInKerSymGrad 2 centeredSquare w) :
    tvGrad 2 centeredSquare u ≤
      (3 + Real.sqrt 6 / 2) * tvGradSub 2 centeredSquare u w +
        3 * Real.sqrt 2 * l1Norm 2 centeredSquare u := by
  obtain ⟨b, a, hae⟩ := (mem_kerSymGrad_centeredSquare_iff w).mp hw
  let wk := pKill b a
  rw [tvSub_congr EventuallyEq.rfl hae]
  have hsub_K : centeredSquare ⊆ closedBall (0 : Eucl 2) 1 := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
    have : ‖z‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
    nlinarith [norm_nonneg z]
  have hwk_int : IntegrableOn wk centeredSquare volume :=
    ((((cd_eucl (n := ∞)).mpr (fun i => by
      fin_cases i
      · exact contDiff_const.sub
          (contDiff_const.mul (eproj 2 1).contDiff)
      · exact contDiff_const.add
          (contDiff_const.mul
            (eproj 2 0).contDiff))).continuous).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set hsub_K
  have htri := tv_le_sub_l1 isOpen_cSq.measurableSet hu hwk_int
  have hwk_l1 : ∫ z in centeredSquare, ‖wk z‖ ≤ ‖b‖ + |a| * (1 / Real.sqrt 6) := by
    have hi1 : IntegrableOn (fun _ : Eucl 2 => ‖b‖) centeredSquare volume :=
      integrableOn_const (hs := isBdd_cSq.measure_lt_top.ne)
    have hi2 : IntegrableOn (fun z : Eucl 2 => ‖z‖) centeredSquare volume :=
      (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hsub_K
    calc ∫ z in centeredSquare, ‖wk z‖
        ≤ ∫ z in centeredSquare, (‖b‖ + |a| * ‖z‖) :=
          integral_mono hwk_int.norm (hi1.add (hi2.const_mul |a|)) fun z => by
            dsimp only
            have : wk z = b + a • vec2 (-z 1) (z 0) := by
              ext i; fin_cases i <;> simp [wk, pKill, sub_eq_add_neg]
            rw [this]
            refine le_trans (norm_add_le _ _) (add_le_add_right ?_ _)
            rw [norm_smul, Real.norm_eq_abs]
            have hn2 : ‖vec2 (-z 1) (z 0)‖ = ‖z‖ := by
              have : ‖vec2 (-z 1) (z 0)‖ ^ 2 = ‖z‖ ^ 2 := by
                rw [nsq2, nsq2]; dsimp; ring
              nlinarith [norm_nonneg z, norm_nonneg (vec2 (-z 1) (z 0))]
            rw [hn2]
      _ = ‖b‖ + |a| * ∫ z in centeredSquare, ‖z‖ := by
          rw [integral_add hi1 (hi2.const_mul |a|), integral_const_mul]
          simp [vol_cSq]
      _ ≤ ‖b‖ + |a| * (1 / Real.sqrt 6) :=
          add_le_add_right (mul_le_mul_of_nonneg_left int_norm_centeredSquare_le (abs_nonneg a)) _
  have hrot := centeredSquare_rotation_bound hu b a
  have htrans := centeredSquare_translation_bound hu b a
  have h3s6 : 3 * (1 / Real.sqrt 6) = Real.sqrt 6 / 2 := by
    have : (0 : ℝ) < Real.sqrt 6 := by positivity
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp; nlinarith
  have harot : |a| * (1 / Real.sqrt 6) ≤
      (Real.sqrt 6 / 2) * tvGradSub 2 centeredSquare u wk := by
    calc |a| * (1 / Real.sqrt 6)
        ≤ (3 * tvGradSub 2 centeredSquare u wk) * (1 / Real.sqrt 6) :=
          mul_le_mul_of_nonneg_right hrot (by positivity)
      _ = (Real.sqrt 6 / 2) * tvGradSub 2 centeredSquare u wk := by rw [← h3s6]; ring
  linarith

lemma exists_cutoff {N : ℕ} {Ω : Set (Eucl N)} (hΩ : IsOpen Ω)
    {K : Set (Eucl N)} (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ ζ : Eucl N → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∧
      (∀ x : Eucl N, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧ ∀ x ∈ K, ζ x = 1 := by
  have hballs : ∀ p ∈ K, ∃ r > 0, closedBall p (2 * r) ⊆ Ω := fun p hp => by
    obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp hΩ p (hsub hp)
    exact ⟨δ / 3, by positivity, Subset.trans (closedBall_subset_ball (by linarith)) hs⟩
  choose rad hrad_pos hrad_sub using fun p : K => hballs p.1 p.2
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover
    (fun p : K => ball p.1 (rad p)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrad_pos ⟨x, hx⟩)⟩)
  let bp : K → ContDiffBump (0 : Eucl N) := fun p =>
    ⟨rad p, 2 * rad p, hrad_pos p, by linarith [hrad_pos p]⟩
  let ζ : Eucl N → ℝ := fun x => 1 - ∏ p ∈ F, (1 - bp p (x - p.1))
  have hζ_cd : ContDiff ℝ ∞ ζ := contDiff_const.sub
    (by
      have hmem : ∀ s : Finset {x : Eucl N // x ∈ K}, ContDiff ℝ ∞
          (fun x : Eucl N => ∏ p ∈ s, (1 - bp p (x - p.1))) := by
        intro s; classical refine Finset.induction_on s contDiff_const fun p s hp ih => ?_
        simp_rw [Finset.prod_insert hp]
        exact (contDiff_const.sub ((bp p).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
      exact hmem F)
  have hζ_b : ∀ x : Eucl N, 0 ≤ ζ x ∧ ζ x ≤ 1 := fun x =>
    ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun p _ => sub_nonneg.mpr (bp p).le_one)
      (fun p _ => sub_le_self 1 (bp p).nonneg)),
     sub_le_self 1 (Finset.prod_nonneg fun p _ => sub_nonneg.mpr (bp p).le_one)⟩
  have hζ_one : ∀ x ∈ K, ζ x = 1 := fun x hx => by
    have hmem := hF_cov hx
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨p, hpF, hxp⟩
    have h1 : bp p (x - p.1) = 1 := (bp p).one_of_mem_closedBall
      (by rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact (mem_ball.mp hxp).le)
    dsimp only [ζ]; rw [Finset.prod_eq_zero hpF (by rw [h1, sub_self]), sub_zero]
  let Kζ : Set (Eucl N) := ⋃ p ∈ F, closedBall p.1 (2 * rad p)
  have hKζ_c : IsCompact Kζ :=
    F.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall p.1 (2 * rad p)
  have hζ_ts : tsupport ζ ⊆ Kζ := closure_minimal (fun x hx => by
    rw [Function.mem_support] at hx
    by_contra hnot; apply hx
    have hall : ∀ p ∈ F, bp p (x - p.1) = 0 := fun p hp => by
      by_contra hnz
      have hm : x - p.1 ∈ Function.support (bp p) := hnz
      rw [(bp p).support_eq, mem_ball, dist_zero_right, ← dist_eq_norm] at hm
      exact hnot (mem_iUnion₂.mpr ⟨p, hp, hm.le⟩)
    dsimp only [ζ]; rw [Finset.prod_eq_one fun p hp => by rw [hall p hp, sub_zero], sub_self])
    hKζ_c.isClosed
  exact ⟨ζ, hζ_cd, HasCompactSupport.of_support_subset_isCompact hKζ_c
    (Subset.trans subset_closure hζ_ts),
    Subset.trans hζ_ts (iUnion₂_subset fun p _ => hrad_sub p), hζ_b, hζ_one⟩

/-- Exact `BV` membership and total-variation values for affine functions `u(x) = ⟨b, x⟩ + c` with
constant gradient field `w ≡ b` on any bounded open set `Ω ⊂ ℝ^N`. -/
lemma affine_isBV_and_norms {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (b : Eucl N) (c : ℝ) :
    IsBV N Ω (fun x => inner ℝ b x + c) ∧
      IsInKerSymGrad N Ω (fun _ => b) ∧
      tvGrad N Ω (fun x => inner ℝ b x + c) = ‖b‖ * volume.real Ω ∧
      tvGradSub N Ω (fun x => inner ℝ b x + c) (fun _ => b) = 0 := by
  let u : Eucl N → ℝ := fun x => inner ℝ b x + c
  have hu_cd : ContDiff ℝ 1 u := (contDiff_const.inner ℝ contDiff_id).add contDiff_const
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl N)).mp hΩ_bdd
  have hu_int : IntegrableOn u Ω volume :=
    (hu_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hpair : ∀ φ : Eucl N → Eucl N, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, u x * divergence N φ x = -∫ x in Ω, inner ℝ b (φ x) := by
    intro φ hc hcs hts
    rw [integral_mul_divergence_c1 hΩ_open.measurableSet hu_cd hc hcs hts]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hfd : HasFDerivAt u (innerSL ℝ b : Eucl N →L[ℝ] ℝ) x :=
      (innerSL ℝ b : Eucl N →L[ℝ] ℝ).hasFDerivAt.add_const c
    dsimp only; rw [hfd.fderiv, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hib : inner ℝ b (stdBasis N i) = b i := by
      simp [PiLp.inner_apply, stdBasis, PiLp.single_apply]
    change inner ℝ b (stdBasis N i) * φ x i = φ x i * b i
    rw [hib, mul_comm]
  have hub : ∀ r ∈ tvGradSet N Ω u, r ≤ ‖b‖ * volume.real Ω := by
    rintro r ⟨φ, hφ, rfl⟩
    rw [hpair φ hφ.1 hφ.2.1 hφ.2.2.1, ← integral_neg]
    have hi1 := (intOn_inner
      (((continuous_const (y :=
        b)).locallyIntegrable.locallyIntegrableOn _)) hφ.1 hφ.2.1 hφ.2.2.1).neg
    have hi2 : IntegrableOn (fun _ : Eucl N => ‖b‖) Ω volume :=
      integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne)
    calc ∫ x in Ω, -inner ℝ b (φ x) ≤ ∫ _ in Ω, ‖b‖ :=
          setIntegral_mono_on hi1 hi2 hΩ_open.measurableSet fun x hx =>
            le_trans (le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _))
              (by simpa using mul_le_mul_of_nonneg_left (hφ.2.2.2 x hx) (norm_nonneg b))
      _ = ‖b‖ * volume.real Ω := by simp [mul_comm]
  have hbdd : BddAbove (tvGradSet N Ω u) := ⟨‖b‖ * volume.real Ω, hub⟩
  have hker : IsInKerSymGrad N Ω (fun _ => b) :=
    kf_mem_ker hΩ_open.measurableSet (A := 0) (by simp) b
      (Eventually.of_forall fun _ =>
        by ext i; change b i = (0 : Matrix _ _ ℝ).mulVec _ i + b i; simp)
  have hsub0 : tvGradSub N Ω u (fun _ => b) = 0 :=
    le_antisymm (csSup_le ⟨0, 0, adm_zero N Ω, by simp [div_zero]⟩ fun r ⟨φ, hφ, hr⟩ => by
      rw [hr, integral_add (intOn_mul_div hu_int hφ.1 hφ.2.1)
        (intOn_inner ((continuous_const (y := b)).locallyIntegrable.locallyIntegrableOn _)
          hφ.1 hφ.2.1 hφ.2.2.1), hpair φ hφ.1 hφ.2.1 hφ.2.2.1, neg_add_cancel])
      (tvSub_nn (bdd_tvSub hΩ_open.measurableSet ⟨hu_int, hbdd⟩
        (integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne))))
  have htv_ge : ‖b‖ * volume.real Ω ≤ tvGrad N Ω u := by
    rcases eq_or_lt_of_le (norm_nonneg b) with hb0 | hb_pos
    · rw [← hb0, zero_mul]; exact tvGrad_nonneg hbdd
    · suffices heps : ∀ ε > 0, ‖b‖ * (volume.real Ω - ε) ≤ tvGrad N Ω u by
        by_contra hlt
        have hgt : 0 < ‖b‖ * volume.real Ω - tvGrad N Ω u := sub_pos.mpr (lt_of_not_ge hlt)
        have h1 := heps ((‖b‖ * volume.real Ω - tvGrad N Ω u) / (2 * ‖b‖)) (by positivity)
        have h2 : ‖b‖ * ((‖b‖ * volume.real Ω - tvGrad N Ω u) / (2 * ‖b‖)) =
            (‖b‖ * volume.real Ω - tvGrad N Ω u) / 2 := by field_simp
        linarith
      intro ε hε
      have hfin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
      obtain ⟨K, hK_sub, hK_c, hK_m⟩ :
          ∃ K ⊆ Ω, IsCompact K ∧ volume.real Ω - ε ≤ volume.real K := by
        rcases le_or_gt (volume.real Ω) ε with hle | hgt
        · exact ⟨∅, empty_subset _, isCompact_empty, by simp; linarith⟩
        · have hlt_e : ENNReal.ofReal (volume.real Ω - ε) < volume Ω := by
            have hv : volume.real Ω = (volume Ω).toReal := rfl
            rw [← ENNReal.ofReal_toReal hfin, ← hv]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
          obtain ⟨K, hK_sub, hK_c, hK_lt⟩ := hΩ_open.exists_lt_isCompact hlt_e
          have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hK_sub)
          have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hKf).mpr hK_lt.le
          rw [ENNReal.toReal_ofReal (by linarith)] at this
          exact ⟨K, hK_sub, hK_c, this⟩
      obtain ⟨ζ, hζ_cd, hζ_cs, hζ_ts, hζ_b, hζ_one⟩ :=
        exists_cutoff hΩ_open hK_c hK_sub
      let φ : Eucl N → Eucl N := fun x => (-ζ x * ‖b‖⁻¹) • b
      have hφ_adm : IsAdmissibleTest N Ω φ :=
        ⟨((hζ_cd.neg.mul contDiff_const).smul contDiff_const).of_le le_top₁,
         (hζ_cs.neg.mul_right).smul_right,
         Subset.trans (closure_minimal (fun x hx => subset_tsupport ζ fun h0 =>
           hx (by simp [φ, h0])) (isClosed_tsupport ζ)) hζ_ts,
         fun x _ => by
           simp only [φ, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
             abs_of_nonneg (hζ_b x).1, abs_of_pos (inv_pos.mpr hb_pos)]
           rw [mul_assoc, inv_mul_cancel₀ hb_pos.ne', mul_one]; exact (hζ_b x).2⟩
      have hval : ∫ x in Ω, u x * divergence N φ x = ‖b‖ * ∫ x in Ω, ζ x := by
        rw [hpair φ hφ_adm.1 hφ_adm.2.1 hφ_adm.2.2.1, ← integral_neg, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [φ]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      have hK_le : volume.real K ≤ ∫ x in Ω, ζ x := by
        calc volume.real K = ∫ _ in K, (1 : ℝ) := by simp
          _ = ∫ x in K, ζ x := setIntegral_congr_fun hK_c.measurableSet fun x hx =>
              (hζ_one x hx).symm
          _ ≤ ∫ x in Ω, ζ x := setIntegral_mono_set
              (hζ_cd.continuous.integrable_of_hasCompactSupport hζ_cs).integrableOn
              (Eventually.of_forall fun x => (hζ_b x).1) hK_sub.eventuallyLE
      calc ‖b‖ * (volume.real Ω - ε) ≤ ‖b‖ * volume.real K :=
            mul_le_mul_of_nonneg_left hK_m hb_pos.le
        _ ≤ ‖b‖ * ∫ x in Ω, ζ x := mul_le_mul_of_nonneg_left hK_le hb_pos.le
        _ = ∫ x in Ω, u x * divergence N φ x := hval.symm
        _ ≤ tvGrad N Ω u := le_csSup hbdd ⟨φ, hφ_adm, rfl⟩
  exact ⟨⟨hu_int, hbdd⟩, hker,
    le_antisymm (csSup_le ⟨0, zero_tv N Ω u⟩ hub) htv_ge, hsub0⟩

/-- **Theorem 3 (Sharp Decoupled Inequality on the Unit Square `(0, 1)^2`)**:
For every `u ∈ BV((0, 1)^2)` and every `w ∈ ker ℰ((0, 1)^2)`,
`‖Du‖_{M((0, 1)^2)} ≤ (3 + √6 / 2) * ‖Du - w‖_{M((0, 1)^2)} + 3√2 * ‖u‖_{L^1((0, 1)^2)}`,
where `3 + √6 / 2 < 3√2`. -/
theorem unitSquare_decoupled_inequality {u : Eucl 2 → ℝ} {w : Eucl 2 → Eucl 2}
    (hu : IsBV 2 unitSquare u) (hw : IsInKerSymGrad 2 unitSquare w) :
    tvGrad 2 unitSquare u ≤
      (3 + Real.sqrt 6 / 2) * tvGradSub 2 unitSquare u w +
        3 * Real.sqrt 2 * l1Norm 2 unitSquare u := by
  have himg : (fun z => (LinearIsometryEquiv.refl ℝ (Eucl 2)) z + vec2 (1 / 2) (1 / 2)) ''
      centeredSquare = unitSquare := uSq_eq_tr.symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := isom_pb (LinearIsometryEquiv.refl ℝ (Eucl 2))
    (vec2 (1 / 2) (1 / 2)) centeredSquare u w
  rw [himg] at h1 h2 h3 h4 h5
  unfold tvGrad tvGradSub; rw [h1, h2, h3]
  exact cSq_dec (h4 hu) (h5 hw)

/-- **Theorem 4 (Exact Sharp Constant on the Unit Square `(0, 1)^2`)**:
`3 * √2` is the least element of `admissibleConstants 2 unitSquare`. -/
theorem isLeast_unitSquare :
    IsLeast (admissibleConstants 2 unitSquare) (3 * Real.sqrt 2) := by
  constructor
  · refine ⟨by positivity, fun u w hu hw => ?_⟩
    have hdec := unitSquare_decoupled_inequality hu hw
    have hlt := three_add_half_sqrt_six_lt
    have hconn : IsConnected unitSquare := by
      rw [uSq_eq_tr]
      exact isConn_cSq.image _ (continuous_id.add continuous_const).continuousOn
    obtain ⟨A, b, _, hae⟩ := (mem_kerSymGrad_iff isOpen_uSq hconn w).mp hw
    have hw_int : IntegrableOn w unitSquare volume := by
      have hkc : Continuous (killingField 2 A b) := ((cd_eucl (n := ∞)).mpr fun i => by
        change ContDiff ℝ ∞ (fun x : Eucl 2 => (∑ j : Fin 2, A i j * x j) + b i)
        exact (ContDiff.sum (s := Finset.univ) fun j _ =>
          contDiff_const.mul (eproj 2 j).contDiff).add
          contDiff_const).continuous
      have hsub : unitSquare ⊆ closedBall (0 : Eucl 2) 2 := fun x hx => by
        rw [mem_closedBall, dist_zero_right]
        have h0 := hx 0; have h1 := hx 1; rw [mem_Ioo] at h0 h1
        have : ‖x‖ ^ 2 ≤ 4 := by rw [nsq2]; nlinarith
        nlinarith [norm_nonneg x]
      exact ((hkc.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
        hsub).congr_fun_ae (EventuallyEq.symm hae)
    have hnn := tvSub_nn (bdd_tvSub isOpen_uSq.measurableSet hu hw_int)
    nlinarith
  · have heq : admissibleConstants 2 unitSquare = admissibleConstants 2 centeredSquare := by
      rw [uSq_eq_tr]
      exact admissibleConstants_isometry_eq (LinearIsometryEquiv.refl ℝ (Eucl 2))
        (vec2 (1 / 2) (1 / 2)) centeredSquare isOpen_cSq
    rw [heq]
    rintro C ⟨_, hC⟩
    let b : Eucl 2 := vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)
    have hb_norm : ‖b‖ = 1 := by
      have : ‖b‖ ^ 2 = 1 := by
        rw [nsq2]; dsimp [b]
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [norm_nonneg b]
    obtain ⟨hubv, hwker, htv, hsub⟩ :=
      affine_isBV_and_norms isOpen_cSq isBdd_cSq b 0
    have hineq := hC _ _ hubv hwker
    rw [htv, hb_norm, vol_cSq, mul_one, hsub, zero_add] at hineq
    have hl1 : l1Norm 2 centeredSquare (fun z => inner ℝ b z + 0) = 1 / (3 * Real.sqrt 2) := by
      have hrew : l1Norm 2 centeredSquare (fun z => inner ℝ b z + 0) =
          (1 / Real.sqrt 2) * ∫ z in centeredSquare, |z 0 + 1 * z 1| := by
        unfold l1Norm; rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [b]; rw [inn2, add_zero]; dsimp
        rw [show (1 / Real.sqrt 2) * z 0 + (1 / Real.sqrt 2) * z 1 =
            (1 / Real.sqrt 2) * (z 0 + 1 * z 1) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2)]
      rw [hrew, integral_abs_linear_centeredSquare zero_le_one le_rfl]; field_simp; ring
    rw [hl1, mul_one_div, one_le_div (by positivity : 0 < 3 * Real.sqrt 2)] at hineq
    exact hineq

/-- Exact value of `bestConstant` on the unit square `(0, 1)^2`: `C*((0, 1)^2) = 3√2`. -/
theorem bestConstant_unitSquare : bestConstant 2 unitSquare = 3 * Real.sqrt 2 :=
  isLeast_unitSquare.csInf_eq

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
  have hconn : IsConnected unitSquare := by
    rw [uSq_eq_tr]
    exact isConn_cSq.image _ (continuous_id.add continuous_const).continuousOn
  have hsub_U : unitSquare ⊆ closedBall (0 : Eucl 2) 2 := fun x hx => by
    rw [mem_closedBall, dist_zero_right]
    have h0 := hx 0; have h1 := hx 1; rw [mem_Ioo] at h0 h1
    have : ‖x‖ ^ 2 ≤ 4 := by rw [nsq2]; nlinarith
    nlinarith [norm_nonneg x]
  have hbdd_U : Bornology.IsBounded unitSquare :=
    (Metric.isBounded_iff_subset_closedBall (0 : Eucl 2)).mpr ⟨2, hsub_U⟩
  let c₀ : Eucl 2 := vec2 (1 / 2) (1 / 2)
  have hvol_U : volume.real unitSquare = 1 := by
    rw [uSq_eq_tr, Measure.real, image_add_right, measure_preimage_add_right]
    exact vol_cSq
  have hint_shift : ∀ F : Eucl 2 → ℝ,
      ∫ x in unitSquare, F x = ∫ z in centeredSquare, F (z + c₀) := fun F => by
    rw [uSq_eq_tr]
    exact (measurePreserving_add_right volume c₀).setIntegral_image_emb
      (IsometryEquiv.addRight c₀).toHomeomorph.measurableEmbedding F centeredSquare
  constructor
  · intro heq
    have hdec := unitSquare_decoupled_inequality hu hw
    have hlt := three_add_half_sqrt_six_lt
    obtain ⟨A, b_raw, hA, hw_ae⟩ := (mem_kerSymGrad_iff isOpen_uSq hconn w).mp hw
    have hw_int : IntegrableOn w unitSquare volume :=
      ((((cd_eucl (n := ∞)).mpr fun i => by
        change ContDiff ℝ ∞ (fun x : Eucl 2 => (∑ j : Fin 2, A i j * x j) + b_raw i)
        exact (ContDiff.sum (s := Finset.univ) fun j _ =>
          contDiff_const.mul (eproj 2 j).contDiff).add
          contDiff_const).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 2)).mono_set hsub_U).congr_fun_ae (EventuallyEq.symm hw_ae)
    have hsub_bdd := bdd_tvSub isOpen_uSq.measurableSet hu hw_int
    have hsub_zero : tvGradSub 2 unitSquare u w = 0 := by
      nlinarith [tvSub_nn hsub_bdd]
    have h00 : A 0 0 = 0 := by
      have := congr_fun (congr_fun hA 0) 0; simp [Matrix.transpose_apply] at this; linarith
    have h11 : A 1 1 = 0 := by
      have := congr_fun (congr_fun hA 1) 1; simp [Matrix.transpose_apply] at this; linarith
    have h01 : A 0 1 = -A 1 0 := by
      have := congr_fun (congr_fun hA 1) 0; simp [Matrix.transpose_apply] at this; linarith
    let a : ℝ := A 1 0
    let b : Eucl 2 := killingField 2 A b_raw c₀
    have hw_pk : ∀ᵐ x ∂(volume.restrict unitSquare),
        w x = vec2 (b 0 - a * (x 1 - 1 / 2)) (b 1 + a * (x 0 - 1 / 2)) :=
      hw_ae.mono fun x hx => by
        rw [hx]; ext i; fin_cases i
        · have hkf : killingField 2 A b_raw x 0 = A 0 0 * x 0 + A 0 1 * x 1 + b_raw 0 := by
            simp [killingField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have hpk : pKill b a (x - c₀) 0 = b 0 - a * (x 1 - 1 / 2) := rfl
          have hb0_e : b 0 = A 0 0 * (1 / 2) + A 0 1 * (1 / 2) + b_raw 0 := by
            simp [b, c₀, killingField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change killingField 2 A b_raw x 0 = pKill b a (x - c₀) 0
          rw [hkf, hpk, hb0_e, h00, h01]; dsimp [a]; ring
        · have hkf : killingField 2 A b_raw x 1 = A 1 0 * x 0 + A 1 1 * x 1 + b_raw 1 := by
            simp [killingField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have hpk : pKill b a (x - c₀) 1 = b 1 + a * (x 0 - 1 / 2) := rfl
          have hb1_e : b 1 = A 1 0 * (1 / 2) + A 1 1 * (1 / 2) + b_raw 1 := by
            simp [b, c₀, killingField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change killingField 2 A b_raw x 1 = pKill b a (x - c₀) 1
          rw [hkf, hpk, hb1_e, h11]; dsimp [a]; ring
    have ha_zero : a = 0 := by
      obtain ⟨_, h2, _, h4, _⟩ := isom_pb (LinearIsometryEquiv.refl ℝ (Eucl 2))
        c₀ centeredSquare u (fun x => pKill b a (x - c₀))
      have himg : (fun z => (LinearIsometryEquiv.refl ℝ (Eucl 2)) z + c₀) ''
        centeredSquare = unitSquare := uSq_eq_tr.symm
      rw [himg] at h2 h4
      have hpk : (fun z : Eucl 2 => pKill b a (z + c₀ - c₀)) = pKill b a :=
        funext fun z => by rw [add_sub_cancel_right]
      have hs0 : tvGradSub 2 centeredSquare (fun z => u (z + c₀)) (pKill b a) = 0 := by
        rw [← hpk]; exact (congrArg sSup h2).symm.trans
          ((tvSub_congr EventuallyEq.rfl hw_pk).symm.trans hsub_zero)
      have hrb : |a| ≤ 3 * tvGradSub 2 centeredSquare (fun z => u (z + c₀)) (pKill b a) :=
        centeredSquare_rotation_bound (h4 hu) b a
      rw [hs0, mul_zero] at hrb; exact abs_eq_zero.mp (le_antisymm hrb (abs_nonneg a))
    have hw_const : ∀ᵐ x ∂(volume.restrict unitSquare), w x = b :=
      hw_pk.mono fun x hx => by rw [hx, ha_zero]; ext i; fin_cases i <;> (dsimp; ring)
    have haff_cd : ContDiff ℝ 1 (fun x : Eucl 2 => inner ℝ b (x - c₀)) :=
      contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
    have haff_int : IntegrableOn (fun x : Eucl 2 => inner ℝ b (x - c₀)) unitSquare volume :=
      (haff_cd.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 2)).mono_set hsub_U
    have hdiv0 : ∀ φ, IsAdmissibleTest 2 unitSquare φ →
        ∫ x in unitSquare, (u x - inner ℝ b (x - c₀)) * divergence 2 φ x = 0 := by
      intro φ hφ
      have hi1 := intOn_mul_div hu.1 hφ.1 hφ.2.1
      have hi2 := intOn_mul_div haff_int hφ.1 hφ.2.1
      rw [show (fun x => (u x - inner ℝ b (x - c₀)) * divergence 2 φ x) =
          fun x => u x * divergence 2 φ x - inner ℝ b (x - c₀) * divergence 2 φ x by ext x; ring,
        integral_sub hi1 hi2,
        integral_mul_divergence_c1 isOpen_uSq.measurableSet haff_cd hφ.1 hφ.2.1 hφ.2.2.1]
      have hibp : -∫ x in unitSquare, ∑ i : Fin 2,
          fderiv ℝ (fun y : Eucl 2 => inner ℝ b (y - c₀)) x (stdBasis 2 i) * φ x i =
          -∫ x in unitSquare, inner ℝ b (φ x) := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hfd : HasFDerivAt (fun y : Eucl 2 => inner ℝ b (y - c₀)) (innerSL ℝ b) x := by
          have h1 : HasFDerivAt (fun y : Eucl 2 => y - c₀)
              (ContinuousLinearMap.id ℝ (Eucl 2)) x := (hasFDerivAt_id x).sub_const c₀
          exact ((innerSL ℝ b : Eucl 2 →L[ℝ] ℝ).hasFDerivAt.comp x h1).congr_fderiv
            (by ext v; simp)
        dsimp only; rw [hfd.fderiv, inn2, Fin.sum_univ_two]
        change inner ℝ b (stdBasis 2 0) * φ x 0 + inner ℝ b (stdBasis 2 1) * φ x 1 = _
        simp [inn2, stdBasis]
      rw [hibp, sub_neg_eq_add, ← integral_add hi1 (intOn_inner
        ((continuous_const (y := b)).locallyIntegrable.locallyIntegrableOn _) hφ.1 hφ.2.1 hφ.2.2.1),
        integral_congr_ae (hw_const.mono fun x hx => by
          change u x * divergence 2 φ x + inner ℝ b (φ x) =
            u x * divergence 2 φ x + inner ℝ (w x) (φ x); rw [hx])]
      have := pairing_le_tvGradSub hsub_bdd hφ
      rw [hsub_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have hdiff_loc : LocallyIntegrableOn (fun x => u x - inner ℝ b (x - c₀)) unitSquare volume :=
      (hu.1.sub haff_int).locallyIntegrableOn
    obtain ⟨m, hm_ae⟩ := ae_eq_const_of_div_zero isOpen_uSq hconn hdiff_loc hdiv0
    have hu_ae : ∀ᵐ x ∂(volume.restrict unitSquare), u x = inner ℝ b (x - c₀) + m :=
      hm_ae.mono fun x hx => by linarith
    have htv_val : tvGrad 2 unitSquare u = ‖b‖ := by
      have heq_f : u =ᵐ[volume.restrict unitSquare] fun x => inner ℝ b x + (m - inner ℝ b c₀) :=
        hu_ae.mono fun x hx => by rw [hx, inner_sub_right]; ring
      rw [tv_congr heq_f,
        (affine_isBV_and_norms isOpen_uSq hbdd_U b (m - inner ℝ b c₀)).2.2.1,
        hvol_U, mul_one]
    have hl1_val : l1Norm 2 unitSquare u = ∫ z in centeredSquare, |inner ℝ b z + m| := by
      rw [l1_congr hu_ae]; unfold l1Norm; rw [hint_shift]; simp [add_sub_cancel_right]
    rw [htv_val, hsub_zero, zero_add, hl1_val] at heq
    by_cases hb0 : b = 0
    · left; simp only [hb0] at *
      simp only [norm_zero, inner_zero_left, zero_add] at heq
      have : ∫ _ in centeredSquare, |m| = |m| := by simp [vol_cSq]
      rw [this] at heq
      have hm0 : m = 0 := abs_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left (by positivity))
      exact ⟨hu_ae.mono fun x hx => by simp [hx, hm0], hw_const⟩
    · right
      have hsub_K : centeredSquare ⊆ closedBall (0 : Eucl 2) 1 := fun z hz => by
        rw [mem_closedBall, dist_zero_right]
        have h0 := hz 0; have h1 := hz 1; rw [mem_Ioo] at h0 h1
        have : ‖z‖ ^ 2 ≤ 1 := by rw [nsq2]; nlinarith
        nlinarith [norm_nonneg z]
      have hneg_eq : ∫ z in centeredSquare, |inner ℝ b z - m| =
          ∫ z in centeredSquare, |inner ℝ b z + m| := by
        let F : Eucl 2 → ℝ := indicator centeredSquare (fun z => |inner ℝ b z + m|)
        have hneg_mem : ∀ z : Eucl 2, -z ∈ centeredSquare ↔ z ∈ centeredSquare := fun z =>
          forall_congr' fun i => by
            simp only [mem_Ioo]; change (-(1 / 2 : ℝ) < -z i ∧ -z i < 1 / 2) ↔ _
            constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [← integral_indicator isOpen_cSq.measurableSet,
          ← integral_indicator isOpen_cSq.measurableSet,
          ← integral_neg_eq_self F volume]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ centeredSquare
        · simp only [F, indicator_of_mem hz, indicator_of_mem ((hneg_mem z).mpr hz),
            inner_neg_right]
          rw [← abs_neg]; congr 1; ring
        · simp [F, indicator_of_notMem hz, indicator_of_notMem fun h => hz ((hneg_mem z).mp h)]
      have hi_p : IntegrableOn (fun z => |inner ℝ b z + m|) centeredSquare volume :=
        ((continuous_abs.comp ((continuous_const.inner continuous_id).add
          continuous_const)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set hsub_K
      have hi_m : IntegrableOn (fun z => |inner ℝ b z - m|) centeredSquare volume :=
        ((continuous_abs.comp ((continuous_const.inner continuous_id).sub
          continuous_const)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set hsub_K
      have hi_0 : IntegrableOn (fun z => |inner ℝ b z|) centeredSquare volume :=
        ((continuous_abs.comp
          (continuous_const.inner continuous_id)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set hsub_K
      have hcenter_le : ∫ z in centeredSquare, |inner ℝ b z| ≤
          ∫ z in centeredSquare, |inner ℝ b z + m| := by
        have h2 : 2 * ∫ z in centeredSquare, |inner ℝ b z| ≤
            (∫ z in centeredSquare, |inner ℝ b z + m|) +
              ∫ z in centeredSquare, |inner ℝ b z - m| := by
          rw [← integral_const_mul, ← integral_add hi_p hi_m]
          refine integral_mono (hi_0.const_mul 2) (hi_p.add hi_m) fun z => ?_
          dsimp only
          calc 2 * |inner ℝ b z| = |(inner ℝ b z + m) + (inner ℝ b z - m)| := by
                rw [show (inner ℝ b z + m) + (inner ℝ b z - m) = 2 * inner ℝ b z by ring,
                  abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ |inner ℝ b z + m| + |inner ℝ b z - m| := abs_add_le _ _
        linarith
      let M : ℝ := max |b 0| |b 1|
      let μ : ℝ := min |b 0| |b 1|
      have hM_pos : 0 < M := by
        by_contra hle; apply hb0; ext i; fin_cases i
        · exact abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (not_lt.mp hle))
            (abs_nonneg _))
        · exact abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (not_lt.mp hle))
            (abs_nonneg _))
      let s : ℝ := μ / M
      have hs0 : 0 ≤ s := div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hM_pos.le
      have hs1 : s ≤ 1 := (div_le_one hM_pos).mpr min_le_max
      have hint_0_val : ∫ z in centeredSquare, |inner ℝ b z| = M * ((3 + s ^ 2) / 12) := by
        let σ₀ : ℝ := if 0 ≤ b 0 then 1 else -1
        let σ₁ : ℝ := if 0 ≤ b 1 then 1 else -1
        have hσ₀ : σ₀ ^ 2 = 1 := by dsimp [σ₀]; split_ifs <;> norm_num
        have hσ₁ : σ₁ ^ 2 = 1 := by dsimp [σ₁]; split_ifs <;> norm_num
        have hσ₀b : σ₀ * b 0 = |b 0| := by
          dsimp [σ₀]; split_ifs with h
          · rw [abs_of_nonneg h, one_mul]
          · rw [abs_of_neg (not_le.mp h)]; ring
        have hσ₁b : σ₁ * b 1 = |b 1| := by
          dsimp [σ₁]; split_ifs with h
          · rw [abs_of_nonneg h, one_mul]
          · rw [abs_of_neg (not_le.mp h)]; ring
        let T : Eucl 2 ≃ₗᵢ[ℝ] Eucl 2 :=
          if |b 0| < |b 1| then orth2 σ₁ σ₀ hσ₁ hσ₀ true else orth2 σ₀ σ₁ hσ₀ hσ₁ false
        have hTb : T b = vec2 M μ := by
          by_cases hlt : |b 0| < |b 1|
          · ext i; fin_cases i <;>
              simp [T, hlt, orth2, hσ₀b, hσ₁b, M, μ, max_eq_right hlt.le, min_eq_left hlt.le]
          · have hge : |b 1| ≤ |b 0| := not_lt.mp hlt
            ext i; fin_cases i <;>
              simp [T, hlt, orth2, hσ₀b, hσ₁b, M, μ, max_eq_left hge, min_eq_right hge]
        have hpreT : T ⁻¹' centeredSquare = centeredSquare := by
          ext z
          have hfl : ∀ (σ t : ℝ), σ ^ 2 = 1 →
              (σ * t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ↔ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
            intro σ t hσ; rcases sq_eq_one_iff.mp hσ with rfl | rfl
            · simp
            · simp only [mem_Ioo, neg_one_mul]
              constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          by_cases hlt : |b 0| < |b 1|
          · dsimp only [T]; rw [if_pos hlt]
            change (∀ i : Fin 2, orth2 σ₁ σ₀ hσ₁ hσ₀ true z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ↔
              ∀ i : Fin 2, z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
            rw [Fin.forall_fin_two, Fin.forall_fin_two]
            change (σ₁ * z 1 ∈ _ ∧ σ₀ * z 0 ∈ _) ↔ _
            rw [hfl _ _ hσ₁, hfl _ _ hσ₀, and_comm]
          · dsimp only [T]; rw [if_neg hlt]
            change (∀ i : Fin 2, orth2 σ₀ σ₁ hσ₀ hσ₁ false z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ↔
              ∀ i : Fin 2, z i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
            rw [Fin.forall_fin_two, Fin.forall_fin_two]
            change (σ₀ * z 0 ∈ _ ∧ σ₁ * z 1 ∈ _) ↔ _
            rw [hfl _ _ hσ₀, hfl _ _ hσ₁]
        have hch := T.measurePreserving.setIntegral_preimage_emb
          T.toIsometryEquiv.toHomeomorph.measurableEmbedding (fun z =>
            |inner ℝ (vec2 M μ) z|) centeredSquare
        rw [hpreT] at hch
        have heq_i : ∫ z in centeredSquare, |inner ℝ b z| =
            ∫ z in centeredSquare, |inner ℝ (vec2 M μ) z| := by
          rw [← hch]; exact integral_congr_ae (Eventually.of_forall fun z => by
            dsimp only; rw [← hTb, T.inner_map_map])
        rw [heq_i, ← integral_abs_linear_centeredSquare hs0 hs1, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [s]; rw [inn2]; dsimp
        have hμ : μ = M * (μ / M) := by field_simp
        conv_lhs => rw [hμ]
        rw [show M * z 0 + M * (μ / M) * z 1 = M * (z 0 + (μ / M) * z 1) by ring,
          abs_mul, abs_of_pos hM_pos]
      have hb_M : ‖b‖ = M * Real.sqrt (1 + s ^ 2) := by
        have hsq : ‖b‖ ^ 2 = M ^ 2 + μ ^ 2 := by
          rw [nsq2]
          rcases le_total |b 0| |b 1| with h | h
          · simp only [M, μ, max_eq_right h, min_eq_left h, sq_abs]; ring
          · simp only [M, μ, max_eq_left h, min_eq_right h, sq_abs]
        have hsq2 : ‖b‖ ^ 2 = (M * Real.sqrt (1 + s ^ 2)) ^ 2 := by
          rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]; dsimp only [s]; field_simp
        nlinarith [norm_nonneg b, mul_nonneg hM_pos.le (Real.sqrt_nonneg (1 + s ^ 2))]
      have hineq_s : 3 * Real.sqrt 2 * ((3 + s ^ 2) / 12) ≤ Real.sqrt (1 + s ^ 2) := by
        refine le_of_mul_le_mul_left (a := M) ?_ hM_pos
        calc M * (3 * Real.sqrt 2 * ((3 + s ^ 2) / 12))
            = 3 * Real.sqrt 2 * ∫ z in centeredSquare, |inner ℝ b z| := by rw [hint_0_val]; ring
          _ ≤ 3 * Real.sqrt 2 * ∫ z in centeredSquare, |inner ℝ b z + m| :=
              mul_le_mul_of_nonneg_left hcenter_le (by positivity)
          _ = M * Real.sqrt (1 + s ^ 2) := by rw [← heq, hb_M]
      have hs_eq1 : s = 1 := by
        have hsq : (3 * Real.sqrt 2 * ((3 + s ^ 2) / 12)) ^ 2 ≤ Real.sqrt (1 + s ^ 2) ^ 2 :=
          by simpa only [sq] using mul_self_le_mul_self (by positivity) hineq_s
        rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at hsq
        have hfac : (s ^ 2 - 1) ^ 2 ≤ 0 := by linarith
        have hs2 : s ^ 2 = 1 := by
          have : s ^ 2 - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hfac (sq_nonneg _))
          linarith
        have h1 : (s - 1) * (s + 1) = 0 := by linear_combination hs2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (by linarith))
      have habs_eq : |b 0| = |b 1| := by
        have hμM : μ = M := (div_eq_one_iff_eq hM_pos.ne').mp hs_eq1
        rcases le_total |b 0| |b 1| with h | h
        · simpa [M, μ, max_eq_right h, min_eq_left h] using hμM
        · simpa [M, μ, max_eq_left h, min_eq_right h] using hμM.symm
      have hm_zero : m = 0 := by
        have heq_int : ∫ z in centeredSquare, |inner ℝ b z + m| =
            ∫ z in centeredSquare, |inner ℝ b z| := by
          have : 3 * Real.sqrt 2 * ∫ z in centeredSquare, |inner ℝ b z| = ‖b‖ := by
            rw [hint_0_val, hb_M, hs_eq1]
            have : Real.sqrt (1 + 1 ^ 2) = Real.sqrt 2 := by norm_num
            rw [this]; ring
          exact mul_left_cancel₀ (by positivity : (3 * Real.sqrt 2) ≠ 0) (by linarith)
        let G : Eucl 2 → ℝ := fun z =>
          |inner ℝ b z + m| + |inner ℝ b z - m| - 2 * |inner ℝ b z|
        have hG_cont : Continuous G :=
          ((continuous_abs.comp ((continuous_const.inner continuous_id).add continuous_const)).add
            (continuous_abs.comp ((continuous_const.inner continuous_id).sub
              continuous_const))).sub
            (continuous_const.mul (continuous_abs.comp (continuous_const.inner continuous_id)))
        have hG_nn : ∀ z : Eucl 2, 0 ≤ G z := fun z => by
          dsimp only [G]
          have htr : |2 * inner ℝ b z| ≤ |inner ℝ b z + m| + |inner ℝ b z - m| := by
            rw [show 2 * inner ℝ b z = (inner ℝ b z + m) + (inner ℝ b z - m) by ring]
            exact abs_add_le _ _
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr; linarith
        have hG_int0 : ∫ z in centeredSquare, G z = 0 := by
          have hsub1 := integral_sub (hi_p.add hi_m) (hi_0.const_mul 2)
          have hadd1 := integral_add hi_p hi_m
          have hmul1 : ∫ z in centeredSquare, 2 * |inner ℝ b z| =
              2 * ∫ z in centeredSquare, |inner ℝ b z| := integral_const_mul 2 _
          simp only [Pi.add_apply] at hsub1
          dsimp only [G]; linarith
        have hG_ae : G =ᵐ[volume.restrict centeredSquare] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hG_nn)
            ((hi_p.add hi_m).sub (hi_0.const_mul 2))).mp hG_int0
        have hG0 : G 0 = 0 := Measure.eqOn_open_of_ae_eq hG_ae isOpen_cSq
          hG_cont.continuousOn continuous_const.continuousOn
          (fun _ => by change (0 : ℝ) ∈ Ioo _ _; norm_num)
        simp only [G, inner_zero_right, zero_add, zero_sub, abs_neg, abs_zero, mul_zero,
          sub_zero] at hG0
        have h0m : |m| = 0 := by linarith
        exact abs_eq_zero.mp h0m
      have hb0_ne : b 0 ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at habs_eq
        exact hb0 (by ext i; fin_cases i <;> [exact h0; exact abs_eq_zero.mp habs_eq.symm])
      refine ⟨b 0, hb0_ne, ?_⟩
      rcases abs_eq_abs.mp habs_eq.symm with hb1 | hb1
      · left; refine ⟨hu_ae.mono fun x hx => ?_, hw_const.mono fun x hx => ?_⟩
        · rw [hx, hm_zero, add_zero, inn2, hb1]
          have h0c : (x - c₀) 0 = x 0 - 1 / 2 := rfl
          have h1c : (x - c₀) 1 = x 1 - 1 / 2 := rfl
          rw [h0c, h1c]; ring
        · rw [hx]; ext i; fin_cases i <;> [exact rfl; exact hb1]
      · right; refine ⟨hu_ae.mono fun x hx => ?_, hw_const.mono fun x hx => ?_⟩
        · rw [hx, hm_zero, add_zero, inn2, hb1]
          have h0c : (x - c₀) 0 = x 0 - 1 / 2 := rfl
          have h1c : (x - c₀) 1 = x 1 - 1 / 2 := rfl
          rw [h0c, h1c]; ring
        · rw [hx]; ext i; fin_cases i <;> [exact rfl; exact hb1]
  · rintro (⟨hu0, hw0⟩ | ⟨α, _, (⟨hu1, hw1⟩ | ⟨hu2, hw2⟩)⟩)
    · rw [tv_congr hu0, tvSub_congr hu0 hw0, l1_congr hu0]
      have htv0 : tvGrad 2 unitSquare 0 = 0 := by
        unfold tvGrad tvGradSet
        have : {r : ℝ | ∃ φ, IsAdmissibleTest 2 unitSquare φ ∧
            r = ∫ x in unitSquare, (0 : ℝ) * divergence 2 φ x} = {0} := by
          ext r; simp only [zero_mul, integral_zero, mem_singleton_iff]
          exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => ⟨0, adm_zero 2 _, hr⟩⟩
        simpa only [Pi.zero_apply] using this ▸ csSup_singleton (0 : ℝ)
      have hsub0 : tvGradSub 2 unitSquare 0 0 = 0 := by
        unfold tvGradSub tvGradSubSet
        have : {r : ℝ | ∃ φ, IsAdmissibleTest 2 unitSquare φ ∧
            r = ∫ x in unitSquare, ((0 : ℝ) * divergence 2 φ x + inner ℝ (0 : Eucl 2) (φ x))} =
            {0} := by
          ext r; simp only [zero_mul, inner_zero_left, add_zero, integral_zero,
            mem_singleton_iff]
          exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => ⟨0, adm_zero 2 _, hr⟩⟩
        simpa only [Pi.zero_apply] using this ▸ csSup_singleton (0 : ℝ)
      have hl10 : l1Norm 2 unitSquare 0 = 0 := by simp [l1Norm]
      have hz_tv : tvGrad 2 unitSquare (fun _ => (0 : ℝ)) = 0 := htv0
      have hz_sb : tvGradSub 2 unitSquare (fun _ => (0 : ℝ)) (fun _ => (0 : Eucl 2)) = 0 := hsub0
      have hz_l1 : l1Norm 2 unitSquare (fun _ => (0 : ℝ)) = 0 := hl10
      rw [hz_tv, hz_sb, hz_l1]; ring
    · let b : Eucl 2 := vec2 α α
      have huf : u =ᵐ[volume.restrict unitSquare] fun x => inner ℝ b x + (-α) :=
        hu1.mono fun x hx => by dsimp only; rw [hx, inn2]; dsimp [b]; ring
      obtain ⟨_, _, htv, hsub⟩ := affine_isBV_and_norms isOpen_uSq hbdd_U b (-α)
      rw [tv_congr huf, tvSub_congr huf hw1, l1_congr hu1, htv, hvol_U,
        mul_one, hsub, zero_add]
      have hbn : ‖b‖ = |α| * Real.sqrt 2 := by
        have : ‖b‖ ^ 2 = (|α| * Real.sqrt 2) ^ 2 := by
          rw [nsq2, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; dsimp [b]; ring
        nlinarith [norm_nonneg b, mul_nonneg (abs_nonneg α) (Real.sqrt_nonneg 2)]
      have hl1 : l1Norm 2 unitSquare (fun x => α * (x 0 + x 1 - 1)) = |α| / 3 := by
        unfold l1Norm; rw [hint_shift]
        have : (∫ z in centeredSquare, |α * ((z + c₀) 0 + (z + c₀) 1 - 1)|) =
            |α| * ∫ z in centeredSquare, |z 0 + 1 * z 1| := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          change |α * ((z 0 + 1 / 2) + (z 1 + 1 / 2) - 1)| = |α| * |z 0 + 1 * z 1|
          rw [← abs_mul]; congr 1; ring
        rw [this, integral_abs_linear_centeredSquare zero_le_one le_rfl]; ring
      rw [hbn, hl1]; ring
    · let b : Eucl 2 := vec2 α (-α)
      have huf : u =ᵐ[volume.restrict unitSquare] fun x => inner ℝ b x + 0 :=
        hu2.mono fun x hx => by dsimp only; rw [hx, inn2]; dsimp [b]; ring
      obtain ⟨_, _, htv, hsub⟩ := affine_isBV_and_norms isOpen_uSq hbdd_U b 0
      rw [tv_congr huf, tvSub_congr huf hw2, l1_congr hu2, htv, hvol_U, mul_one, hsub, zero_add]
      have hbn : ‖b‖ = |α| * Real.sqrt 2 := by
        have : ‖b‖ ^ 2 = (|α| * Real.sqrt 2) ^ 2 := by
          rw [nsq2, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; dsimp [b]; ring
        nlinarith [norm_nonneg b, mul_nonneg (abs_nonneg α) (Real.sqrt_nonneg 2)]
      let S : Eucl 2 ≃ₗᵢ[ℝ] Eucl 2 := orth2 1 (-1) (by norm_num) (by norm_num) false
      have hpre : S ⁻¹' centeredSquare = centeredSquare := by
        ext z; simp only [S, mem_preimage, orth2, centeredSquare, Fin.forall_fin_two, mem_Ioo]
        exact ⟨fun ⟨h0, h1, h2⟩ => ⟨by simpa using h0, ⟨by change -1 * z 1 < _ at h2; linarith,
          by change _ < -1 * z 1 at h1; linarith⟩⟩, fun ⟨h0, h1, h2⟩ => ⟨by simpa using h0,
          ⟨by change -(1/2:ℝ) < -1 * z 1; linarith, by change -1 * z 1 < 1/2; linarith⟩⟩⟩
      have hch := hpre ▸ S.measurePreserving.setIntegral_preimage_emb
        S.toIsometryEquiv.toHomeomorph.measurableEmbedding (fun z => |z 0 + 1 * z 1|) centeredSquare
      have hl1 : l1Norm 2 unitSquare (fun x => α * (x 0 - x 1)) = |α| / 3 := by
        unfold l1Norm; rw [hint_shift, show (∫ z in centeredSquare, |α * ((z + c₀) 0 - (z + c₀) 1)|)
          = |α| * ∫ z in centeredSquare, |z 0 + 1 * z 1| by
          rw [← hch, ← integral_const_mul]; refine integral_congr_ae
            (Eventually.of_forall fun z => ?_)
          change |α * ((z 0 + 1/2) - (z 1 + 1/2))| = |α| * |1 * z 0 + 1 * (-1 * z 1)|
          rw [← abs_mul]; congr 1; ring,
          integral_abs_linear_centeredSquare zero_le_one le_rfl]; ring
      rw [hbn, hl1]; ring

/-- Smooth-function (`C^∞((0, 1)^2)`) coincidence of the best constant on `(0, 1)^2`:
restricting `u` to smooth functions `C^∞(ℝ^2) ∩ BV((0, 1)^2)` yields the identical optimal
constant `3√2`. -/
theorem isLeast_unitSquare_smooth :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ (u : Eucl 2 → ℝ) (w : Eucl 2 → Eucl 2),
      ContDiff ℝ ∞ u → IsBV 2 unitSquare u → IsInKerSymGrad 2 unitSquare w →
        tvGrad 2 unitSquare u ≤ C * (tvGradSub 2 unitSquare u w + l1Norm 2 unitSquare u)}
      (3 * Real.sqrt 2) := by
  refine ⟨⟨isLeast_unitSquare.1.1, fun u w _ hu hw => isLeast_unitSquare.1.2 u w hu hw⟩, ?_⟩
  rintro C ⟨_, hC⟩
  let b : Eucl 2 := vec2 1 1
  let u : Eucl 2 → ℝ := fun x => inner ℝ b x + (-1 : ℝ)
  have hu_cd : ContDiff ℝ ∞ u :=
    (ContDiff.inner ℝ contDiff_const contDiff_id).add contDiff_const
  have hbdd : Bornology.IsBounded unitSquare :=
    (Metric.isBounded_iff_subset_closedBall (0 : Eucl 2)).mpr ⟨2, fun x hx => by
      rw [mem_closedBall, dist_zero_right]
      have h0 := hx 0; have h1 := hx 1; rw [mem_Ioo] at h0 h1
      exact le_of_sq_le_sq (by rw [nsq2]; nlinarith) (by norm_num)⟩
  obtain ⟨hu_bv, hw_ker, htv, hsub⟩ := affine_isBV_and_norms isOpen_uSq hbdd b (-1)
  have hineq := hC u (fun _ => b) hu_cd hu_bv hw_ker
  rw [htv, hsub, zero_add] at hineq
  have hvol : volume.real unitSquare = 1 := by
    rw [uSq_eq_tr, image_add_right, Measure.real, measure_preimage_add_right]
    exact vol_cSq
  have hbn : ‖b‖ = Real.sqrt 2 :=
    by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        nsq2, Real.sq_sqrt (by norm_num), vec2_zero, vec2_one]; norm_num
  have hl1 : l1Norm 2 unitSquare u = 1 / 3 := by
    unfold l1Norm; rw [uSq_eq_tr,
      (measurePreserving_add_right volume (vec2 (1 / 2) (1 / 2))).setIntegral_image_emb
        (IsometryEquiv.addRight (vec2 (1 / 2) (1 / 2))).toHomeomorph.measurableEmbedding]
    have heq : (∫ z in centeredSquare, |u (z + vec2 (1 / 2) (1 / 2))|) =
        ∫ z in centeredSquare, |z 0 + 1 * z 1| :=
      setIntegral_congr_fun isOpen_cSq.measurableSet fun z _ => by
        dsimp only [u, b]; rw [inn2]; congr 1
        change 1 * (z 0 + 1 / 2) + 1 * (z 1 + 1 / 2) + -1 = z 0 + 1 * z 1; ring
    rw [heq, integral_abs_linear_centeredSquare zero_le_one le_rfl]; norm_num
  rw [hbn, hvol, hl1] at hineq; linarith

/-! ### Section 6: General-`N` Scaling, Existence, Quantitative Bounds, and Exact Range -/

/-! ### Section 6: General-`N` Scaling, Existence, Bounds, Asymptotics, and Exact Range `(2, ∞)` -/

/-- Exact dilation scaling of `admissibleConstants N (r • Ω)` for `r > 0`:
`C ∈ admissibleConstants N (r • Ω)` iff `0 ≤ C` and
`‖Du‖_{M(Ω)} ≤ C * (‖Du - w‖_{M(Ω)} + r * ‖u‖_{L^1(Ω)})` for all `(u, w) ∈ BV(Ω) × ker ℰ(Ω)`. -/
theorem mem_admissibleConstants_smul_iff {N : ℕ} {Ω : Set (Eucl N)} (hΩ : IsOpen Ω)
    {r : ℝ} (hr : 0 < r) (C : ℝ) :
    C ∈ admissibleConstants N (r • Ω) ↔
      0 ≤ C ∧ ∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N),
        IsBV N Ω u → IsInKerSymGrad N Ω w →
          tvGrad N Ω u ≤ C * (tvGradSub N Ω u w + r * l1Norm N Ω u) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hfin : Module.finrank ℝ (Eucl N) = N := finrank_euclideanSpace_fin
  have hscale_int : ∀ (a : ℝ), 0 < a → ∀ (s : Set (Eucl N)), MeasurableSet s →
      ∀ (F : Eucl N → ℝ), ∫ y in a • s, F y = a ^ N * ∫ x in s, F (a • x) :=
    fun a ha s ms F => by
      have haN : 0 < a ^ N := pow_pos ha N
      have hcomp := (volume : Measure (Eucl N)).integral_comp_smul ((a • s).indicator F) a
      rw [smul_eq_mul, hfin, abs_of_pos (inv_pos.mpr haN)] at hcomp
      have hind : (fun x : Eucl N => (a • s).indicator F (a • x)) =
          s.indicator (fun x => F (a • x)) := by
        ext x; by_cases hx : x ∈ s
        · have hm : a • x ∈ a • s := ⟨x, hx, rfl⟩
          rw [indicator_of_mem hm, indicator_of_mem hx]
        · have hnm : a • x ∉ a • s := fun ⟨z, hz, he⟩ => hx (by
            have : z = x := by simpa [inv_smul_smul₀ ha.ne'] using congrArg (a⁻¹ • ·) he
            exact this ▸ hz)
          rw [indicator_of_notMem hnm, indicator_of_notMem hx]
      have hms_a : MeasurableSet (a • s) :=
        (Homeomorph.smulOfNeZero a ha.ne').toMeasurableEquiv.measurableSet_image.mpr ms
      rw [hind, integral_indicator ms, integral_indicator hms_a] at hcomp
      simpa [← mul_assoc, mul_inv_cancel₀ haN.ne'] using congrArg (a ^ N * ·) hcomp.symm
  have hdiv_smul : ∀ (a : ℝ) (φ : Eucl N → Eucl N), ContDiff ℝ 1 φ → ∀ x : Eucl N,
      divergence N (fun y => φ (a • y)) x = a * divergence N φ (a • x) := fun a φ hφ x => by
    unfold divergence; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd1 := ((cd_coord hφ i).differentiable one_ne_zero (a • x)).hasFDerivAt
    have hd2 : HasFDerivAt (fun y : Eucl N => a • y)
        (a • ContinuousLinearMap.id ℝ (Eucl N)) x := (hasFDerivAt_id x).const_smul a
    change fderiv ℝ ((fun y => φ y i) ∘ fun y => a • y) x (stdBasis N i) = _
    rw [(hd1.comp x hd2).fderiv]; simp
  have hadm_to : ∀ (a : ℝ) (ha : 0 < a) (U : Set (Eucl N)) (φ : Eucl N → Eucl N),
      IsAdmissibleTest N U φ → IsAdmissibleTest N (a • U) (fun y => φ (a⁻¹ • y)) :=
    fun a ha U φ ⟨hc, hcs, hts, hn⟩ =>
      ⟨hc.comp (contDiff_id.const_smul a⁻¹),
        hcs.comp_homeomorph (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')),
        Subset.trans (closure_minimal
          (fun y hy => show a⁻¹ • y ∈ tsupport φ from subset_tsupport φ hy)
          ((isClosed_tsupport φ).preimage (continuous_const_smul a⁻¹)))
          (fun y (hy : a⁻¹ • y ∈ tsupport φ) => ⟨a⁻¹ • y, hts hy, smul_inv_smul₀ ha.ne' y⟩),
        fun y ⟨x, hx, he⟩ => by dsimp only; rw [← he, inv_smul_smul₀ ha.ne']; exact hn x hx⟩
  have hint_to : ∀ (a : ℝ) (ha : 0 < a) (U : Set (Eucl N)) (hU : IsOpen U)
      {E : Type} [NormedAddCommGroup E] (f : Eucl N → E),
      IntegrableOn f U volume → IntegrableOn (fun y => f (a⁻¹ • y)) (a • U) volume := by
    intro a ha U hU E _ f hf
    rw [← integrable_indicator_iff (hU.smul₀ ha.ne').measurableSet]
    have heq : (a • U).indicator (fun y => f (a⁻¹ • y)) =
        fun y => U.indicator f (a⁻¹ • y) := by
      ext y; by_cases hy : y ∈ a • U
      · rcases hy with ⟨x, hx, rfl⟩
        have hm : a • x ∈ a • U := ⟨x, hx, rfl⟩
        rw [indicator_of_mem hm, inv_smul_smul₀ ha.ne', indicator_of_mem hx]
      · have hnx : a⁻¹ • y ∉ U := fun h => hy ⟨a⁻¹ • y, h, smul_inv_smul₀ ha.ne' y⟩
        rw [indicator_of_notMem hy, indicator_of_notMem hnx]
    rw [heq]
    exact ((integrable_indicator_iff hU.measurableSet).mpr hf).comp_smul (inv_ne_zero ha.ne')
  have hker_to : ∀ (a : ℝ) (ha : 0 < a) (U : Set (Eucl N)) (hU : IsOpen U) (w : Eucl N → Eucl N),
      IsInKerSymGrad N U w → IsInKerSymGrad N (a • U) (fun y => w (a⁻¹ • y)) := by
    intro a ha U hU w ⟨hloc, hsym⟩
    refine ⟨fun y hy => ?_, fun Ψ hcd hcs hts htr => ?_⟩
    · rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨V, hV, hVx⟩ := hloc x hx
      rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hV
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨ε, hε, hbU⟩ := Metric.isOpen_iff.mp hU x hx
      let ρ := min δ ε
      have hρ : 0 < ρ := lt_min hδ hε
      have hi : IntegrableOn w (ball x ρ) volume :=
        hVx.mono_set (Subset.trans (ball_subset_ball (min_le_left δ ε)) hball)
      have hi' := hint_to a ha (ball x ρ) isOpen_ball w hi
      refine ⟨a • ball x ρ, nhdsWithin_le_nhds
        ((isOpen_ball.smul₀ ha.ne').mem_nhds ⟨x, mem_ball_self hρ, rfl⟩), hi'⟩
    · let Φ : Eucl N → Matrix (Fin N) (Fin N) ℝ := fun x => Ψ (a • x)
      have hΦ_cd : ∀ i j, ContDiff ℝ ∞ (fun x => Φ x i j) := fun i j =>
        (hcd i j).comp (contDiff_id.const_smul a)
      have hΦ_cs : ∀ i j, HasCompactSupport (fun x => Φ x i j) := fun i j =>
        (hcs i j).comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne')
      have hΦ_ts : ∀ i j, tsupport (fun x => Φ x i j) ⊆ U := fun i j x hx => by
        have : a • x ∈ a • U := hts i j (closure_minimal
          (fun z hz => show a • z ∈ tsupport (fun y => Ψ y i j) from
            subset_tsupport (fun y => Ψ y i j) hz)
          ((isClosed_tsupport (fun y => Ψ y i j)).preimage (continuous_const_smul a)) hx)
        rcases this with ⟨z, hz, he⟩
        have hzx : z = x := by simpa [inv_smul_smul₀ ha.ne'] using congrArg (a⁻¹ • ·) he
        exact hzx ▸ hz
      have hΦ_tr : ∀ x, (Φ x).transpose = Φ x := fun x => htr (a • x)
      have hmd : ∀ x i, matrixDivergence N Φ x i = a * matrixDivergence N Ψ (a • x) i := by
        intro x i; unfold matrixDivergence; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hd1 := (((hcd i j).of_le le_top₁).differentiable
          one_ne_zero (a • x)).hasFDerivAt
        change fderiv ℝ ((fun y => Ψ y i j) ∘ fun y => a • y) x (stdBasis N j) = _
        rw [(hd1.comp x ((hasFDerivAt_id x).const_smul a)).fderiv]; simp
      have hzero := hsym Φ hΦ_cd hΦ_cs hΦ_ts hΦ_tr
      have hcomp := (volume : Measure (Eucl N)).integral_comp_smul
        ((a • U).indicator fun y => ∑ i : Fin N, w (a⁻¹ • y) i * matrixDivergence N Ψ y i) a
      have haN : 0 < a ^ N := pow_pos ha N
      rw [smul_eq_mul, hfin, abs_of_pos (inv_pos.mpr haN)] at hcomp
      have hind : (fun x : Eucl N => (a • U).indicator
          (fun y => ∑ i : Fin N, w (a⁻¹ • y) i * matrixDivergence N Ψ y i) (a • x)) =
          U.indicator (fun x => a⁻¹ * ∑ i : Fin N, w x i * matrixDivergence N Φ x i) := by
        ext x; by_cases hx : x ∈ U
        · have hm : a • x ∈ a • U := ⟨x, hx, rfl⟩
          rw [indicator_of_mem hm, indicator_of_mem hx, inv_smul_smul₀ ha.ne', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hmd x i]; field_simp [ha.ne']
        · have hnm : a • x ∉ a • U := fun ⟨z, hz, he⟩ => hx (by
            have hzx : z = x := by simpa [inv_smul_smul₀ ha.ne'] using congrArg (a⁻¹ • ·) he
            exact hzx ▸ hz)
          rw [indicator_of_notMem hnm, indicator_of_notMem hx]
      rw [hind, integral_indicator hU.measurableSet,
        integral_indicator (hU.smul₀ ha.ne').measurableSet,
        integral_const_mul, hzero, mul_zero] at hcomp
      exact (mul_eq_zero.mp hcomp.symm).resolve_left (inv_ne_zero haN.ne')
  have hdir : ∀ (a : ℝ) (ha : 0 < a) (U : Set (Eucl N)) (hU : IsOpen U) (s : ℝ),
      (∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N), IsBV N (a • U) u → IsInKerSymGrad N (a • U) w →
        tvGrad N (a • U) u ≤ C * (tvGradSub N (a • U) u w + s * l1Norm N (a • U) u)) →
      ∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N), IsBV N U u → IsInKerSymGrad N U w →
        tvGrad N U u ≤ C * (tvGradSub N U u w + (s * a) * l1Norm N U u) := by
    intro a ha U hU s hC u w hu hw
    have haN : 0 < a ^ N := pow_pos ha N
    let ua : Eucl N → ℝ := fun y => a * u (a⁻¹ • y)
    let wa : Eucl N → Eucl N := fun y => w (a⁻¹ • y)
    have h1 : tvGradSet N (a • U) ua = (fun t => a ^ N * t) '' tvGradSet N U u := by
      have hsc := hscale_int a ha U hU.measurableSet
      ext t; constructor
      · rintro ⟨ψ, hψ, rfl⟩
        have hφ : IsAdmissibleTest N U (fun y => ψ (a • y)) := by
          simpa only [inv_inv, inv_smul_smul₀ ha.ne'] using
            hadm_to a⁻¹ (inv_pos.mpr ha) (a • U) ψ hψ
        refine ⟨_, ⟨_, hφ, rfl⟩, ?_⟩
        dsimp only; rw [hsc]; congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [ua]; rw [inv_smul_smul₀ ha.ne', hdiv_smul a ψ hψ.1 x]; ring
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; refine ⟨_, hadm_to a ha U φ hφ, ?_⟩
        dsimp only; rw [hsc]; congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [ua]
        rw [inv_smul_smul₀ ha.ne', hdiv_smul a⁻¹ φ hφ.1 (a • x), inv_smul_smul₀ ha.ne']
        field_simp [ha.ne']
    have h2 : tvGradSubSet N (a • U) ua wa = (fun t => a ^ N * t) '' tvGradSubSet N U u w := by
      have hsc := hscale_int a ha U hU.measurableSet
      ext t; constructor
      · rintro ⟨ψ, hψ, rfl⟩
        have hφ : IsAdmissibleTest N U (fun y => ψ (a • y)) := by
          simpa only [inv_inv, inv_smul_smul₀ ha.ne'] using
            hadm_to a⁻¹ (inv_pos.mpr ha) (a • U) ψ hψ
        refine ⟨_, ⟨_, hφ, rfl⟩, ?_⟩
        dsimp only; rw [hsc]; congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [ua, wa]; rw [inv_smul_smul₀ ha.ne', hdiv_smul a ψ hψ.1 x]; ring
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; refine ⟨_, hadm_to a ha U φ hφ, ?_⟩
        dsimp only; rw [hsc]; congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [ua, wa]
        rw [inv_smul_smul₀ ha.ne', hdiv_smul a⁻¹ φ hφ.1 (a • x), inv_smul_smul₀ ha.ne']
        field_simp [ha.ne']
    have hsup : ∀ S : Set ℝ, S.Nonempty → sSup ((fun t => a ^ N * t) '' S) = a ^ N * sSup S :=
      fun S hne => by
        by_cases hb : BddAbove S
        · refine le_antisymm (csSup_le (hne.image _) ?_) ?_
          · rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hb ht) haN.le
          · rw [← le_div_iff₀' haN]; refine csSup_le hne fun t ht => (le_div_iff₀' haN).mpr ?_
            exact le_csSup (Monotone.map_bddAbove
              (fun _ _ h => mul_le_mul_of_nonneg_left h haN.le) hb) ⟨t, ht, rfl⟩
        · have hnb : ¬BddAbove ((fun t => a ^ N * t) '' S) := fun ⟨B, hB⟩ => hb
            ⟨B / a ^ N, fun t ht => (le_div_iff₀' haN).mpr (hB ⟨t, ht, rfl⟩)⟩
          rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hnb, mul_zero]
    have hin := hC ua wa ⟨(hint_to a ha U hU u hu.1).const_mul a, h1 ▸ Monotone.map_bddAbove
      (fun _ _ h => mul_le_mul_of_nonneg_left h haN.le) hu.2⟩ (hker_to a ha U hU w hw)
    have hl : l1Norm N (a • U) ua = a ^ N * (a * l1Norm N U u) := by
      unfold l1Norm; rw [hscale_int a ha U hU.measurableSet]; congr 1
      simp_rw [ua, inv_smul_smul₀ ha.ne', abs_mul, abs_of_pos ha, integral_const_mul]
    rw [tvGrad, h1, hsup _ ⟨0, zero_tv N U u⟩, ← tvGrad, tvGradSub, h2,
      hsup _ ⟨0, zero_tvSub N U u w⟩, ← tvGradSub, hl] at hin
    exact le_of_mul_le_mul_left (le_trans hin (le_of_eq (by ring))) haN
  constructor
  · rintro ⟨hC0, hC⟩; refine ⟨hC0, fun u w hu hw => ?_⟩
    simpa only [one_mul] using hdir r hr Ω hΩ 1 (fun u w hu hw => by simpa using hC u w hu hw)
      u w hu hw
  · rintro ⟨hC0, hC⟩; refine ⟨hC0, fun u w hu hw => ?_⟩
    have h := hdir r⁻¹ (inv_pos.mpr hr) (r • Ω) (hΩ.smul₀ hr0) r
      (fun u w hu hw => by rw [inv_smul_smul₀ hr0] at hu hw ⊢; exact hC u w hu hw) u w hu hw
    rwa [mul_inv_cancel₀ hr0, one_mul] at h

/-- Exact best constant on every scaled open square `(0, L)^2` with `0 < L ≤ 1`:
`C*((0, L)^2) = 3√2 / L`. -/
theorem bestConstant_scaledSquare {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    bestConstant 2 {x : Eucl 2 | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) L} = 3 * Real.sqrt 2 / L := by
  have hset : {x : Eucl 2 | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) L} = L • unitSquare := by
    ext x; constructor
    · intro hx; refine ⟨L⁻¹ • x, fun i => ?_, smul_inv_smul₀ hL0.ne' x⟩
      rcases hx i with ⟨h1, h2⟩
      change 0 < L⁻¹ * x i ∧ L⁻¹ * x i < 1
      exact ⟨by positivity, by rw [inv_mul_lt_iff₀ hL0]; linarith⟩
    · rintro ⟨z, hz, rfl⟩ i
      rcases hz i with ⟨h1, h2⟩
      change 0 < L * z i ∧ L * z i < L
      exact ⟨by positivity, by nlinarith⟩
  rw [hset]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · rw [mem_admissibleConstants_smul_iff isOpen_uSq hL0]
    refine ⟨by positivity, fun u w hu hw => ?_⟩
    have hdec := unitSquare_decoupled_inequality hu hw
    have hsub_nn : 0 ≤ tvGradSub 2 unitSquare u w := by
      have hconn : IsConnected unitSquare := by
        rw [uSq_eq_tr]
        exact isConn_cSq.image _ (continuous_add_const _).continuousOn
      obtain ⟨A, b, _, hae⟩ := (mem_kerSymGrad_iff isOpen_uSq hconn w).mp hw
      rw [tvSub_congr EventuallyEq.rfl hae]
      have hU_sub : unitSquare ⊆ closedBall (0 : Eucl 2) 2 := fun x hx => by
        rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
          nsq2]
        have h0 := hx 0; have h1 := hx 1; rw [mem_Ioo] at h0 h1; nlinarith
      have hkc : Continuous (killingField 2 A b) := ((cd_eucl (n := ∞)).mpr fun i => by
        simp only [killingField, Matrix.mulVec, dotProduct]
        exact (ContDiff.sum fun j _ => contDiff_const.mul
          (eproj 2 j).contDiff).add contDiff_const).continuous
      exact tvSub_nn (bdd_tvSub isOpen_uSq.measurableSet hu
        ((hkc.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set hU_sub))
    have hlt := three_add_half_sqrt_six_lt
    have hcoef : 3 + Real.sqrt 6 / 2 ≤ 3 * Real.sqrt 2 / L := by
      have : 3 * Real.sqrt 2 ≤ 3 * Real.sqrt 2 / L := by
        rw [le_div_iff₀ hL0]
        exact mul_le_of_le_one_right (by positivity) hL1
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hsub_nn
    have hcancel : 3 * Real.sqrt 2 / L * (L * l1Norm 2 unitSquare u) =
        3 * Real.sqrt 2 * l1Norm 2 unitSquare u := by field_simp [hL0.ne']
    linarith
  · intro C hC
    have htr : L • unitSquare = (fun z => (LinearIsometryEquiv.refl ℝ (Eucl 2)) z +
        L • vec2 (1 / 2) (1 / 2)) '' (L • centeredSquare) := by
      rw [uSq_eq_tr]; ext x
      simp only [mem_smul_set, mem_image]; dsimp only [LinearIsometryEquiv.refl]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨L • z, ⟨z, hz, rfl⟩, (smul_add L z _).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z + vec2 (1 / 2) (1 / 2), ⟨z, hz, rfl⟩,
        smul_add L z _⟩
    rw [htr, admissibleConstants_isometry_eq _ _ _ (isOpen_cSq.smul₀ hL0.ne'),
      mem_admissibleConstants_smul_iff isOpen_cSq hL0] at hC
    let b : Eucl 2 := vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)
    have hbn : ‖b‖ = 1 := by
      have : ‖b‖ ^ 2 = 1 := by
        rw [nsq2]; dsimp [b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [norm_nonneg b]
    obtain ⟨hu, hw, htv, hsub⟩ :=
      affine_isBV_and_norms isOpen_cSq isBdd_cSq b 0
    have hin := hC.2 _ _ hu hw
    rw [htv, hbn, vol_cSq, mul_one, hsub, zero_add] at hin
    have hl1 : l1Norm 2 centeredSquare (fun z => inner ℝ b z + 0) = 1 / (3 * Real.sqrt 2) := by
      unfold l1Norm
      have : ∀ z : Eucl 2, |inner ℝ b z + 0| = (1 / Real.sqrt 2) * |z 0 + 1 * z 1| := fun z => by
        dsimp only [b]; rw [inn2, add_zero]; dsimp
        rw [show (1 / Real.sqrt 2) * z 0 + (1 / Real.sqrt 2) * z 1 =
            (1 / Real.sqrt 2) * (z 0 + 1 * z 1) by ring,
          abs_mul, abs_of_pos (by positivity)]
      simp_rw [this, integral_const_mul,
        integral_abs_linear_centeredSquare zero_le_one le_rfl]; field_simp; ring
    rw [hl1] at hin; rw [div_le_iff₀ hL0]
    have h3 : (0 : ℝ) < 3 * Real.sqrt 2 := by positivity
    have := mul_le_mul_of_nonneg_right hin h3.le
    field_simp [h3.ne'] at this; linarith

/-- **Universal Regularized Divergence-Free Killing-Field Interior Bound** (`N ≥ 0`):
for any open `Ω ⊂ ℝ^N`, compact `K ⊆ Ω`, and smooth cutoff `ζ ∈ C^∞_c(Ω)` with `0 ≤ ζ ≤ 1`,
`ζ = 1` on `K`, and `‖∇ζ‖ ≤ M`, every `u ∈ BV(Ω)` and every affine Killing field `w = A x + b`
(`A^T = -A`) satisfy `∫_K ‖w(x)‖ dx ≤ ‖Du - w‖_{M(Ω)} + M * ‖u‖_{L^1(Ω)}`.
The regularized field `φ_η(x) = ζ(x) (‖w(x)‖^2 + η^2)^{-1/2} w(x)` has exact divergence
`(‖w(x)‖^2 + η^2)^{-1/2} ⟨∇ζ(x), w(x)⟩` because both `tr A = 0` and `⟨w, A w⟩ = 0`. -/
lemma killingField_interior_l1_le {N : ℕ} {Ω K : Set (Eucl N)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ζ : Eucl N → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    (hζ_cs : HasCompactSupport ζ) (hζ_ts : tsupport ζ ⊆ Ω)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1) (hζK : ∀ x ∈ K, ζ x = 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hζ_grad : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M)
    {u : Eucl N → ℝ} (hu : IsBV N Ω u)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = -A) (b : Eucl N)
    (hsub_bdd : BddAbove (tvGradSubSet N Ω u (killingField N A b))) :
    ∫ x in K, ‖killingField N A b x‖ ≤
      tvGradSub N Ω u (killingField N A b) + M * l1Norm N Ω u := by
  let w : Eucl N → Eucl N := killingField N A b
  have hw_cd : ContDiff ℝ ∞ w := (cd_eucl (n := ∞)).mpr fun i => by
    simp only [w, killingField, Matrix.mulVec, dotProduct]
    exact (ContDiff.sum fun j _ => contDiff_const.mul
      (eproj N j).contDiff).add contDiff_const
  have hdiag : ∀ i : Fin N, A i i = 0 := fun i => by
    have := congr_fun (congr_fun hA i) i; simp [Matrix.transpose_apply] at this; linarith
  have hskew_quad : ∀ x : Eucl N, ∑ i : Fin N, w x i * (∑ j : Fin N, A i j * w x j) = 0 := by
    intro x
    have hsum : ∀ i j : Fin N, A j i = -A i j := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
    have hswap : ∑ i : Fin N, ∑ j : Fin N, w x i * (A i j * w x j) =
        -(∑ i : Fin N, ∑ j : Fin N, w x i * (A i j * w x j)) := by
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        have hji : A j i = -A i j := by linarith [hsum j i]
        change w x j * (A j i * w x i) = -(w x i * (A i j * w x j)); rw [hji]; ring
    simp_rw [Finset.mul_sum]; linarith
  have heta : ∀ η : ℝ, 0 < η →
      (∫ x in K, ‖w x‖) - η * volume.real K ≤
        tvGradSub N Ω u w + M * l1Norm N Ω u := by
    intro η hη
    let s : Eucl N → ℝ := fun x => Real.sqrt (‖w x‖ ^ 2 + η ^ 2)
    have hs_pos : ∀ x, 0 < s x := fun x => Real.sqrt_pos.mpr (by positivity)
    have hw_le_s : ∀ x, ‖w x‖ ≤ s x := fun x => by
      rw [← Real.sqrt_sq (norm_nonneg (w x))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η))
    have hsq_cd : ContDiff ℝ ∞ (fun x => ‖w x‖ ^ 2 + η ^ 2) := by
      have : (fun x => ‖w x‖ ^ 2 + η ^ 2) = fun x => (∑ j : Fin N, w x j ^ 2) + η ^ 2 := by
        ext x; rw [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [this]
      exact (ContDiff.sum fun j _ => (cd_coord hw_cd j).pow 2).add contDiff_const
    let φ : Eucl N → Eucl N := fun x => (ζ x / s x) • w x
    have hs_cd : ContDiff ℝ 1 s :=
      (hsq_cd.of_le le_top₁).sqrt fun x => (by positivity)
    have hφ_cd : ContDiff ℝ 1 φ :=
      (((hζ_cd.of_le le_top₁).div hs_cd fun x => (hs_pos x).ne').smul
        (hw_cd.of_le le_top₁))
    have hφ_ts_sub : tsupport φ ⊆ tsupport ζ :=
      closure_minimal (fun x hx => subset_tsupport ζ fun h0 => hx (by simp [φ, h0]))
        (isClosed_tsupport ζ)
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact hζ_cs.isCompact
        (Subset.trans subset_closure hφ_ts_sub)
    have hφ_norm : ∀ x ∈ Ω, ‖φ x‖ ≤ 1 := fun x _ => by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hζ0 x) (hs_pos x).le), div_mul_eq_mul_div,
        div_le_one (hs_pos x)]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hζ1 x)) (hw_le_s x)
    have hφ_adm : IsAdmissibleTest N Ω φ :=
      ⟨hφ_cd, hφ_cs, Subset.trans hφ_ts_sub hζ_ts, hφ_norm⟩
    have hdiv_φ : ∀ x : Eucl N, |divergence N φ x| ≤ M := fun x => by
      have hw_fd : ∀ j i : Fin N,
          fderiv ℝ (fun y : Eucl N => w y j) x (stdBasis N i) = A j i := fun j i => by
        have hd : HasFDerivAt (fun y : Eucl N => (∑ k : Fin N, A j k * y k) + b j)
            (∑ k : Fin N, A j k • (eproj N k)) x :=
          (HasFDerivAt.fun_sum fun k _ =>
            (eproj N k).hasFDerivAt.const_mul (A j k)).add_const (b j)
        have hfn : (fun y : Eucl N => w y j) = fun y => (∑ k : Fin N, A j k * y k) + b j := by
          ext y; simp [w, killingField, Matrix.mulVec, dotProduct]
        rw [hfn, hd.fderiv]
        have : ∀ k : Fin N, (eproj N k) (stdBasis N i) =
            if k = i then 1 else 0 := fun k => by
          change (EuclideanSpace.single i (1 : ℝ)) k = _; rw [PiLp.single_apply, eq_comm]
        simp [this]
      have hs_fd : ∀ i : Fin N, fderiv ℝ s x (stdBasis N i) =
          (∑ j : Fin N, w x j * A j i) / s x := fun i => by
        have hq : HasFDerivAt (fun y : Eucl N => (∑ j : Fin N, w y j ^ 2) + η ^ 2)
            (∑ j : Fin N, (2 * w x j) • fderiv ℝ (fun y => w y j) x) x := by
          refine (HasFDerivAt.fun_sum fun j _ => ?_).add_const (η ^ 2)
          have hj := (((cd_coord hw_cd j).of_le le_top₁).differentiable one_ne_zero x).hasFDerivAt
          exact (hj.pow 2).congr_fderiv (by ext v; simp [smul_eq_mul])
        have hfn : (fun y : Eucl N => ‖w y‖ ^ 2 + η ^ 2) =
            fun y => (∑ j : Fin N, w y j ^ 2) + η ^ 2 := by
          ext y; rw [EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp [Real.norm_eq_abs, sq_abs]
        have hs_h : HasFDerivAt s
            ((1 / (2 * s x)) • ∑ j : Fin N, (2 * w x j) • fderiv ℝ (fun y => w y j) x) x := by
          refine ((hfn ▸ hq).sqrt (by positivity)).congr_fderiv ?_
          ext v; simp [s, one_div, smul_eq_mul]
        rw [hs_h.fderiv]; simp only [smul_apply, sum_apply,
          smul_eq_mul, hw_fd, mul_assoc]
        rw [← Finset.mul_sum]; have hsn := (hs_pos x).ne'; field_simp [hsn]
      have hdiv_eq : divergence N φ x = fderiv ℝ ζ x (w x) / s x := by
        unfold divergence
        have hterm : ∀ i : Fin N, fderiv ℝ (fun y => φ y i) x (stdBasis N i) =
            (fderiv ℝ ζ x (stdBasis N i) * w x i) / s x -
              ζ x * (w x i * (∑ j : Fin N, w x j * A j i)) / s x ^ 3 := fun i => by
          have hζd := ((hζ_cd.of_le le_top₁).differentiable
            one_ne_zero x).hasFDerivAt
          have hsd := (hs_cd.differentiable one_ne_zero x).hasFDerivAt
          have hwd :=
            ((((cd_coord hw_cd i).of_le le_top₁)).differentiable one_ne_zero x).hasFDerivAt
          have hinv : HasFDerivAt (fun y => (s y)⁻¹) (-(s x ^ 2)⁻¹ • fderiv ℝ s x) x :=
            (hasDerivAt_inv (hs_pos x).ne').comp_hasFDerivAt x hsd
          have hqd : HasFDerivAt (fun y => (ζ y * (s y)⁻¹) * w y i) _ x :=
            (hζd.mul hinv).mul hwd
          have hfn : (fun y : Eucl N => φ y i) = fun y => (ζ y * (s y)⁻¹) * w y i := by
            ext y; simp [φ, div_eq_mul_inv]
          rw [hfn, hqd.fderiv]; simp [smul_eq_mul, hw_fd i i, hdiag i, hs_fd i]
          have hsn := (hs_pos x).ne'; field_simp [hsn]; ring
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib,
          ← Finset.sum_div, ← Finset.sum_div, sub_eq_add_neg]
        have hkill : ∑ i : Fin N, ζ x * (w x i * ∑ j : Fin N, w x j * A j i) = 0 := by
          rw [← Finset.mul_sum]
          have : ∑ i : Fin N, w x i * ∑ j : Fin N, w x j * A j i =
              ∑ j : Fin N, w x j * ∑ i : Fin N, A j i * w x i := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          rw [this, hskew_quad x, mul_zero]
        rw [hkill, zero_div, neg_zero, add_zero]
        congr 1
        have hw_exp : w x = ∑ i : Fin N, w x i • stdBasis N i := by
          ext k; simp [stdBasis, Pi.single_apply]
        conv_rhs => rw [hw_exp, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hdiv_eq, abs_div, abs_of_pos (hs_pos x), div_le_iff₀ (hs_pos x)]
      calc |fderiv ℝ ζ x (w x)| ≤ ‖fderiv ℝ ζ x‖ * ‖w x‖ := (fderiv ℝ ζ x).le_opNorm (w x)
        _ ≤ M * s x := mul_le_mul (hζ_grad x) (hw_le_s x) (norm_nonneg _) hM0
    have hpair : ∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x)) ≤
        tvGradSub N Ω u w := le_csSup hsub_bdd ⟨φ, hφ_adm, rfl⟩
    have hi_u := intOn_mul_div hu.1 hφ_cd hφ_cs
    have hi_w := intOn_inner (hw_cd.continuous.locallyIntegrable.locallyIntegrableOn _)
      hφ_cd hφ_cs hφ_adm.2.2.1
    rw [integral_add hi_u hi_w] at hpair
    have hu_lb : -(M * l1Norm N Ω u) ≤ ∫ x in Ω, u x * divergence N φ x := by
      have : |∫ x in Ω, u x * divergence N φ x| ≤ M * l1Norm N Ω u := by
        calc |∫ x in Ω, u x * divergence N φ x|
            ≤ ∫ x in Ω, |u x * divergence N φ x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in Ω, M * |u x| := setIntegral_mono_on hi_u.abs (hu.1.abs.const_mul M)
              hΩ.measurableSet fun x _ => by
                rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hdiv_φ x) (abs_nonneg _)
          _ = M * l1Norm N Ω u := integral_const_mul M _
      linarith [(abs_le.mp this).1]
    have hw_lb : (∫ x in K, ‖w x‖) - η * volume.real K ≤
        ∫ x in Ω, inner ℝ (w x) (φ x) := by
      have hK_le : ∫ x in K, inner ℝ (w x) (φ x) ≤ ∫ x in Ω, inner ℝ (w x) (φ x) :=
        setIntegral_mono_set hi_w (Eventually.of_forall fun x => by
          dsimp only [φ]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          exact mul_nonneg (div_nonneg (hζ0 x) (hs_pos x).le) (sq_nonneg _)) hKΩ.eventuallyLE
      have hpt : ∀ x ∈ K, ‖w x‖ - η ≤ inner ℝ (w x) (φ x) := fun x hx => by
        dsimp only [φ]; rw [hζK x hx, real_inner_smul_right, real_inner_self_eq_norm_sq,
          one_div, inv_mul_eq_div, le_div_iff₀ (hs_pos x)]
        have hs2 : s x ^ 2 = ‖w x‖ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
        have h1 : s x ≤ ‖w x‖ + η := by
          rw [← Real.sqrt_sq (add_nonneg (norm_nonneg (w x)) hη.le)]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (w x)])
        nlinarith [hs_pos x, hs2, h1, hη, norm_nonneg (w x)]
      have hsub_i : (∫ x in K, ‖w x‖) - η * volume.real K = ∫ x in K, (‖w x‖ - η) := by
        rw [integral_sub (hw_cd.continuous.norm.continuousOn.integrableOn_compact hK)
          (integrableOn_const (hs := hK.measure_lt_top.ne)), setIntegral_const, smul_eq_mul,
          mul_comm]
      rw [hsub_i]
      exact le_trans (setIntegral_mono_on
        ((hw_cd.continuous.norm.continuousOn.integrableOn_compact hK).sub
          (integrableOn_const (hs := hK.measure_lt_top.ne)))
        (hi_w.mono_set hKΩ) hK.measurableSet hpt) hK_le
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (∫ x in K, ‖w x‖) - (1 / ((n : ℝ) + 1)) * volume.real K) atTop
      (𝓝 (∫ x in K, ‖w x‖)) := by
    have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * volume.real K) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 1
          (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))).mul_const (volume.real K)
    simpa using (tendsto_const_nhds (x := ∫ x in K, ‖w x‖)).sub h0
  exact le_of_tendsto hlim (Eventually.of_forall fun n => heta _ (by positivity))

lemma kf_ratio_cp {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Eucl N), IsCompact K ∧ K ⊆ Ω ∧
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (b : Eucl N),
        ∫ x in Ω, ‖killingField N A b x‖ ≤ (1 + ε) * ∫ x in K, ‖killingField N A b x‖ := by
  rcases isEmpty_or_nonempty (Fin N) with hE | ⟨i₀⟩
  · have hsub_s : Subsingleton (Eucl N) := inferInstance
    exact ⟨Ω, Set.Subsingleton.isCompact (fun a _ b _ => Subsingleton.elim a b), Subset.rfl,
      fun _ _ => le_trans (le_rfl) (le_mul_of_one_le_left
        (setIntegral_nonneg hΩ_open.measurableSet fun _ _ => norm_nonneg _)
        (by linarith : (1 : ℝ) ≤ 1 + ε))⟩
  obtain ⟨R, hR_sub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl N)).mp hΩ_bdd
  let R₁ : ℝ := max R 1
  have hR₁ : 1 ≤ R₁ := le_max_right R 1
  have hΩ_R : ∀ x ∈ Ω, ‖x‖ ≤ R₁ := fun x hx =>
    le_trans (by simpa [mem_closedBall, dist_zero_right] using hR_sub hx) (le_max_left R 1)
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  let P := (Fin N → Fin N → ℝ) × Eucl N
  let wf : P → Eucl N → Eucl N := fun p => killingField N p.1 p.2
  have hwf_bound : ∀ (p : P) (x : Eucl N),
      ‖wf p x‖ ≤ ((N : ℝ) ^ 2 * ‖x‖ + 1) * ‖p‖ := fun p x => by
    have hA_le : ∀ i j : Fin N, |p.1 i j| ≤ ‖p‖ := fun i j =>
      le_trans (le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (p.1 i) j)
        (norm_le_pi_norm p.1 i)) (le_max_left ‖p.1‖ ‖p.2‖)
    have hb_le : ‖p.2‖ ≤ ‖p‖ := le_max_right ‖p.1‖ ‖p.2‖
    have hsplit : wf p x = (toE N)
        (fun i => ∑ j : Fin N, p.1 i j * x j) + p.2 := by
      ext i; simp [wf, killingField, Matrix.mulVec, dotProduct]
    have hlin : ‖(toE N)
        (fun i : Fin N => ∑ j : Fin N, p.1 i j * x j)‖ ≤ (N : ℝ) ^ 2 * ‖x‖ * ‖p‖ := by
      rw [EuclideanSpace.norm_eq]
      have hterm : ∀ i : Fin N, ‖∑ j : Fin N, p.1 i j * x j‖ ≤ (N : ℝ) * (‖p‖ * ‖x‖) := fun i => by
        calc ‖∑ j : Fin N, p.1 i j * x j‖
            ≤ ∑ j : Fin N, ‖p.1 i j * x j‖ := norm_sum_le _ _
          _ ≤ ∑ _ : Fin N, ‖p‖ * ‖x‖ := Finset.sum_le_sum fun j _ => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hA_le i j) (PiLp.norm_apply_le x j) (abs_nonneg _) (norm_nonneg p)
          _ = (N : ℝ) * (‖p‖ * ‖x‖) := by simp
      calc Real.sqrt (∑ i : Fin N, ‖∑ j : Fin N, p.1 i j * x j‖ ^ 2)
          ≤ Real.sqrt (∑ _ : Fin N, ((N : ℝ) * (‖p‖ * ‖x‖)) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
              by simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) (hterm i))
        _ ≤ Real.sqrt (((N : ℝ) ^ 2 * ‖x‖ * ‖p‖) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hN1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
              rcases N with _ | m
              · norm_num
              · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
                nlinarith
            have hmul := mul_le_mul_of_nonneg_right hN1 (sq_nonneg ((N : ℝ) * (‖p‖ * ‖x‖)))
            have he1 : (N : ℝ) ^ 2 * ((N : ℝ) * (‖p‖ * ‖x‖)) ^ 2 =
                ((N : ℝ) ^ 2 * ‖x‖ * ‖p‖) ^ 2 := by ring
            linarith
        _ = (N : ℝ) ^ 2 * ‖x‖ * ‖p‖ := Real.sqrt_sq (by positivity)
    calc ‖wf p x‖ ≤ (N : ℝ) ^ 2 * ‖x‖ * ‖p‖ + ‖p‖ := by
          rw [hsplit]; exact le_trans (norm_add_le _ _) (add_le_add hlin hb_le)
      _ = ((N : ℝ) ^ 2 * ‖x‖ + 1) * ‖p‖ := by ring
  let C₀ : ℝ := (N : ℝ) ^ 2 * R₁ + 1
  have hC₀ : 0 < C₀ := by positivity
  have hwf_Ω : ∀ (p : P), ∀ x ∈ Ω, ‖wf p x‖ ≤ C₀ * ‖p‖ := fun p x hx =>
    le_trans (hwf_bound p x) (mul_le_mul_of_nonneg_right
      (by dsimp only [C₀]; nlinarith [hΩ_R x hx]) (norm_nonneg p))
  have hwf_cont : ∀ p : P, Continuous (wf p) := fun p =>
    ((cd_eucl (n := ∞)).mpr fun i => by
      simp only [wf, killingField, Matrix.mulVec, dotProduct]
      exact (ContDiff.sum fun j _ => contDiff_const.mul
        (eproj N j).contDiff).add contDiff_const).continuous
  have hwf_int : ∀ (p : P) (s : Set (Eucl N)), s ⊆ Ω → IntegrableOn (fun x => ‖wf p x‖) s volume :=
    fun p s hs =>
      ((hwf_cont p).norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₁)).mono_set
        (fun x hx => by rw [mem_closedBall, dist_zero_right]; exact hΩ_R x (hs hx))
  let F : P → ℝ := fun p => ∫ x in Ω, ‖wf p x‖
  have hF_lip : ∀ p q : P, |F p - F q| ≤ C₀ * volume.real Ω * ‖p - q‖ := fun p q => by
    have hsub_wf : ∀ x, wf p x - wf q x = wf (p - q) x := fun x => by
      ext i; change (∑ j, p.1 i j * x j + p.2 i) - (∑ j, q.1 i j * x j + q.2 i) =
        ∑ j, (p.1 i j - q.1 i j) * x j + (p.2 i - q.2 i)
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [← integral_sub (hwf_int p Ω Subset.rfl) (hwf_int q Ω Subset.rfl)]
    calc |∫ x in Ω, (‖wf p x‖ - ‖wf q x‖)|
        ≤ ∫ x in Ω, |‖wf p x‖ - ‖wf q x‖| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ω, C₀ * ‖p - q‖ := setIntegral_mono_on
          ((hwf_int p Ω Subset.rfl).sub (hwf_int q Ω Subset.rfl)).abs
          (integrableOn_const (hs := hΩ_fin)) hΩ_open.measurableSet fun x hx =>
            le_trans (abs_norm_sub_norm_le _ _) (by rw [hsub_wf]; exact hwf_Ω (p - q) x hx)
      _ = C₀ * volume.real Ω * ‖p - q‖ := by rw [setIntegral_const, smul_eq_mul]; ring
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun p =>
    Metric.continuousAt_iff.mpr fun δ hδ =>
      ⟨δ / (C₀ * volume.real Ω + 1), by positivity, fun {q} hq => by
        rw [Real.dist_eq]; rw [dist_eq_norm] at hq
        have h1 := hF_lip q p
        have h2 : C₀ * volume.real Ω * ‖q - p‖ ≤ (C₀ * volume.real Ω + 1) * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have h3 := (lt_div_iff₀ (show 0 < C₀ * volume.real Ω + 1 by positivity)).mp hq
        rw [mul_comm] at h3; linarith⟩
  have hF_pos : ∀ p : P, p ≠ 0 → 0 < F p := fun p hp => by
    by_contra hle
    have h0 : F p = 0 := le_antisymm (not_lt.mp hle)
      (setIntegral_nonneg hΩ_open.measurableSet fun _ _ => norm_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => norm_nonneg _) (hwf_int p Ω Subset.rfl)).mp h0
    rcases hΩ_ne with ⟨x₀, hx₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    have haeb : ∀ᵐ x ∂(volume.restrict (ball x₀ r)),
        killingField N p.1 p.2 x = killingField N 0 0 x :=
      (ae_restrict_of_ae_restrict_of_subset hball hae).mono fun x hx => by
        have hwx : wf p x = 0 := norm_eq_zero.mp hx
        have h0x : killingField N 0 0 x = 0 := by ext i; simp [killingField, Matrix.mulVec]
        exact hwx.trans h0x.symm
    obtain ⟨hA0, hb0⟩ := aff_eq_ball hr haeb
    exact hp (Prod.ext hA0 hb0)
  by_cases hS : (sphere (0 : P) 1).Nonempty
  · obtain ⟨p₀, hp₀, hp₀_min⟩ := (isCompact_sphere (0 : P) 1).exists_isMinOn hS hF_cont.continuousOn
    have hp₀_ne : p₀ ≠ 0 := fun h => by simp [h] at hp₀
    have hm₀ : 0 < F p₀ := hF_pos p₀ hp₀_ne
    let δ : ℝ := ε / (1 + ε) * F p₀ / C₀
    have hδ : 0 < δ := by positivity
    let Km : ℕ → Set (Eucl N) := fun m =>
      closedBall (0 : Eucl N) R₁ ∩ {x : Eucl N | (1 / ((m : ℝ) + 1)) ≤ infDist x Ωᶜ}
    have hKm_cp : ∀ m, IsCompact (Km m) := fun m =>
      (isCompact_closedBall 0 R₁).inter_right
        (isClosed_le continuous_const (continuous_infDist_pt Ωᶜ))
    have hKm_sub : ∀ m, Km m ⊆ Ω := fun m x ⟨_, hx⟩ => by
      by_contra hnot
      have h0 : infDist x Ωᶜ = 0 := infDist_zero_of_mem hnot
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hx' : 1 / ((m : ℝ) + 1) ≤ infDist x Ωᶜ := hx
      linarith
    have hlim_vol : Tendsto (fun m : ℕ => volume.real (Ω \ Km m)) atTop (𝓝 0) := by
      have heq_i : ∀ m, volume.real (Ω \ Km m) = ∫ x in Ω,
        (Ω \ Km m).indicator (1 : Eucl N → ℝ) x :=
        fun m => by
          rw [setIntegral_indicator (hΩ_open.measurableSet.diff (hKm_cp m).measurableSet),
            Set.inter_eq_right.mpr sdiff_subset]
          change volume.real (Ω \ Km m) = ∫ _ in Ω \ Km m, (1 : ℝ); simp
      simp_rw [heq_i]
      have := tendsto_integral_of_dominated_convergence (fun _ : Eucl N => (1 : ℝ))
        (fun m => (aestronglyMeasurable_indicator_iff
          (hΩ_open.measurableSet.diff (hKm_cp m).measurableSet)).mpr aestronglyMeasurable_const)
        (integrableOn_const (hs := hΩ_fin))
        (fun m => Eventually.of_forall fun x => by
          change ‖(Ω \ Km m).indicator (fun _ : Eucl N => (1 : ℝ)) x‖ ≤ 1
          by_cases hx : x ∈ Ω \ Km m
          · rw [indicator_of_mem hx, norm_one]
          · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one)
        (by filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
            obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
            obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / η)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop M₀] with m hm
            symm; refine indicator_of_notMem (f := fun _ : Eucl N => (1 : ℝ))
              fun hdiff : x ∈ Ω \ Km m => hdiff.2 ⟨?_, ?_⟩
            · rw [mem_closedBall, dist_zero_right]; exact hΩ_R x hx
            · have hlt_η : 1 / ((m : ℝ) + 1) < η := by
                have hm' : 1 / η < (m : ℝ) + 1 := by
                  have : (M₀ : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
                rw [div_lt_iff₀ hη] at hm'
                rw [div_lt_iff₀ (by positivity), mul_comm]; exact hm'
              have hc : Ωᶜ.Nonempty := by
                by_contra hne
                have huniv : Ω = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hne)
                have hmem : (R₁ + 1) • stdBasis N i₀.some ∈ Ω := by rw [huniv]; exact mem_univ _
                have hbd := hΩ_R _ hmem
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < R₁ + 1),
                  stdBasis, PiLp.norm_single, norm_one, mul_one] at hbd
                linarith
              exact le_trans hlt_η.le ((le_infDist hc).mpr fun z hz =>
                not_lt.mp fun hd => hz (hball (by rwa [mem_ball, dist_comm]))))
      rw [integral_zero] at this; exact this
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hlim_vol δ hδ)
    refine ⟨Km m, hKm_cp m, hKm_sub m, fun A b => ?_⟩
    let p : P := (A, b)
    by_cases hp : p = 0
    · have h0 : ∀ x, killingField N A b x = 0 := fun x => by
        have hA : (A : Fin N → Fin N → ℝ) = 0 := congrArg Prod.fst hp
        have hb : b = 0 := congrArg Prod.snd hp
        ext i; simp [killingField, Matrix.mulVec, dotProduct, hA, hb]
      simp [h0]
    · have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
      let q : P := ‖p‖⁻¹ • p
      have hq_sp : q ∈ sphere (0 : P) 1 := by
        simp [q, norm_smul, inv_mul_cancel₀ hpn.ne']
      have hFq : F p₀ ≤ F q := hp₀_min hq_sp
      have hdiff_le : ∫ x in Ω \ Km m, ‖wf q x‖ ≤ ε / (1 + ε) * F q := by
        have hvol_le : volume.real (Ω \ Km m) ≤ δ := by
          have := hm m le_rfl
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (by positivity : 0 ≤ volume.real (Ω \ Km m))] at this
          exact this.le
        calc ∫ x in Ω \ Km m, ‖wf q x‖
            ≤ ∫ _ in Ω \ Km m, C₀ * ‖q‖ := setIntegral_mono_on
              (hwf_int q (Ω \ Km m) sdiff_subset)
              (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono sdiff_subset)
                hΩ_bdd.measure_lt_top).ne))
              (hΩ_open.measurableSet.diff (hKm_cp m).measurableSet)
              fun x hx => hwf_Ω q x hx.1
          _ = C₀ * volume.real (Ω \ Km m) := by
              have hqn : ‖q‖ = 1 := by simpa using hq_sp
              rw [hqn, mul_one, setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ C₀ * δ := mul_le_mul_of_nonneg_left hvol_le hC₀.le
          _ = ε / (1 + ε) * F p₀ := by dsimp only [δ]; field_simp [hC₀.ne']
          _ ≤ ε / (1 + ε) * F q := mul_le_mul_of_nonneg_left hFq (by positivity)
      have hsplit_q : F q = (∫ x in Km m, ‖wf q x‖) + ∫ x in Ω \ Km m, ‖wf q x‖ := by
        rw [← setIntegral_union disjoint_sdiff_self_right
          (hΩ_open.measurableSet.diff (hKm_cp m).measurableSet)
          (hwf_int q (Km m) (hKm_sub m)) (hwf_int q (Ω \ Km m) sdiff_subset),
          union_sdiff_cancel (hKm_sub m)]
      have hq_ineq : F q ≤ (1 + ε) * ∫ x in Km m, ‖wf q x‖ := by
        have h1 : (1 / (1 + ε)) * F q ≤ ∫ x in Km m, ‖wf q x‖ := by
          have : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp; ring
          have : F q - ε / (1 + ε) * F q = (1 / (1 + ε)) * F q := by
            rw [← this]; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + ε by positivity)
        have : (1 + ε) * (1 / (1 + ε) * F q) = F q := by field_simp
        linarith
      have hhom : ∀ s : Set (Eucl N), ∫ x in s, ‖killingField N A b x‖ =
          ‖p‖ * ∫ x in s, ‖wf q x‖ := fun s => by
        have hpt : ∀ x, ‖killingField N A b x‖ = ‖p‖ * ‖wf q x‖ := fun x => by
          have : killingField N A b x = ‖p‖ • wf q x := by
            ext i; change ∑ j, A i j * x j + b i =
              ‖p‖ * (∑ j, (‖p‖⁻¹ * A i j) * x j + ‖p‖⁻¹ * b i)
            simp_rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hpn.ne', one_mul]
          rw [this, norm_smul, Real.norm_of_nonneg hpn.le]
        simp_rw [hpt, integral_const_mul]
      rw [hhom Ω, hhom (Km m)]
      have := mul_le_mul_of_nonneg_left hq_ineq hpn.le
      linarith
  · refine ⟨∅, isCompact_empty, empty_subset _, fun A b => ?_⟩
    let p : P := (A, b)
    have hp0 : p = 0 := by
      by_contra hne
      have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hne
      exact hS ⟨‖p‖⁻¹ • p, by simp [norm_smul, inv_mul_cancel₀ hpn.ne']⟩
    have h0 : ∀ x, killingField N A b x = 0 := fun x => by
      have hA : (A : Fin N → Fin N → ℝ) = 0 := congrArg Prod.fst hp0
      have hb : b = 0 := congrArg Prod.snd hp0
      ext i; simp [killingField, Matrix.mulVec, dotProduct, hA, hb]
    simp [h0]

lemma exists_smooth_cutoff_with_grad_bound {N : ℕ} {Ω K : Set (Eucl N)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (ζ : Eucl N → ℝ) (M : ℝ), ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∧
      (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ 1) ∧ (∀ x ∈ K, ζ x = 1) ∧
      0 ≤ M ∧ ∀ x, ‖fderiv ℝ ζ x‖ ≤ M := by
  obtain ⟨ζ, hcd, hcs, hts, h01, hK1⟩ := exists_cutoff hΩ hK hKΩ
  have h0 : ∀ x, 0 ≤ ζ x := fun x => (h01 x).1
  have h1 : ∀ x, ζ x ≤ 1 := fun x => (h01 x).2
  have hfd_cont : Continuous (fun x : Eucl N => ‖fderiv ℝ ζ x‖) :=
    ((hcd.of_le le_top₁).continuous_fderiv one_ne_zero).norm
  have hfd_cs : HasCompactSupport (fun x : Eucl N => ‖fderiv ℝ ζ x‖) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hzero : ζ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_compl_iff.mpr hcs.isCompact.isClosed).mem_nhds hnot] with y hy
        exact Function.notMem_support.mp fun hys => hy (subset_tsupport ζ hys)
      exact hx (by dsimp only; rw [hzero.fderiv_eq]; simp)
  obtain ⟨B, hB⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
  exact ⟨ζ, max B 0, hcd, hcs, hts, h0, h1, hK1, le_max_right B 0, fun x =>
    le_trans (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hB x) (le_max_left B 0)⟩

/-- **Universal Near-Optimal Decoupled Inequality on Every Bounded Connected Open `Ω ⊂ ℝ^N`**:
for every `ε > 0`, there exists `M ≥ 0` such that
`‖Du‖_{M(Ω)} ≤ (2 + ε) * ‖Du - w‖_{M(Ω)} + M * ‖u‖_{L^1(Ω)}`
for all `u ∈ BV(Ω)` and all `w ∈ ker ℰ(Ω)`. -/
theorem forall_gt_two_exists_decoupled {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N),
      IsBV N Ω u → IsInKerSymGrad N Ω w →
        tvGrad N Ω u ≤ (2 + ε) * tvGradSub N Ω u w + M * l1Norm N Ω u := by
  obtain ⟨K, hK, hKΩ, hratio⟩ := kf_ratio_cp hΩ_open hΩ_bdd hΩ_conn.nonempty hε
  obtain ⟨ζ, M₀, hζ_cd, hζ_cs, hζ_ts, hζ0, hζ1, hζK, hM₀, hζ_grad⟩ :=
    exists_smooth_cutoff_with_grad_bound hΩ_open hK hKΩ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl N)).mp hΩ_bdd
  refine ⟨(1 + ε) * M₀, by positivity, fun u w hu hw => ?_⟩
  obtain ⟨A, b, hA, hae⟩ := (mem_kerSymGrad_iff hΩ_open hΩ_conn w).mp hw
  let wk : Eucl N → Eucl N := killingField N A b
  have hwk_int : IntegrableOn wk Ω volume :=
    (((((cd_eucl (n := ∞)).mpr fun i => by
      simp only [wk, killingField, Matrix.mulVec, dotProduct]
      exact (ContDiff.sum fun j _ => contDiff_const.mul
        (eproj N j).contDiff).add contDiff_const).continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set hR)
  have hsub_eq : tvGradSub N Ω u w = tvGradSub N Ω u wk :=
    tvSub_congr EventuallyEq.rfl hae
  rw [hsub_eq]
  have htri := tv_le_sub_l1 hΩ_open.measurableSet hu hwk_int
  have hint_b := killingField_interior_l1_le hΩ_open hK hKΩ hζ_cd hζ_cs hζ_ts hζ0 hζ1 hζK
    hM₀ hζ_grad hu hA b (bdd_tvSub hΩ_open.measurableSet hu hwk_int)
  have hrat := hratio A b
  have hmul := mul_le_mul_of_nonneg_left hint_b (show 0 ≤ 1 + ε by positivity)
  linarith

/-- **Existence and Attainment of the Finite Best Constant `C*(Ω)`**:
for every bounded connected open `Ω ⊂ ℝ^N`, `admissibleConstants N Ω` is nonempty, closed, and
has least element `bestConstant N Ω`. -/
theorem isLeast_bestConstant {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) :
    IsLeast (admissibleConstants N Ω) (bestConstant N Ω) := by
  obtain ⟨M, hM0, hdec⟩ := forall_gt_two_exists_decoupled hΩ_open hΩ_bdd hΩ_conn one_pos
  have hne : (admissibleConstants N Ω).Nonempty := by
    refine ⟨max 3 M, by positivity, fun u w hu hw => ?_⟩
    have h1 := hdec u w hu hw
    have hsub_nn : 0 ≤ tvGradSub N Ω u w := by
      by_cases hb : BddAbove (tvGradSubSet N Ω u w)
      · exact le_csSup_of_le hb ⟨0, adm_zero N Ω, by simp [div_zero]⟩ le_rfl
      · rw [tvGradSub, Real.sSup_of_not_bddAbove hb]
    have hl1_nn : 0 ≤ l1Norm N Ω u :=
      setIntegral_nonneg hΩ_open.measurableSet fun _ _ => abs_nonneg _
    have ha := mul_le_mul_of_nonneg_right (le_max_left 3 M) hsub_nn
    have hb := mul_le_mul_of_nonneg_right (le_max_right 3 M) hl1_nn
    linarith
  have hlb : BddBelow (admissibleConstants N Ω) := ⟨0, fun _ h => h.1⟩
  refine ⟨⟨le_csInf hne fun _ h => h.1, fun u w hu hw => ?_⟩, fun _ h => csInf_le hlb h⟩
  set S : ℝ := tvGradSub N Ω u w + l1Norm N Ω u
  have hsub_nn : 0 ≤ tvGradSub N Ω u w := by
    by_cases hb : BddAbove (tvGradSubSet N Ω u w)
    · exact le_csSup_of_le hb ⟨0, adm_zero N Ω, by simp [div_zero]⟩ le_rfl
    · rw [tvGradSub, Real.sSup_of_not_bddAbove hb]
  have hS0 : 0 ≤ S := add_nonneg hsub_nn
    (setIntegral_nonneg hΩ_open.measurableSet fun _ _ => abs_nonneg _)
  rcases eq_or_lt_of_le hS0 with hSz | hSp
  · rcases hne with ⟨C, _, hC⟩
    have := hC u w hu hw
    change tvGrad N Ω u ≤ C * S at this; rw [← hSz, mul_zero] at this
    exact le_trans this (by rw [← hSz, mul_zero])
  · rw [← div_le_iff₀ hSp]
    exact le_csInf hne fun C hC => (div_le_iff₀ hSp).mpr (hC.2 u w hu hw)

/-- **Domain-Dilation Monotonicity**: `r ↦ C*(r • Ω)` is antitone on `(0, ∞)`. -/
theorem bestConstant_smul_antitone {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    bestConstant N (r₂ • Ω) ≤ bestConstant N (r₁ • Ω) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  have hL1 := (isLeast_bestConstant (hΩ_open.smul₀ hr₁.ne') (hΩ_bdd.smul₀ r₁)
    (hΩ_conn.image _ (continuous_const_smul r₁).continuousOn)).1
  rw [mem_admissibleConstants_smul_iff hΩ_open hr₁] at hL1
  refine (isLeast_bestConstant (hΩ_open.smul₀ hr₂.ne') (hΩ_bdd.smul₀ r₂)
    (hΩ_conn.image _ (continuous_const_smul r₂).continuousOn)).2 ?_
  rw [mem_admissibleConstants_smul_iff hΩ_open hr₂]
  refine ⟨hL1.1, fun u w hu hw => le_trans (hL1.2 u w hu hw) ?_⟩
  have hl1 : 0 ≤ l1Norm N Ω u := setIntegral_nonneg hΩ_open.measurableSet fun _ _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hle hl1) _) hL1.1

/-- **Domain-Dilation Sub-Homogeneity**: for `0 < r₁ ≤ r₂`,
`C*(r₁ • Ω) ≤ (r₂ / r₁) * C*(r₂ • Ω)`. -/
theorem bestConstant_smul_le_mul {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    bestConstant N (r₁ • Ω) ≤ (r₂ / r₁) * bestConstant N (r₂ • Ω) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  have hL2 := (isLeast_bestConstant (hΩ_open.smul₀ hr₂.ne') (hΩ_bdd.smul₀ r₂)
    (hΩ_conn.image _ (continuous_const_smul r₂).continuousOn)).1
  rw [mem_admissibleConstants_smul_iff hΩ_open hr₂] at hL2
  refine (isLeast_bestConstant (hΩ_open.smul₀ hr₁.ne') (hΩ_bdd.smul₀ r₁)
    (hΩ_conn.image _ (continuous_const_smul r₁).continuousOn)).2 ?_
  rw [mem_admissibleConstants_smul_iff hΩ_open hr₁]
  have hrat : 1 ≤ r₂ / r₁ := (one_le_div hr₁).mpr hle
  refine ⟨mul_nonneg (by positivity) hL2.1, fun u w hu hw => le_trans (hL2.2 u w hu hw) ?_⟩
  have hsub : 0 ≤ tvGradSub N Ω u w := by
    by_cases hb : BddAbove (tvGradSubSet N Ω u w)
    · exact le_csSup_of_le hb ⟨0, adm_zero N Ω, by simp [div_zero]⟩ le_rfl
    · rw [tvGradSub, Real.sSup_of_not_bddAbove hb]
  have hc : r₂ / r₁ * bestConstant N (r₂ • Ω) * (r₁ * l1Norm N Ω u) =
      bestConstant N (r₂ • Ω) * (r₂ * l1Norm N Ω u) := by field_simp [hr₁.ne']
  have hm : bestConstant N (r₂ • Ω) * tvGradSub N Ω u w ≤
      r₂ / r₁ * bestConstant N (r₂ • Ω) * tvGradSub N Ω u w :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL2.1 hrat) hsub
  linarith

/-- **Continuity of `r ↦ C*(r • Ω)` on `(0, ∞)`** for every bounded connected open `Ω ⊂ ℝ^N`. -/
theorem continuousOn_bestConstant_smul {N : ℕ} {Ω : Set (Eucl N)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) :
    ContinuousOn (fun r : ℝ => bestConstant N (r • Ω)) (Ioi 0) := by
  intro r₀ hr₀
  rw [mem_Ioi] at hr₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε => ?_)
  let C₀ := bestConstant N (r₀ • Ω)
  have hC₀ : 0 ≤ C₀ := (isLeast_bestConstant (hΩ_open.smul₀ hr₀.ne') (hΩ_bdd.smul₀ r₀)
    (hΩ_conn.image _ (continuous_const_smul r₀).continuousOn)).1.1
  let δ := min (r₀ / 2) (ε * r₀ / (2 * (C₀ + 1)))
  have hδ : 0 < δ := lt_min (half_pos hr₀) (by positivity)
  refine ⟨δ, hδ, fun {r} hr => ?_⟩
  rw [Real.dist_eq] at hr ⊢
  have hml := min_le_left (r₀ / 2) (ε * r₀ / (2 * (C₀ + 1)))
  have hr_pos : r₀ / 2 < r := by linarith [(abs_lt.mp hr).1]
  have hr0 : 0 < r := by linarith
  have hdiff : |r - r₀| < ε * r₀ / (2 * (C₀ + 1)) :=
    lt_of_lt_of_le hr (min_le_right _ _)
  rcases le_total r r₀ with hle | hle
  · have h1 := bestConstant_smul_antitone hΩ_open hΩ_bdd hΩ_conn hr0 hle
    have h2 := bestConstant_smul_le_mul hΩ_open hΩ_bdd hΩ_conn hr0 hle
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have h3 : bestConstant N (r • Ω) - C₀ ≤ (r₀ - r) / r * C₀ := by
      have : r₀ / r * C₀ - C₀ = (r₀ - r) / r * C₀ := by field_simp [hr0.ne']
      linarith
    have h4 : (r₀ - r) / r * C₀ ≤ 2 * (r₀ - r) / r₀ * C₀ := by
      have : (r₀ - r) / r ≤ (r₀ - r) / (r₀ / 2) :=
        div_le_div_of_nonneg_left (by linarith) (half_pos hr₀) hr_pos.le
      have he : (r₀ - r) / (r₀ / 2) = 2 * (r₀ - r) / r₀ := by field_simp [hr₀.ne']
      rw [he] at this; exact mul_le_mul_of_nonneg_right this hC₀
    have h5 : r₀ - r < ε * r₀ / (2 * (C₀ + 1)) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hdiff; exact hdiff
    have h6 : 2 * (r₀ - r) / r₀ * (C₀ + 1) < ε := by
      have := (lt_div_iff₀ (show 0 < 2 * (C₀ + 1) by positivity)).mp h5
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr₀]; linarith
    have h7 : 2 * (r₀ - r) / r₀ * C₀ ≤ 2 * (r₀ - r) / r₀ * (C₀ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hr₀.le)
    linarith
  · have h1 := bestConstant_smul_antitone hΩ_open hΩ_bdd hΩ_conn hr₀ hle
    have h2 := bestConstant_smul_le_mul hΩ_open hΩ_bdd hΩ_conn hr₀ hle
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    have hCr : bestConstant N (r • Ω) ≤ C₀ := h1
    have h3 : C₀ - bestConstant N (r • Ω) ≤ (r - r₀) / r₀ * C₀ := by
      have h2' : r / r₀ * bestConstant N (r • Ω) - bestConstant N (r • Ω) =
          (r - r₀) / r₀ * bestConstant N (r • Ω) := by field_simp [hr₀.ne']
      have : (r - r₀) / r₀ * bestConstant N (r • Ω) ≤ (r - r₀) / r₀ * C₀ :=
        mul_le_mul_of_nonneg_left hCr (div_nonneg (by linarith) hr₀.le)
      linarith
    have h5 : r - r₀ < ε * r₀ / (2 * (C₀ + 1)) := by
      rw [abs_of_nonneg (by linarith)] at hdiff; exact hdiff
    have h6 : (r - r₀) / r₀ * (C₀ + 1) < ε / 2 := by
      have := (lt_div_iff₀ (show 0 < 2 * (C₀ + 1) by positivity)).mp h5
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr₀]; linarith
    have h7 : (r - r₀) / r₀ * C₀ ≤ (r - r₀) / r₀ * (C₀ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hr₀.le)
    linarith

/-- One-variable piecewise-`C^1` lift into `BV(Ω)`: if `f : ℝ → ℝ` is continuous with bounded
piecewise-continuous a.e. derivative `f'` satisfying `∫_ℝ f(t) η'(t) dt = -∫_ℝ f'(t) η(t) dt` for
all `η ∈ C^1_c(ℝ)`, then on any bounded open `Ω ⊂ ℝ^{m+1}`, `u(x) = f(x 0)` lies in `BV(Ω)` with
`‖Du‖_{M(Ω)} = ∫_Ω |f'(x 0)| dx` and `‖Du - e_0‖_{M(Ω)} = ∫_Ω |f'(x 0) - 1| dx`. -/
private lemma oneDimLift_isBV_and_norms {m : ℕ} {Ω : Set (Eucl (m + 1))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf'_meas : Measurable f') {M : ℝ} (hM0 : 0 ≤ M) (hf'_bdd : ∀ t : ℝ, |f' t| ≤ M)
    (hf'_ibp : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, f' t = f b - f a) :
    IsBV (m + 1) Ω (fun x => f (x 0)) ∧
      tvGrad (m + 1) Ω (fun x => f (x 0)) ≤ ∫ x in Ω, |f' (x 0)| ∧
      tvGradSub (m + 1) Ω (fun x => f (x 0)) (fun _ => stdBasis (m + 1) 0) ≤
        ∫ x in Ω, |f' (x 0) - 1| ∧
      (∀ s : Set (Eucl (m + 1)), IsOpen s → s ⊆ Ω →
        (∀ x ∈ s, 0 ≤ f' (x 0)) → ∫ x in s, f' (x 0) ≤
          tvGrad (m + 1) Ω (fun x => f (x 0))) ∧
      (∀ (s₁ s₂ : Set (Eucl (m + 1))), IsOpen s₁ → IsOpen s₂ →
        s₁ ⊆ Ω → s₂ ⊆ Ω → Disjoint s₁ s₂ →
        (∀ x ∈ s₁, 0 ≤ f' (x 0)) → (∀ x ∈ s₂, f' (x 0) ≤ 0) →
        (∫ x in s₁, f' (x 0)) + (∫ x in s₂, (-f' (x 0))) ≤
          tvGrad (m + 1) Ω (fun x => f (x 0))) := by
  let N := m + 1
  let u : Eucl N → ℝ := fun x => f (x 0)
  have hu_cont : Continuous u := hf_cont.comp (eproj N 0).continuous
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl N)).mp hΩ_bdd
  have hfin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hu_int : IntegrableOn u Ω volume :=
    (hu_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hf'x_meas : Measurable (fun x : Eucl N => f' (x 0)) :=
    hf'_meas.comp (eproj N 0).continuous.measurable
  have hf'x_int : IntegrableOn (fun x : Eucl N => f' (x 0)) Ω volume :=
    (integrableOn_const (C := M) (hs := hfin)).mono' hf'x_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf'_bdd (x 0))
  have hf'1_int : IntegrableOn (fun x : Eucl N => f' (x 0) - 1) Ω volume :=
    hf'x_int.sub (integrableOn_const (hs := hfin))
  have hibp_1d : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∫ t : ℝ, f t * deriv η t = -∫ t : ℝ, f' t * η t := by
    intro η hη hη_cs
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hη_cs.isCompact.isBounded
    let A : ℝ := max B 0 + 1
    have hA : 0 < A := by linarith [le_max_right B 0]
    have hη_van : ∀ t : ℝ, A ≤ |t| → η t = 0 := fun t ht =>
      Function.notMem_support.mp fun hs => by
        have := hB (subset_tsupport η hs)
        rw [mem_closedBall, Real.dist_eq, sub_zero] at this
        linarith [le_max_left B 0]
    have hd_van : ∀ t : ℝ, A ≤ |t| → deriv η t = 0 := fun t ht => by
      have hzero : η =ᶠ[𝓝 t] 0 := by
        filter_upwards [(isOpen_compl_iff.mpr hη_cs.isCompact.isClosed).mem_nhds fun hs => by
          have := hB hs; rw [mem_closedBall, Real.dist_eq, sub_zero] at this
          linarith [le_max_left B 0]] with s hs
        exact Function.notMem_support.mp fun hss => hs (subset_tsupport η hss)
      rw [hzero.deriv_eq]; simp
    have hL : ∫ t : ℝ, f t * deriv η t = ∫ t in (-A)..A, f t * deriv η t := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator
        measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioc (-A) A
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        have hab : A ≤ |t| := by
          rw [mem_Ioc, not_and_or] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        dsimp only; rw [hd_van t hab, mul_zero]
    have hR_i : ∫ t : ℝ, f' t * η t = ∫ t in (-A)..A, f' t * η t := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator
        measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioc (-A) A
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        have hab : A ≤ |t| := by
          rw [mem_Ioc, not_and_or] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        dsimp only; rw [hη_van t hab, mul_zero]
    have hF_eq : ∀ t : ℝ, f t = f (-A) + ∫ s in (-A)..t, f' s := fun t => by
      rcases le_total (-A) t with h | h
      · rw [hf'_ibp (-A) t h]; ring
      · rw [intervalIntegral.integral_symm, hf'_ibp t (-A) h]; ring
    have hf'_ii : ∀ a b : ℝ, IntervalIntegrable f' volume a b := fun a b =>
      intervalIntegrable_iff.mpr ((integrableOn_const (C := M)
        (hs := measure_Ioc_lt_top.ne)).mono' hf'_meas.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hf'_bdd t))
    rw [hL, hR_i]
    have hηA : η A = 0 := hη_van A (by rw [abs_of_pos hA])
    have hηnA : η (-A) = 0 := hη_van (-A) (by rw [abs_of_neg (neg_lt_zero.mpr hA), neg_neg])
    have hby_fub : ∫ t in (-A)..A, (∫ s in (-A)..t, f' s) * deriv η t =
        -∫ s in (-A)..A, f' s * η s := by
      have haA : -A ≤ A := by linarith
      simp_rw [intervalIntegral.integral_of_le haA]
      have hsub_t : ∀ t ∈ Ioc (-A) A,
          (∫ s in (-A)..t, f' s) * deriv η t =
            ∫ s in Ioc (-A) A, (if s ≤ t then f' s * deriv η t else 0) := fun t ht => by
        rw [intervalIntegral.integral_of_le ht.1.le, ← integral_mul_const,
          ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        by_cases hs : s ∈ Ioc (-A) t
        · have hsA : s ∈ Ioc (-A) A := ⟨hs.1, le_trans hs.2 ht.2⟩
          rw [indicator_of_mem hs, indicator_of_mem hsA, if_pos hs.2]
        · by_cases hsA : s ∈ Ioc (-A) A
          · have hgt : ¬(s ≤ t) := fun hle => hs ⟨hsA.1, hle⟩
            rw [indicator_of_notMem hs, indicator_of_mem hsA, if_neg hgt]
          · rw [indicator_of_notMem hs, indicator_of_notMem hsA]
      rw [setIntegral_congr_fun measurableSet_Ioc hsub_t]
      obtain ⟨D, hD⟩ := hη_cs.deriv.exists_bound_of_continuous
        (hη.continuous_deriv le_rfl)
      have hD_all : ∀ t : ℝ, |deriv η t| ≤ max D 0 := fun t =>
        le_trans (by simpa [Real.norm_eq_abs] using hD t) (le_max_left D 0)
      have hK_int : IntegrableOn
          (fun p : ℝ × ℝ => if p.2 ≤ p.1 then f' p.2 * deriv η p.1 else 0)
          (Ioc (-A) A ×ˢ Ioc (-A) A) volume := by
        have hm : Measurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then f' p.2 * deriv η p.1 else 0) :=
          Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            ((hf'_meas.comp measurable_snd).mul
              ((hη.continuous_deriv le_rfl).measurable.comp measurable_fst))
            measurable_const
        refine (integrableOn_const (C := M * max D 0)
          (hs := by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact
            (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne)).mono'
          hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        by_cases h : p.2 ≤ p.1
        · simp only [if_pos h, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hf'_bdd p.2) (hD_all p.1) (abs_nonneg _) hM0
        · simp only [if_neg h, norm_zero]; exact mul_nonneg hM0 (le_max_right D 0)
      have hK_int' : Integrable
          (fun p : ℝ × ℝ => if p.2 ≤ p.1 then f' p.2 * deriv η p.1 else 0)
          ((volume.restrict (Ioc (-A) A)).prod (volume.restrict (Ioc (-A) A))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hK_int
      rw [← integral_prod _ hK_int', integral_prod_symm _ hK_int']
      have hinner : ∀ s ∈ Ioc (-A) A,
          ∫ t in Ioc (-A) A, (if s ≤ t then f' s * deriv η t else 0) = -(f' s * η s) := by
        intro s hs
        have heq_s : ∫ t in Ioc (-A) A, (if s ≤ t then f' s * deriv η t else 0) =
            f' s * ∫ t in Ioc s A, deriv η t := by
          rw [← integral_const_mul, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioc]
          have hne_s : ∀ᵐ t ∂volume, t ≠ s := by rw [ae_iff]; simp
          exact integral_congr_ae (hne_s.mono fun t hne => by
            by_cases ht : t ∈ Ioc s A
            · have htA : t ∈ Ioc (-A) A := ⟨lt_trans hs.1 ht.1, ht.2⟩
              rw [indicator_of_mem htA, if_pos ht.1.le, indicator_of_mem ht]
            · by_cases htA : t ∈ Ioc (-A) A
              · have hns : ¬(s ≤ t) := fun hle =>
                  ht ⟨lt_of_le_of_ne hle hne.symm, htA.2⟩
                rw [indicator_of_notMem ht, indicator_of_mem htA, if_neg hns]
              · rw [indicator_of_notMem ht, indicator_of_notMem htA])
        rw [heq_s, ← intervalIntegral.integral_of_le hs.2,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => (hη.differentiable one_ne_zero t).hasDerivAt)
            ((hη.continuous_deriv le_rfl).intervalIntegrable s A), hηA]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_neg]
    have hconst_i : ∫ t in (-A)..A, f (-A) * deriv η t = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => (hη.differentiable one_ne_zero t).hasDerivAt)
          ((hη.continuous_deriv le_rfl).intervalIntegrable (-A) A), hηA, hηnA,
        sub_self, mul_zero]
    have hrew : (fun t : ℝ => f t * deriv η t) =
        fun t => f (-A) * deriv η t + (∫ s in (-A)..t, f' s) * deriv η t := by
      ext t; conv_lhs => rw [hF_eq t]; rw [add_mul]
    have hc_prim : Continuous (fun t : ℝ => ∫ s in (-A)..t, f' s) :=
      intervalIntegral.continuous_primitive hf'_ii (-A)
    have hiA1 : IntervalIntegrable (fun t => f (-A) * deriv η t) volume (-A) A :=
      (continuous_const.mul (hη.continuous_deriv le_rfl)).intervalIntegrable (-A) A
    have hiA2 : IntervalIntegrable (fun t => (∫ s in (-A)..t, f' s) * deriv η t)
        volume (-A) A := (hc_prim.mul (hη.continuous_deriv le_rfl)).intervalIntegrable (-A) A
    rw [hrew, intervalIntegral.integral_add hiA1 hiA2, hconst_i, zero_add, hby_fub]
  have hpair : ∀ φ : Eucl N → Eucl N, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, u x * divergence N φ x = -∫ x in Ω, f' (x 0) * φ x 0 := by
    intro φ hc hcs hts
    have hterm : ∀ j : Fin N,
        ∫ x : Eucl N, u x * fderiv ℝ (fun y => φ y j) x (stdBasis N j) =
          if j = 0 then -∫ x : Eucl N, f' (x 0) * φ x 0 else 0 := fun j => by
      let ψ : Eucl N → ℝ := fun y => φ y j
      have hψ_cd : ContDiff ℝ 1 ψ := cd_coord hc j
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact hcs.isCompact
          (Subset.trans subset_closure (closure_minimal
            (fun x hx => subset_tsupport φ fun h0 => hx (by simp [ψ, h0]))
            (isClosed_tsupport φ)))
      have hiL : Integrable (fun x : Eucl N => u x * fderiv ℝ ψ x (stdBasis N j)) volume := by
        have hcont : Continuous (fun x => u x * fderiv ℝ ψ x (stdBasis N j)) :=
          hu_cont.mul ((hψ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        refine hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_)
        by_contra hn
        have h0 : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_compl_iff.mpr hcs.isCompact.isClosed).mem_nhds hn] with y hy
          exact Function.notMem_support.mp fun hs => hy
            (subset_tsupport φ fun hφ0 => hs (by simp [ψ, hφ0]))
        exact hx (by dsimp only; rw [h0.fderiv_eq]; simp)
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
      have hmp_e : MeasurePreserving e (volume.prod volume) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
      have hmp_lp : MeasurePreserving (toE ((m + 1))) volume volume :=
        (PiLp.volume_preserving_toLp (Fin (m + 1)))
      let L : ℝ × (Fin m → ℝ) → Eucl N :=
        fun p => (toE ((m + 1))) (e p)
      have hmp : MeasurePreserving L (volume.prod volume) volume := hmp_lp.comp hmp_e
      have hline_cd : ∀ z : Fin m → ℝ, ContDiff ℝ 1 (fun t : ℝ => ψ (L (t, z))) := fun z =>
        hψ_cd.comp ((EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp
          (contDiff_pi.mpr fun i => by
            by_cases hij : i = j
            · subst hij
              have hfn : (fun t : ℝ => e (t, z) i) = id := by ext t; simp [e]
              rw [hfn]; exact contDiff_id
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
              have hfn : (fun t : ℝ => e (t, z) (j.succAbove k)) = fun _ => z k := by
                ext t; simp [e]
              rw [hfn]; exact contDiff_const))
      have hline_cs : ∀ z : Fin m → ℝ, HasCompactSupport (fun t : ℝ => ψ (L (t, z))) := fun z => by
        obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl N)).mp
          hcs.isCompact.isBounded
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall 0 B) fun t ht => ?_
        rw [mem_closedBall, Real.dist_eq, sub_zero]
        have hmem : L (t, z) ∈ closedBall (0 : Eucl N) B :=
          hB (subset_tsupport φ fun h0 => ht (by simp [ψ, h0]))
        rw [mem_closedBall, dist_zero_right] at hmem
        exact le_trans (by simpa [L, e] using PiLp.norm_apply_le (L (t, z)) j) hmem
      have hline_d : ∀ (t : ℝ) (z : Fin m → ℝ),
          deriv (fun r => ψ (L (r, z))) t = fderiv ℝ ψ (L (t, z)) (stdBasis N j) := fun t z => by
        have h1 : HasDerivAt (fun r : ℝ => L (r, z)) (stdBasis N j) t := by
          have hp : HasDerivAt (fun r : ℝ => e (r, z)) (Pi.single j (1 : ℝ)) t :=
            hasDerivAt_pi.mpr fun i => by
              by_cases hij : i = j
              · subst hij; simpa [e] using hasDerivAt_id' t
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
                simpa [e, Pi.single_apply, Fin.succAbove_ne] using hasDerivAt_const t (z k)
          exact ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.hasFDerivAt
            ).comp_hasDerivAt t hp
        exact ((hψ_cd.differentiable one_ne_zero (L (t, z))).hasFDerivAt.comp_hasDerivAt t h1).deriv
      have hL_emb : MeasurableEmbedding L :=
        (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph.measurableEmbedding.comp
          e.measurableEmbedding
      have hiLp : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          u (L p) * fderiv ℝ ψ (L p) (stdBasis N j)) (volume.prod volume) :=
        (hmp.integrable_comp hiL.aestronglyMeasurable).mpr hiL
      rw [← hmp.integral_comp hL_emb (fun x => u x * fderiv ℝ ψ x (stdBasis N j)),
        integral_prod_symm _ hiLp]
      by_cases hj0 : j = 0
      · subst hj0; rw [if_pos rfl]
        have hslice : ∀ z : Fin m → ℝ,
            ∫ t : ℝ, u (L (t, z)) * fderiv ℝ ψ (L (t, z)) (stdBasis N 0) =
              -∫ t : ℝ, f' (L (t, z) 0) * φ (L (t, z)) 0 := fun z => by
          have hl0 : ∀ t : ℝ, L (t, z) 0 = t := fun t => by simp [L, e]
          simp_rw [← hline_d, u, hl0]
          exact hibp_1d _ (hline_cd z) (hline_cs z)
        simp_rw [hslice, integral_neg]; congr 1
        have hiR : Integrable (fun x : Eucl N => f' (x 0) * φ x 0) volume := by
          refine (((cd_coord hc 0).continuous.integrable_of_hasCompactSupport
            hψ_cs).norm.const_mul M).mono'
            (hf'x_meas.aestronglyMeasurable.mul (cd_coord hc 0).continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              change |f' (x 0) * φ x 0| ≤ _; rw [abs_mul]; simp only [Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hf'_bdd (x 0)) (abs_nonneg _))
        have hcmp := hmp.integral_comp hL_emb (fun x : Eucl N => f' (x 0) * φ x 0)
        have hiRp : Integrable (fun p : ℝ × (Fin m → ℝ) => f' (L p 0) * φ (L p) 0)
            (volume.prod volume) := (hmp.integrable_comp hiR.aestronglyMeasurable).mpr hiR
        rw [← hcmp, integral_prod_symm _ hiRp]
      · rw [if_neg hj0]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hj0)
        have hconst : ∀ t : ℝ, u (L (t, z)) = f (z k) := fun t => by
          change f ((L (t, z)) 0) = f (z k); rw [← hk]; simp [L, e]
        simp_rw [hconst, ← hline_d, integral_const_mul]
        have hcs_z := hline_cs z
        obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
          hcs_z.isCompact.isBounded
        let A : ℝ := max B 0 + 1
        have hvan : ∀ t : ℝ, A ≤ |t| → ψ (L (t, z)) = 0 := fun t ht =>
          Function.notMem_support.mp fun hs => by
            have := hB (subset_tsupport _ hs)
            rw [mem_closedBall, Real.dist_eq, sub_zero] at this; linarith [le_max_left B 0]
        have heq_i : ∫ t : ℝ, deriv (fun r => ψ (L (r, z))) t =
            ∫ t in (-A)..A, deriv (fun r => ψ (L (r, z))) t := by
          rw [intervalIntegral.integral_of_le (by linarith [le_max_right B 0]),
            ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          by_cases ht : t ∈ Ioc (-A) A
          · rw [indicator_of_mem ht]
          · rw [indicator_of_notMem ht]
            have h0 : (fun r => ψ (L (r, z))) =ᶠ[𝓝 t] 0 := by
              filter_upwards [(isOpen_compl_iff.mpr hcs_z.isCompact.isClosed).mem_nhds fun hs => by
                have := hB hs; rw [mem_closedBall, Real.dist_eq, sub_zero] at this
                rw [mem_Ioc, not_and_or] at ht
                rcases ht with h1 | h2 <;> linarith [abs_le.mp this, le_max_left B 0]] with r hr
              exact Function.notMem_support.mp fun hrs => hr (subset_tsupport _ hrs)
            rw [h0.deriv_eq]; exact deriv_const t (0 : ℝ)
        rw [heq_i, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => ((hline_cd z).differentiable one_ne_zero t).hasDerivAt)
          (((hline_cd z).continuous_deriv le_rfl).intervalIntegrable (-A) A),
          hvan A (by rw [abs_of_pos (by linarith [le_max_right B 0])]),
          hvan (-A) (by rw [abs_of_neg (by linarith [le_max_right B 0]), neg_neg]),
          sub_self, mul_zero]; rfl
    have hfull_L : ∫ x in Ω, u x * divergence N φ x = ∫ x : Eucl N, u x * divergence N φ x := by
      rw [← integral_indicator hΩ_open.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have : divergence N φ x = 0 := Function.notMem_support.mp fun hs =>
          hx (hts (tsupport_divergence_subset (subset_tsupport _ hs)))
        dsimp only; rw [this, mul_zero]
    have hfull_R : ∫ x in Ω, f' (x 0) * φ x 0 = ∫ x : Eucl N, f' (x 0) * φ x 0 := by
      rw [← integral_indicator hΩ_open.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have : φ x = 0 := Function.notMem_support.mp fun hs => hx (hts (subset_tsupport _ hs))
        simp [this]
    rw [hfull_L, hfull_R]
    unfold divergence; simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => by
      have hcont : Continuous (fun x => u x * fderiv ℝ (fun y => φ y j) x (stdBasis N j)) :=
        hu_cont.mul (((cd_coord hc j).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_)
      by_contra hn
      have h0 : (fun y => φ y j) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_compl_iff.mpr hcs.isCompact.isClosed).mem_nhds hn] with y hy
        exact Function.notMem_support.mp fun hs => hy (subset_tsupport φ fun hφ0 =>
          hs (by simp [hφ0]))
      exact hx (by dsimp only; rw [h0.fderiv_eq]; simp)]
    simp_rw [hterm]; simp
  have htv_ub : ∀ r ∈ tvGradSet N Ω u, r ≤ ∫ x in Ω, |f' (x 0)| := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [hpair φ hφ.1 hφ.2.1 hφ.2.2.1, ← integral_neg]
    refine setIntegral_mono_on
      (by obtain ⟨B, hB⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
          exact ((hf'x_int.norm.mul_const (max B 0)).mono'
            (hf'x_meas.aestronglyMeasurable.mul
              (cd_coord hφ.1 0).continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              change |f' (x 0) * φ x 0| ≤ _; rw [abs_mul]; simp only [Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left
                (le_trans (PiLp.norm_apply_le (φ x) 0) (le_trans (hB x) (le_max_left B 0)))
                (abs_nonneg _))).neg)
      hf'x_int.abs hΩ_open.measurableSet fun x hx =>
        le_trans (neg_le_abs _) (by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (le_trans (PiLp.norm_apply_le (φ x) 0) (hφ.2.2.2 x hx)))
  have hbdd : BddAbove (tvGradSet N Ω u) := ⟨∫ x in Ω, |f' (x 0)|, htv_ub⟩
  have htv_le : tvGrad N Ω u ≤ ∫ x in Ω, |f' (x 0)| :=
    csSup_le ⟨0, zero_tv N Ω u⟩ htv_ub
  have hsub_le : tvGradSub N Ω u (fun _ => stdBasis N 0) ≤ ∫ x in Ω, |f' (x 0) - 1| := by
    refine csSup_le ⟨0, zero_tvSub N Ω u _⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hi1 := intOn_mul_div hu_int hφ.1 hφ.2.1
    have hi2 := intOn_inner ((continuous_const (y :=
      stdBasis N 0)).locallyIntegrable.locallyIntegrableOn _)
      hφ.1 hφ.2.1 hφ.2.2.1
    rw [integral_add hi1 hi2, hpair φ hφ.1 hφ.2.1 hφ.2.2.1]
    have hinner0 : ∀ x : Eucl N, inner ℝ (stdBasis N 0) (φ x) = φ x 0 := fun x => by
      simp [PiLp.inner_apply, stdBasis, PiLp.single_apply]
    simp_rw [hinner0]
    have hi3 : IntegrableOn (fun x : Eucl N => f' (x 0) * φ x 0) Ω volume := by
      obtain ⟨B, hB⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
      exact (hf'x_int.norm.mul_const (max B 0)).mono'
        (hf'x_meas.aestronglyMeasurable.mul
          (cd_coord hφ.1 0).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]; simp only [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (le_trans (PiLp.norm_apply_le (φ x) 0) (le_trans (hB x) (le_max_left B 0)))
            (abs_nonneg _))
    have hi2' : IntegrableOn (fun x : Eucl N => φ x 0) Ω volume :=
      hi2.congr_fun (fun x _ => hinner0 x) hΩ_open.measurableSet
    have hcomb : -(∫ x in Ω, f' (x 0) * φ x 0) + (∫ x in Ω, φ x 0) =
        ∫ x in Ω, -(f' (x 0) - 1) * φ x 0 := by
      rw [← integral_neg, ← integral_add (f := fun x : Eucl N => -(f' (x 0) * φ x 0))
        (g := fun x : Eucl N => φ x 0) hi3.neg hi2']
      exact setIntegral_congr_fun hΩ_open.measurableSet fun x _ => by ring
    rw [hcomb]
    exact setIntegral_mono_on (by
        exact IntegrableOn.congr_fun (hi3.neg.add hi2')
          (fun x _ => by dsimp only [Pi.add_apply, Pi.neg_apply]; ring) hΩ_open.measurableSet)
      hf'1_int.abs hΩ_open.measurableSet fun x hx =>
        le_trans (le_abs_self _) (by
          rw [abs_mul, abs_neg]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (le_trans (PiLp.norm_apply_le (φ x) 0) (hφ.2.2.2 x hx)))
  have htwo_lb : ∀ (s₁ s₂ : Set (Eucl N)), IsOpen s₁ → IsOpen s₂ →
      s₁ ⊆ Ω → s₂ ⊆ Ω → Disjoint s₁ s₂ →
      (∀ x ∈ s₁, 0 ≤ f' (x 0)) → (∀ x ∈ s₂, f' (x 0) ≤ 0) →
      (∫ x in s₁, f' (x 0)) + (∫ x in s₂, (-f' (x 0))) ≤ tvGrad N Ω u := by
    intro s₁ s₂ hs₁ hs₂ hs₁Ω hs₂Ω hdisj hp₁ hp₂
    suffices hK : ∀ (K₁ K₂ : Set (Eucl N)), IsCompact K₁ → IsCompact K₂ →
        K₁ ⊆ s₁ → K₂ ⊆ s₂ →
        (∫ x in K₁, f' (x 0)) + (∫ x in K₂, (-f' (x 0))) ≤ tvGrad N Ω u by
      by_contra hlt
      let δ := ((∫ x in s₁, f' (x 0)) + (∫ x in s₂, (-f' (x 0))) - tvGrad N Ω u) / 3
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hexK : ∀ (s : Set (Eucl N)) (g : Eucl N → ℝ), IsOpen s → s ⊆ Ω →
          (∀ x ∈ s, 0 ≤ g x) → (∀ x, |g x| ≤ M) → Measurable g →
          ∃ K : Set (Eucl N), IsCompact K ∧ K ⊆ s ∧ (∫ x in s, g x) - δ ≤ ∫ x in K, g x := by
        intro s g hs hsΩ hgn hgb hgm
        have hsf : volume s ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hsΩ)
        let ε := δ / (M + 1)
        have hε : 0 < ε := by positivity
        rcases le_or_gt (volume.real s) ε with hle | hgt
        · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
          have : ∫ x in s, g x ≤ M * volume.real s := by
            calc ∫ x in s, g x ≤ ∫ _ in s, M := setIntegral_mono_on
                  ((integrableOn_const (C := M) (hs := hsf)).mono' hgm.aestronglyMeasurable
                    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgb x))
                  (integrableOn_const (hs := hsf)) hs.measurableSet fun x _ =>
                    le_trans (le_abs_self _) (hgb x)
              _ = M * volume.real s := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          have h1 : M * volume.real s ≤ M * ε := mul_le_mul_of_nonneg_left hle hM0
          have h2 : M * ε ≤ δ := by
            dsimp only [ε]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
          simp only [setIntegral_empty]; linarith
        · have hlt_e : ENNReal.ofReal (volume.real s - ε) < volume s := by
            have hv : volume.real s = (volume s).toReal := rfl
            rw [← ENNReal.ofReal_toReal hsf, ← hv]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
          obtain ⟨K, hKs, hKc, hKl⟩ := hs.exists_lt_isCompact hlt_e
          refine ⟨K, hKc, hKs, ?_⟩
          have hgi : IntegrableOn g s volume :=
            (integrableOn_const (C := M) (hs := hsf)).mono' hgm.aestronglyMeasurable
              (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgb x)
          have hsp : ∫ x in s, g x = (∫ x in K, g x) + ∫ x in s \ K, g x := by
            rw [← setIntegral_union disjoint_sdiff_self_right
              (hs.measurableSet.diff hKc.measurableSet) (hgi.mono_set hKs)
              (hgi.mono_set sdiff_subset), union_sdiff_cancel hKs]
          have hrem : ∫ x in s \ K, g x ≤ δ := by
            have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top hsf (measure_mono hKs)
            have hvK : volume.real s - ε ≤ volume.real K := by
              have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hKf).mpr hKl.le
              rwa [ENNReal.toReal_ofReal (by linarith)] at this
            have hvd : volume.real (s \ K) ≤ ε := by
              have : volume.real (s \ K) = volume.real s - volume.real K :=
                Measure.real_def _ _ ▸ by
                  simp [Measure.real, measure_sdiff hKs hKc.nullMeasurableSet hKf,
                    ENNReal.toReal_sub_of_le (measure_mono hKs) hsf]
              linarith
            calc ∫ x in s \ K, g x ≤ ∫ _ in s \ K, M := setIntegral_mono_on
                  (hgi.mono_set sdiff_subset)
                  (integrableOn_const (hs := ne_top_of_le_ne_top hsf (measure_mono sdiff_subset)))
                  (hs.measurableSet.diff hKc.measurableSet) fun x _ =>
                    le_trans (le_abs_self _) (hgb x)
              _ = M * volume.real (s \ K) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ M * ε := mul_le_mul_of_nonneg_left hvd hM0
              _ ≤ δ := by dsimp only [ε]; rw [← mul_div_assoc,
                div_le_iff₀ (by positivity)]; linarith
          linarith
      obtain ⟨K₁, hK₁c, hK₁s, hK₁b⟩ := hexK s₁ (fun x => f' (x 0)) hs₁ hs₁Ω hp₁
        (fun x => hf'_bdd (x 0)) hf'x_meas
      obtain ⟨K₂, hK₂c, hK₂s, hK₂b⟩ := hexK s₂ (fun x => -f' (x 0)) hs₂ hs₂Ω
        (fun x hx => neg_nonneg.mpr (hp₂ x hx)) (fun x => by rw [abs_neg]; exact hf'_bdd (x 0))
        hf'x_meas.neg
      have h12 := hK K₁ K₂ hK₁c hK₂c hK₁s hK₂s
      have hn1 : ∫ x : Eucl N in s₂, -f' (x 0) = -(∫ x : Eucl N in s₂, f' (x 0)) :=
        integral_neg _
      have hn2 : ∫ x : Eucl N in K₂, -f' (x 0) = -(∫ x : Eucl N in K₂, f' (x 0)) :=
        integral_neg _
      have hK₂b' : -(∫ x : Eucl N in s₂, f' (x 0)) - δ ≤ -(∫ x : Eucl N in K₂, f' (x 0)) := by
        simpa only [hn1, hn2] using hK₂b
      have h12' : (∫ x : Eucl N in K₁, f' (x 0)) + -(∫ x : Eucl N in K₂, f' (x 0)) ≤
          tvGrad N Ω u := by simpa only [hn2] using h12
      have hsum : (∫ x : Eucl N in s₁, f' (x 0)) - (∫ x : Eucl N in s₂, f' (x 0)) - 2 * δ ≤
          (∫ x : Eucl N in K₁, f' (x 0)) + -(∫ x : Eucl N in K₂, f' (x 0)) :=
        by linarith [hK₁b, hK₂b']
      have hle := le_trans hsum h12'; dsimp only [δ] at hδ hle; linarith [hn1]
    intro K₁ K₂ hK₁c hK₂c hK₁s hK₂s
    obtain ⟨ζ₁, hζ₁_cd, hζ₁_cs, hζ₁_ts, hζ₁01, hζ₁K⟩ :=
      exists_cutoff hs₁ hK₁c hK₁s
    obtain ⟨ζ₂, hζ₂_cd, hζ₂_cs, hζ₂_ts, hζ₂01, hζ₂K⟩ :=
      exists_cutoff hs₂ hK₂c hK₂s
    have hζ₁0 : ∀ x, 0 ≤ ζ₁ x := fun x => (hζ₁01 x).1
    have hζ₁1 : ∀ x, ζ₁ x ≤ 1 := fun x => (hζ₁01 x).2
    have hζ₂0 : ∀ x, 0 ≤ ζ₂ x := fun x => (hζ₂01 x).1
    have hζ₂1 : ∀ x, ζ₂ x ≤ 1 := fun x => (hζ₂01 x).2
    have hdisj_z : ∀ x : Eucl N, ζ₁ x = 0 ∨ ζ₂ x = 0 := fun x => by
      by_contra h; rcases not_or.mp h with ⟨h1, h2⟩
      exact Set.disjoint_left.mp hdisj (hζ₁_ts (subset_tsupport ζ₁ h1))
        (hζ₂_ts (subset_tsupport ζ₂ h2))
    let φ : Eucl N → Eucl N := fun x => (ζ₂ x - ζ₁ x) • stdBasis N 0
    have hφ_adm : IsAdmissibleTest N Ω φ :=
      ⟨(((hζ₂_cd.sub hζ₁_cd).of_le le_top₁).smul contDiff_const),
        (hζ₂_cs.sub hζ₁_cs).smul_right,
        Subset.trans (closure_minimal
          (fun x hx => by
            have : ζ₂ x ≠ 0 ∨ ζ₁ x ≠ 0 := by
              by_contra h; rcases not_or.mp h with ⟨ha, hb⟩
              exact hx (by dsimp only [φ]; rw [not_not.mp ha, not_not.mp hb, sub_self, zero_smul])
            exact this.elim (fun h => Or.inl (subset_tsupport ζ₂ h))
              (fun h => Or.inr (subset_tsupport ζ₁ h)))
          ((isClosed_tsupport ζ₂).union (isClosed_tsupport ζ₁)))
          (union_subset (Subset.trans hζ₂_ts hs₂Ω) (Subset.trans hζ₁_ts hs₁Ω)),
        fun x _ => by
          rw [norm_smul, stdBasis, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
          rcases hdisj_z x with h1 | h2
          · rw [h1, sub_zero, abs_of_nonneg (hζ₂0 x)]; exact hζ₂1 x
          · rw [h2, zero_sub, abs_neg, abs_of_nonneg (hζ₁0 x)]; exact hζ₁1 x⟩
    have hle := le_csSup hbdd ⟨φ, hφ_adm, rfl⟩
    rw [hpair φ hφ_adm.1 hφ_adm.2.1 hφ_adm.2.2.1] at hle
    have hφ0 : ∀ x, -(f' (x 0) * φ x 0) = f' (x 0) * ζ₁ x + (-f' (x 0)) * ζ₂ x := fun x => by
      have : φ x 0 = ζ₂ x - ζ₁ x := by simp [φ, stdBasis]
      rw [this]; ring
    rw [← integral_neg, setIntegral_congr_fun hΩ_open.measurableSet fun x _ => hφ0 x,
      integral_add (by
        refine (hf'x_int.norm).mono'
          (hf'x_meas.aestronglyMeasurable.mul hζ₁_cd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ₁0 x), Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (hζ₁1 x)))
      (by
        refine (hf'x_int.norm).mono'
          (hf'x_meas.neg.aestronglyMeasurable.mul hζ₂_cd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hζ₂0 x), Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (hζ₂1 x)))] at hle
    have h1 : ∫ x in K₁, f' (x 0) ≤ ∫ x in Ω, f' (x 0) * ζ₁ x := by
      have hK_eq : ∫ x in K₁, f' (x 0) = ∫ x in K₁, f' (x 0) * ζ₁ x :=
        setIntegral_congr_fun hK₁c.measurableSet fun x hx => by rw [hζ₁K x hx, mul_one]
      rw [hK_eq]
      refine setIntegral_mono_set (hf'x_int.norm.mono'
        (hf'x_meas.aestronglyMeasurable.mul hζ₁_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ₁0 x), Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hζ₁1 x)))
        (Eventually.of_forall fun x => by
          by_cases hx : ζ₁ x = 0
          · dsimp only; rw [hx, mul_zero]; exact le_rfl
          · exact mul_nonneg (hp₁ x (hζ₁_ts (subset_tsupport ζ₁ hx))) (hζ₁0 x))
        (Subset.trans hK₁s hs₁Ω).eventuallyLE
    have h2 : ∫ x in K₂, (-f' (x 0)) ≤ ∫ x in Ω, (-f' (x 0)) * ζ₂ x := by
      have hK_eq : ∫ x in K₂, (-f' (x 0)) = ∫ x in K₂, (-f' (x 0)) * ζ₂ x :=
        setIntegral_congr_fun hK₂c.measurableSet fun x hx => by rw [hζ₂K x hx, mul_one]
      rw [hK_eq]
      refine setIntegral_mono_set (hf'x_int.norm.mono'
        (hf'x_meas.neg.aestronglyMeasurable.mul hζ₂_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hζ₂0 x), Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hζ₂1 x)))
        (Eventually.of_forall fun x => by
          by_cases hx : ζ₂ x = 0
          · dsimp only; rw [hx, mul_zero]; exact le_rfl
          · exact mul_nonneg (neg_nonneg.mpr (hp₂ x (hζ₂_ts (subset_tsupport ζ₂ hx)))) (hζ₂0 x))
        (Subset.trans hK₂s hs₂Ω).eventuallyLE
    rw [integral_neg] at h2 ⊢
    change _ ≤ tvGrad N Ω u at hle
    linarith
  refine ⟨⟨hu_int, hbdd⟩, htv_le, hsub_le, fun s hs hsΩ hp => ?_, htwo_lb⟩
  simpa using htwo_lb s ∅ hs isOpen_empty hsΩ (empty_subset _) disjoint_bot_right hp
    (fun _ h => h.elim)

/-- One-period asymmetric sawtooth `g_ε(t)` on `ℝ` (`0 < ε < 1`): `1`-periodic, `g_ε(t) = t` on
`[0, 1 - ε]` and `g_ε(t) = (1 - ε) * (1 - t) / ε` on `[1 - ε, 1]`, with derivative `+1` on
`(0, 1 - ε)` and `-(1 - ε) / ε` on `(1 - ε, 1)`. -/
noncomputable def sawUnit (ε t : ℝ) : ℝ :=
  let s := Int.fract t
  if s ≤ 1 - ε then s else (1 - ε) * (1 - s) / ε

noncomputable def sawDeriv (ε t : ℝ) : ℝ :=
  if Int.fract t < 1 - ε then 1 else -(1 - ε) / ε

private lemma sawtoothUnit_props {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Continuous (sawUnit ε) ∧
      (∀ t : ℝ, 0 ≤ sawUnit ε t ∧ sawUnit ε t ≤ 1) ∧
      Measurable (sawDeriv ε) ∧
      (∀ t : ℝ, |sawDeriv ε t| ≤ 1 / ε) ∧
      (∀ a b : ℝ, a ≤ b → ∫ t in a..b, sawDeriv ε t =
        sawUnit ε b - sawUnit ε a) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let q : ℝ → ℝ := fun s => if s ≤ 1 - ε then s else (1 - ε) * (1 - s) / ε
  have hq_cont : Continuous q := Continuous.if_le continuous_id
    ((continuous_const.mul (continuous_const.sub continuous_id)).div_const ε)
    continuous_id continuous_const fun s hs => by
      rw [hs]; field_simp [hε0.ne']; ring
  have hq0 : q 0 = 0 := by simp [q, h1ε.le]
  have hq1 : q 1 = 0 := by simp [q, show ¬(1 ≤ 1 - ε) by linarith]
  have hper : ∀ t : ℝ, sawUnit ε (t + 1) = sawUnit ε t := fun t => by
    simp [sawUnit, Int.fract_add_one]
  have hcont : Continuous (sawUnit ε) := by
    rw [continuous_iff_continuousAt]; intro t₀
    by_cases hint : (Int.floor t₀ : ℝ) = t₀
    · have hR : ContinuousWithinAt (sawUnit ε) (Ici t₀) t₀ := by
        have h1 : ContinuousWithinAt (fun t : ℝ => q (t - t₀)) (Ici t₀) t₀ :=
          (hq_cont.comp (continuous_id.sub continuous_const)).continuousWithinAt
        refine h1.congr_of_eventuallyEq ?_ (by simp [sawUnit, q, Int.fract, hint])
        filter_upwards [Ico_mem_nhdsGE (show t₀ < t₀ + 1 by linarith)] with t ht
        have hfl : Int.floor t = Int.floor t₀ :=
          Int.floor_eq_iff.mpr ⟨by rw [hint]; exact ht.1, by rw [hint]; linarith [ht.2]⟩
        simp [sawUnit, q, Int.fract, hfl, hint]
      have hL : ContinuousWithinAt (sawUnit ε) (Iic t₀) t₀ := by
        have hlt_ev : Ioc (t₀ - 1) t₀ ∈ 𝓝[<] t₀ :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith)) Ioo_subset_Ioc_self
        have hL' : Tendsto (sawUnit ε) (𝓝[<] t₀) (𝓝 (sawUnit ε t₀)) := by
          have heq : sawUnit ε =ᶠ[𝓝[<] t₀] fun t => q (t - t₀ + 1) := by
            filter_upwards [Ioo_mem_nhdsLT (show t₀ - 1 < t₀ by linarith)] with t ht
            have hfl : Int.floor t = Int.floor t₀ - 1 :=
              Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
            change q (Int.fract t) = q (t - t₀ + 1)
            congr 1; simp [Int.fract, hfl, hint]; ring
          have hlim : Tendsto (fun t => q (t - t₀ + 1)) (𝓝[<] t₀) (𝓝 (q 1)) := by
            have hc : Continuous (fun t : ℝ => q (t - t₀ + 1)) :=
              hq_cont.comp ((continuous_id.sub continuous_const).add continuous_const)
            have h0 := (hc.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Iio t₀))
            simpa only [sub_self, zero_add] using h0
          have ht0_val : sawUnit ε t₀ = q 1 := by
            rw [hq1]; change q (Int.fract t₀) = 0; simp [Int.fract, hint, hq0]
          rw [ht0_val]; exact hlim.congr' heq.symm
        have hsup : 𝓝[≤] t₀ = 𝓝[<] t₀ ⊔ pure t₀ := by
          rw [← Iio_union_right, nhdsWithin_union, nhdsWithin_singleton]
        rw [ContinuousWithinAt, hsup, tendsto_sup]
        exact ⟨hL', tendsto_pure_nhds _ _⟩
      exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩
    · have hlo : (Int.floor t₀ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) hint
      have hhi : t₀ < (Int.floor t₀ : ℝ) + 1 := Int.lt_floor_add_one t₀
      have heq : sawUnit ε =ᶠ[𝓝 t₀] fun t => q (t - Int.floor t₀) := by
        filter_upwards [Ioo_mem_nhds hlo hhi] with t ht
        have hfl : Int.floor t = Int.floor t₀ := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
        change q (Int.fract t) = _; simp [Int.fract, hfl]
      exact ((hq_cont.comp (continuous_id.sub continuous_const)).continuousAt).congr heq.symm
  have hbdd : ∀ t : ℝ, 0 ≤ sawUnit ε t ∧ sawUnit ε t ≤ 1 := fun t => by
    have hf0 : 0 ≤ Int.fract t := Int.fract_nonneg t
    have hf1 : Int.fract t < 1 := Int.fract_lt_one t
    dsimp only [sawUnit]
    by_cases h : Int.fract t ≤ 1 - ε
    · rw [if_pos h]; exact ⟨hf0, by linarith⟩
    · rw [if_neg h]; refine ⟨div_nonneg (by nlinarith) hε0.le, (div_le_one hε0).mpr ?_⟩
      have : 1 - Int.fract t ≤ ε := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 by linarith) (by linarith))
        (by linarith)
  have hmfl : Measurable (Int.floor : ℝ → ℤ) := fun s _ => by
    have : Int.floor ⁻¹' s = ⋃ k ∈ s, Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext t; simp only [mem_preimage, mem_iUnion, mem_Ico]
      exact ⟨fun h => ⟨Int.floor t, h, Int.floor_le t, Int.lt_floor_add_one t⟩,
        fun ⟨k, hk, h1, h2⟩ => (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm ▸ hk⟩
    rw [this]; exact MeasurableSet.biUnion (to_countable s) fun _ _ => measurableSet_Ico
  have hmf : Measurable (Int.fract : ℝ → ℝ) :=
    measurable_id.sub (measurable_from_top.comp hmfl)
  have hmeas : Measurable (sawDeriv ε) :=
    Measurable.ite (measurableSet_lt hmf measurable_const)
      measurable_const measurable_const
  have hdbdd : ∀ t : ℝ, |sawDeriv ε t| ≤ 1 / ε := fun t => by
    dsimp only [sawDeriv]
    by_cases h : Int.fract t < 1 - ε
    · rw [if_pos h, abs_one, le_div_iff₀ hε0]; linarith
    · rw [if_neg h, abs_div, abs_neg, abs_of_pos h1ε, abs_of_pos hε0]
      exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have hunit_ftc : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, sawDeriv ε t = sawUnit ε x := by
    have h01 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..s, sawDeriv ε t = q s := by
      intro s hs
      by_cases hle : s ≤ 1 - ε
      · have hcg : ∫ t in (0 : ℝ)..s, sawDeriv ε t = ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
          rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
          refine setIntegral_congr_ae measurableSet_Ioc (by
            have hne : ∀ᵐ t ∂volume, t ≠ s := by rw [ae_iff]; simp
            filter_upwards [hne] with t hne' ht
            have hlt : t < 1 - ε := lt_of_lt_of_le (lt_of_le_of_ne ht.2 hne') hle
            have hfr : Int.fract t = t := Int.fract_eq_iff.mpr ⟨ht.1.le, by linarith, 0, by simp⟩
            simp [sawDeriv, hfr, hlt])
        rw [hcg, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
        simp [q, hle]
      · have hgt : 1 - ε < s := not_le.mp hle
        have hii : ∀ a b, IntervalIntegrable (sawDeriv ε) volume a b := fun a b =>
          intervalIntegrable_iff.mpr ((integrableOn_const (C := 1 / ε) (hs :=
            measure_Ioc_lt_top.ne)).mono' hmeas.aestronglyMeasurable
            (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hdbdd t))
        rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (1 - ε)) (hii (1 - ε) s)]
        have hp1 : ∫ t in (0 : ℝ)..(1 - ε), sawDeriv ε t = 1 - ε := by
          rw [intervalIntegral.integral_of_le h1ε.le]
          have hcg : ∫ t in Ioc 0 (1 - ε), sawDeriv ε t =
              ∫ _ in Ioc 0 (1 - ε), (1 : ℝ) :=
            setIntegral_congr_ae measurableSet_Ioc (by
              have hne : ∀ᵐ t ∂volume, t ≠ 1 - ε := by rw [ae_iff]; simp
              filter_upwards [hne] with t hne' ht
              have hlt : t < 1 - ε := lt_of_le_of_ne ht.2 hne'
              have hfr : Int.fract t = t :=
                Int.fract_eq_iff.mpr ⟨ht.1.le, by linarith, 0, by simp⟩
              simp [sawDeriv, hfr, hlt])
          rw [hcg, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
            sub_zero, max_eq_left h1ε.le]
        have hp2 : ∫ t in (1 - ε)..s, sawDeriv ε t =
            (-(1 - ε) / ε) * (s - (1 - ε)) := by
          rw [intervalIntegral.integral_of_le hgt.le]
          have hcg : ∫ t in Ioc (1 - ε) s, sawDeriv ε t =
              ∫ _ in Ioc (1 - ε) s, (-(1 - ε) / ε) :=
            setIntegral_congr_ae measurableSet_Ioc (by
              have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
              filter_upwards [hne] with t hne' ht
              have hlt1 : t < 1 := lt_of_le_of_ne (le_trans ht.2 hs.2) hne'
              have hfr : Int.fract t = t :=
                Int.fract_eq_iff.mpr ⟨by linarith [ht.1], hlt1, 0, by simp⟩
              simp [sawDeriv, hfr, not_lt.mpr ht.1.le])
          rw [hcg, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc,
            max_eq_left (sub_nonneg.mpr hgt.le), mul_comm]
        rw [hp1, hp2]; dsimp only [q]; rw [if_neg hle]; field_simp [hε0.ne']; ring
    have hd_per : Function.Periodic (sawDeriv ε) 1 := fun t => by
      simp [sawDeriv, Int.fract_add_one]
    have hfull : ∫ t in (0 : ℝ)..1, sawDeriv ε t = 0 := by
      rw [h01 1 ⟨zero_le_one, le_rfl⟩, hq1]
    have hii : ∀ a b, IntervalIntegrable (sawDeriv ε) volume a b := fun a b =>
      intervalIntegrable_iff.mpr ((integrableOn_const (C := 1 / ε) (hs :=
        measure_Ioc_lt_top.ne)).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hdbdd t))
    intro x
    let k : ℤ := Int.floor x
    have hk_int : ∫ t in (0 : ℝ)..(k : ℝ), sawDeriv ε t = 0 := by
      have hstep : ∀ n : ℤ, ∫ t in (0 : ℝ)..(n : ℝ), sawDeriv ε t = 0 := fun n => by
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih =>
            have hih : ∫ t in (0 : ℝ)..(m : ℝ), sawDeriv ε t = 0 := by simpa using ih
            have h2 : ∫ t in (m : ℝ)..((m : ℝ) + 1), sawDeriv ε t = 0 := by
              have hc := intervalIntegral.integral_comp_add_right (sawDeriv ε)
                (m : ℝ) (a := (0 : ℝ)) (b := 1)
              have hp : ∀ t : ℝ, sawDeriv ε (t + (m : ℝ)) = sawDeriv ε t :=
                fun t => by
                  simp only [sawDeriv]
                  rw [show t + (m : ℝ) = t + ((m : ℤ) : ℝ) by push_cast; rfl,
                    Int.fract_add_intCast]
              simp_rw [hp, zero_add, add_comm (1 : ℝ) (m : ℝ)] at hc
              exact hc.symm.trans hfull
            push_cast
            rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 m) (hii m (m + 1)),
              hih, h2, add_zero]
        | pred m ih =>
            have hih : ∫ t in (0 : ℝ)..(-(m : ℝ)), sawDeriv ε t = 0 := by
              simpa using ih
            have h2 : ∫ t in (-(m : ℝ) - 1)..(-(m : ℝ)), sawDeriv ε t = 0 := by
              have hc := intervalIntegral.integral_comp_add_right (sawDeriv ε)
                ((-(m : ℤ) - 1 : ℤ) : ℝ) (a := (0 : ℝ)) (b := 1)
              have hp : ∀ t : ℝ, sawDeriv ε (t + ((-(m : ℤ) - 1 : ℤ) : ℝ)) =
                  sawDeriv ε t := fun t => by
                simp only [sawDeriv, Int.fract_add_intCast]
              simp_rw [hp] at hc; push_cast at hc
              rw [zero_add, show (1 : ℝ) + (-(m : ℝ) - 1) = -(m : ℝ) by ring] at hc
              exact hc.symm.trans hfull
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (hii 0 (-(m : ℝ) - 1)) (hii (-(m : ℝ) - 1) (-(m : ℝ)))
            rw [hih, h2] at h1
            have hres : ∫ t in (0 : ℝ)..(-(m : ℝ) - 1), sawDeriv ε t = 0 := by linarith
            push_cast; simpa [sub_eq_add_neg] using hres
      exact hstep k
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 k) (hii k x), hk_int, zero_add]
    have hsh : ∫ t in (k : ℝ)..x, sawDeriv ε t =
        ∫ t in (0 : ℝ)..(Int.fract x), sawDeriv ε t := by
      have := intervalIntegral.integral_comp_add_right (sawDeriv ε) (k : ℝ)
        (a := (0 : ℝ)) (b := Int.fract x)
      have hper_k : ∀ t : ℝ, sawDeriv ε (t + (k : ℝ)) = sawDeriv ε t := fun t => by
        simp [sawDeriv, Int.fract_add_intCast]
      simp_rw [hper_k] at this
      have hkx : Int.fract x + (k : ℝ) = x := Int.fract_add_floor x
      rw [zero_add, hkx] at this; exact this.symm
    rw [hsh, h01 (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩]; rfl
  refine ⟨hcont, hbdd, hmeas, hdbdd, fun a b _ => ?_⟩
  have hii : ∀ c d, IntervalIntegrable (sawDeriv ε) volume c d := fun c d =>
    intervalIntegrable_iff.mpr ((integrableOn_const (C := 1 / ε) (hs :=
      measure_Ioc_lt_top.ne)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hdbdd t))
  have := intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a b)
  rw [hunit_ftc a, hunit_ftc b] at this; linarith

private lemma vol_coord_zero {m : ℕ} (r : ℝ) :
    volume {x : Eucl (m + 1) | x 0 = r} = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hmp : MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => (toE (m + 1)) (e p))
      (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hcl : IsClosed {x : Eucl (m + 1) | x 0 = r} :=
    isClosed_eq (eproj (m + 1) 0).continuous continuous_const
  rw [← hmp.measure_preimage hcl.nullMeasurableSet,
    show (fun p : ℝ × (Fin m → ℝ) => (toE (m + 1)) (e p)) ⁻¹' {x : Eucl (m + 1) | x 0 = r} =
      ({r} : Set ℝ) ×ˢ (univ : Set (Fin m → ℝ)) by ext ⟨t, z⟩; simp [e],
    Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma sawtooth_slab_lower_bound {m : ℕ} {Ω : Set (Eucl (m + 1))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {a b C : ℝ} (hab : a ≤ b)
    (hC : C ∈ admissibleConstants (m + 1) Ω) :
    let ΩL : Set (Eucl (m + 1)) := Ω ∩ {x | x 0 < a}
    let ΩM : Set (Eucl (m + 1)) := Ω ∩ {x | a < x 0 ∧ x 0 < b}
    let ΩR : Set (Eucl (m + 1)) := Ω ∩ {x | b < x 0}
    volume.real ΩL + volume.real ΩR + 2 * volume.real ΩM ≤
      C * (volume.real ΩM + (∫ x in ΩL, (a - x 0)) + ∫ x in ΩR, (x 0 - b)) := by
  let N := m + 1
  intro ΩL ΩM ΩR
  rcases hC with ⟨hC0, hC⟩
  have hfin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hpr_c : Continuous (fun x : Eucl N => x 0) :=
    (eproj N 0).continuous
  have hL_op : IsOpen ΩL := hΩ_open.inter (isOpen_lt hpr_c continuous_const)
  have hM_op : IsOpen ΩM := hΩ_open.inter
    ((isOpen_lt continuous_const hpr_c).inter (isOpen_lt hpr_c continuous_const))
  have hR_op : IsOpen ΩR := hΩ_open.inter (isOpen_lt continuous_const hpr_c)
  have hL_fin : volume ΩL ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hM_fin : volume ΩM ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hR_fin : volume ΩR ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hhyp : ∀ r : ℝ, volume {x : Eucl N | x 0 = r} = 0 := vol_coord_zero
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl N)).mp hΩ_bdd
  have hi_capL : IntegrableOn (fun x : Eucl N => a - x 0) ΩL volume :=
    (((continuous_const.sub hpr_c).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R₀)).mono_set (Subset.trans inter_subset_left hR₀))
  have hi_capR : IntegrableOn (fun x : Eucl N => x 0 - b) ΩR volume :=
    (((hpr_c.sub continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R₀)).mono_set (Subset.trans inter_subset_left hR₀))
  have hw_ker : IsInKerSymGrad N Ω (fun _ => stdBasis N 0) := by
    exact kf_mem_ker hΩ_open.measurableSet
      (A := (0 : Matrix (Fin N) (Fin N) ℝ)) (b := stdBasis N 0)
      (by rw [Matrix.transpose_zero, neg_zero])
      (Eventually.of_forall fun x => by ext i; simp [killingField, Matrix.mulVec])
  set ILR : ℝ := (∫ x in ΩL, (a - x 0)) + ∫ x in ΩR, (x 0 - b)
  have hstep : ∀ (ε k : ℝ), 0 < ε → ε < 1 → 0 < k →
      volume.real ΩL + volume.real ΩR + 2 * (1 - ε) * volume.real ΩM ≤
        C * (volume.real ΩM + ILR + volume.real Ω / k) := by
    intro ε k hε0 hε1 hk0
    obtain ⟨hs_c, hs_b, hs_m, hs_db, hs_ftc⟩ := sawtoothUnit_props hε0 hε1
    have hpt_θ : ∀ θ : ℝ,
        volume.real ΩL + volume.real ΩR +
          (∫ x in ΩM, |sawDeriv ε (k * (x 0 - a) + θ)|) ≤
          C * ((∫ x in ΩM, |sawDeriv ε (k * (x 0 - a) + θ) - 1|) +
            ILR + volume.real Ω / k) := fun θ => by
      let f : ℝ → ℝ := fun t =>
        if t ≤ a then t - a
        else if t ≤ b then (sawUnit ε (k * (t - a) + θ) - sawUnit ε θ) / k
        else t - b + (sawUnit ε (k * (b - a) + θ) - sawUnit ε θ) / k
      let f' : ℝ → ℝ := fun t =>
        if t ≤ a then 1 else if t ≤ b then sawDeriv ε (k * (t - a) + θ) else 1
      have hf_c : Continuous f := Continuous.if_le (continuous_id.sub continuous_const)
        (Continuous.if_le
          (((hs_c.comp ((continuous_const.mul (continuous_id.sub continuous_const)).add
            continuous_const)).sub continuous_const).div_const k)
          ((continuous_id.sub continuous_const).add continuous_const)
          continuous_id continuous_const (fun t ht => by subst ht; ring))
        continuous_id continuous_const (fun t ht => by
          subst ht; rcases eq_or_lt_of_le hab with h | h
          · subst h; simp
          · rw [if_pos h.le]; simp)
      have hf'_m : Measurable f' := Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const (Measurable.ite (measurableSet_le measurable_id measurable_const)
          (hs_m.comp ((measurable_const.mul (measurable_id.sub measurable_const)).add
            measurable_const)) measurable_const)
      have hf'_b : ∀ t, |f' t| ≤ 1 / ε := fun t => by
        dsimp only [f']; split_ifs
        · rw [abs_one, one_le_div hε0]; exact hε1.le
        · exact hs_db _
        · rw [abs_one, one_le_div hε0]; exact hε1.le
      have hii : ∀ p q, IntervalIntegrable f' volume p q := fun p q =>
        intervalIntegrable_iff.mpr ((integrableOn_const (C := 1 / ε) (hs :=
          measure_Ioc_lt_top.ne)).mono' hf'_m.aestronglyMeasurable
          (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hf'_b t))
      have hf_ftc : ∀ p q, p ≤ q → ∫ t in p..q, f' t = f q - f p := by
        have h1 : ∀ p q, p ≤ q → q ≤ a → ∫ t in p..q, f' t = f q - f p := fun p q hpq hqa => by
          rw [intervalIntegral.integral_of_le hpq,
            setIntegral_congr_fun measurableSet_Ioc fun t ht => if_pos (le_trans ht.2 hqa)]
          simp [f, hqa, le_trans hpq hqa, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hpq)]
        have h2 : ∀ p q, a ≤ p → p ≤ q → q ≤ b → ∫ t in p..q, f' t = f q - f p :=
          fun p q hap hpq hqb => by
            have hcg : ∫ t in p..q, f' t =
                ∫ t in p..q, sawDeriv ε (k * (t - a) + θ) := by
              rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
              exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
                dsimp only [f']
                rw [if_neg (not_le.mpr (lt_of_le_of_lt hap ht.1)), if_pos (le_trans ht.2 hqb)]
            have c1 := intervalIntegral.integral_comp_sub_right
              (fun r => sawDeriv ε (k * r + θ)) a (a := p) (b := q)
            have c2 := intervalIntegral.integral_comp_mul_left
              (fun r => sawDeriv ε (r + θ)) hk0.ne' (a := p - a) (b := q - a)
            have c3 := intervalIntegral.integral_comp_add_right (sawDeriv ε) θ
              (a := k * (p - a)) (b := k * (q - a))
            rw [smul_eq_mul] at c2
            rw [hcg, c1, c2, c3,
              hs_ftc _ _ (by nlinarith : k * (p - a) + θ ≤ k * (q - a) + θ)]
            have hfv : ∀ r, a ≤ r → r ≤ b →
                f r = (sawUnit ε (k * (r - a) + θ) - sawUnit ε θ) / k :=
              fun r har hrb => by
                dsimp only [f]; split_ifs with g1
                · have : r = a := le_antisymm g1 har; subst this; simp
                · rfl
            rw [hfv q (le_trans hap hpq) hqb, hfv p hap (le_trans hpq hqb)]; field_simp [hk0.ne']
            ring
        have h3 : ∀ p q, b ≤ p → p ≤ q → ∫ t in p..q, f' t = f q - f p := fun p q hbp hpq => by
          have hcg : EqOn f' (fun _ => (1 : ℝ)) (Ioc p q) := fun t ht => by
            dsimp only [f']
            rw [if_neg (not_le.mpr (lt_of_le_of_lt (le_trans hab hbp) ht.1)),
              if_neg (not_le.mpr (lt_of_le_of_lt hbp ht.1))]
          rw [intervalIntegral.integral_of_le hpq,
            setIntegral_congr_fun measurableSet_Ioc hcg,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
            max_eq_left (sub_nonneg.mpr hpq)]
          have hfv : ∀ r, b ≤ r →
              f r = r - b + (sawUnit ε (k * (b - a) + θ) - sawUnit ε θ) / k :=
            fun r hbr => by
              dsimp only [f]; split_ifs with g1 g2
              · have hba : b = a := le_antisymm (le_trans hbr g1) hab
                have hra : r = a := le_antisymm g1 (hba ▸ hbr); subst hba hra; simp
              · have : r = b := le_antisymm g2 hbr; subst this; ring
              · rfl
          rw [hfv q (le_trans hbp hpq), hfv p hbp]; ring
        intro p q hpq
        rcases le_total q a with hqa | haq
        · exact h1 p q hpq hqa
        · rcases le_total p a with hpa | hap
          · rw [← intervalIntegral.integral_add_adjacent_intervals (hii p a) (hii a q),
              h1 p a hpa le_rfl]
            rcases le_total q b with hqb | hbq
            · rw [h2 a q le_rfl haq hqb]; ring
            · rw [← intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b q),
                h2 a b le_rfl hab le_rfl, h3 b q le_rfl hbq]; ring
          · rcases le_total q b with hqb | hbq
            · exact h2 p q hap hpq hqb
            · rcases le_total b p with hbp | hpb
              · exact h3 p q hbp hpq
              · rw [← intervalIntegral.integral_add_adjacent_intervals (hii p b) (hii b q),
                  h2 p b hap hpb le_rfl, h3 b q le_rfl hbq]; ring
      obtain ⟨hu_bv, _, hsub_le, _, htwo_lb⟩ :=
        oneDimLift_isBV_and_norms hΩ_open hΩ_bdd hf_c hf'_m (by positivity) hf'_b hf_ftc
      have hin := hC (fun x => f (x 0)) (fun _ => stdBasis N 0) hu_bv hw_ker
      let Upos : Set ℝ := {t | 0 < Int.fract t ∧ Int.fract t < 1 - ε}
      let Uneg : Set ℝ := {t | 1 - ε < Int.fract t ∧ Int.fract t < 1}
      have hfr_op : ∀ p q : ℝ, 0 ≤ p → q ≤ 1 →
          IsOpen {t : ℝ | p < Int.fract t ∧ Int.fract t < q} := fun p q hp hq => by
        rw [isOpen_iff_forall_mem_open]; rintro t ⟨t1, t2⟩
        let j : ℤ := Int.floor t
        refine ⟨Ioo ((j : ℝ) + p) ((j : ℝ) + q), fun r hr => ?_, isOpen_Ioo,
          ⟨by linarith [Int.fract_add_floor t], by linarith [Int.fract_add_floor t]⟩⟩
        have hfr : Int.fract r = r - j :=
          (Int.fract_eq_iff.mpr ⟨by linarith [hr.1], by linarith [hr.2], ⟨j, by ring⟩⟩)
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      let φ : Eucl N → ℝ := fun x => k * (x 0 - a) + θ
      have hφ_c : Continuous φ :=
        (continuous_const.mul (hpr_c.sub continuous_const)).add continuous_const
      let M₁ := ΩM ∩ φ ⁻¹' Upos
      let M₂ := ΩM ∩ φ ⁻¹' Uneg
      have hM₁_op : IsOpen M₁ := hM_op.inter ((hfr_op 0 (1 - ε) le_rfl (by linarith)).preimage hφ_c)
      have hM₂_op : IsOpen M₂ := hM_op.inter ((hfr_op (1 - ε) 1 (by linarith) le_rfl).preimage hφ_c)
      have htv_lb := htwo_lb ((ΩL ∪ ΩR) ∪ M₁) M₂ ((hL_op.union hR_op).union hM₁_op) hM₂_op
        (union_subset (union_subset inter_subset_left inter_subset_left)
          (Subset.trans inter_subset_left inter_subset_left))
        (Subset.trans inter_subset_left inter_subset_left)
        (disjoint_left.mpr fun x h1 h2 => h1.elim
          (fun hlr => hlr.elim (fun hl => lt_asymm hl.2 h2.1.2.1)
            (fun hr => lt_asymm hr.2 h2.1.2.2))
          (fun hm => by linarith [hm.2.2, h2.2.1]))
        (fun x hx => hx.elim
          (fun hlr => hlr.elim (fun hl => by dsimp [f']; rw [if_pos hl.2.le]; norm_num)
            (fun hr => by
              dsimp [f']; rw [if_neg (not_le.mpr (lt_of_le_of_lt hab hr.2)),
                if_neg (not_le.mpr hr.2)]; norm_num))
          (fun hm => by
            dsimp only [f', sawDeriv]
            rw [if_neg (not_le.mpr hm.1.2.1), if_pos hm.1.2.2.le,
              if_pos hm.2.2]; exact zero_le_one))
        (fun x hx => by
          dsimp [f']; rw [if_neg (not_le.mpr hx.1.2.1), if_pos hx.1.2.2.le]
          dsimp only [sawDeriv]; rw [if_neg (not_lt.mpr hx.2.1.le)]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le)
      have hlat : ∀ r : ℝ, volume {x : Eucl N | Int.fract (φ x) = r} = 0 := fun r =>
        measure_mono_null (t := ⋃ j : ℤ, {x : Eucl N | x 0 = a + ((j : ℝ) + r - θ) / k})
          (fun x (hx : Int.fract (φ x) = r) => mem_iUnion.mpr ⟨Int.floor (φ x), by
            change x 0 = _
            have h1 : Int.fract (φ x) + Int.floor (φ x) = k * (x 0 - a) + θ :=
              Int.fract_add_floor _
            rw [hx] at h1; field_simp [hk0.ne']; linarith⟩)
          (measure_iUnion_null fun j => hhyp _)
      have hae_ne : ∀ᵐ x ∂volume, Int.fract (φ x) ≠ 0 ∧ Int.fract (φ x) ≠ 1 - ε := by
        have h0 : ∀ᵐ x ∂volume, Int.fract (φ x) ≠ 0 := by rw [ae_iff]; simpa using hlat 0
        have h1 : ∀ᵐ x ∂volume, Int.fract (φ x) ≠ 1 - ε := by
          rw [ae_iff]; simpa using hlat (1 - ε)
        filter_upwards [h0, h1] with x p q using ⟨p, q⟩
      have hf'_i : ∀ T : Set (Eucl N), T ⊆ Ω → IntegrableOn (fun x => f' (x 0)) T volume :=
        fun T hT => (integrableOn_const (C := 1 / ε)
          (hs := ne_top_of_le_ne_top hfin (measure_mono hT))).mono'
          (hf'_m.comp hpr_c.measurable).aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf'_b _)
      have hsum_tv : (∫ x in (ΩL ∪ ΩR) ∪ M₁, f' (x 0)) + (∫ x in M₂, (-f' (x 0))) =
          volume.real ΩL + volume.real ΩR +
            ∫ x in ΩM, |sawDeriv ε (φ x)| := by
        have hspl1 : ∫ x : Eucl N in (ΩL ∪ ΩR) ∪ M₁, f' (x 0) =
            (∫ x : Eucl N in ΩL ∪ ΩR, f' (x 0)) + ∫ x : Eucl N in M₁, f' (x 0) :=
          setIntegral_union (disjoint_left.mpr fun x h1 h2 => h1.elim
              (fun hl => lt_asymm hl.2 h2.1.2.1) (fun hr => lt_asymm hr.2 h2.1.2.2))
            hM₁_op.measurableSet (hf'_i _ (union_subset inter_subset_left inter_subset_left))
            (hf'_i _ (Subset.trans inter_subset_left inter_subset_left))
        rw [hspl1,
          setIntegral_union (disjoint_left.mpr fun x h1 h2 =>
              not_lt.mpr (le_trans h1.2.le hab) h2.2)
            hR_op.measurableSet (hf'_i _ inter_subset_left) (hf'_i _ inter_subset_left),
          show ∫ x in ΩL, f' (x 0) = volume.real ΩL by
            rw [setIntegral_congr_fun hL_op.measurableSet fun x hx => if_pos hx.2.le,
              setIntegral_const, smul_eq_mul, mul_one],
          show ∫ x in ΩR, f' (x 0) = volume.real ΩR by
            have hcgR : EqOn (fun x : Eucl N => f' (x 0)) (fun _ => (1 : ℝ)) ΩR := fun x hx => by
              dsimp only [f']; rw [if_neg (not_le.mpr (lt_of_le_of_lt hab hx.2)),
                if_neg (not_le.mpr hx.2)]
            rw [setIntegral_congr_fun hR_op.measurableSet hcgR,
              setIntegral_const, smul_eq_mul, mul_one],
          add_assoc]; congr 1
        have hadd_m : (∫ x : Eucl N, M₁.indicator (fun y => f' (y 0)) x) +
            (∫ x : Eucl N, M₂.indicator (fun y => -f' (y 0)) x) =
            ∫ x : Eucl N, (M₁.indicator (fun y => f' (y 0)) x +
              M₂.indicator (fun y => -f' (y 0)) x) :=
          (integral_add
            ((integrable_indicator_iff hM₁_op.measurableSet).mpr
              (hf'_i _ (Subset.trans inter_subset_left inter_subset_left)))
            ((integrable_indicator_iff hM₂_op.measurableSet).mpr
              (hf'_i _ (Subset.trans inter_subset_left inter_subset_left)).neg)).symm
        rw [← integral_indicator hM₁_op.measurableSet,
          ← integral_indicator hM₂_op.measurableSet, hadd_m,
          ← integral_indicator hM_op.measurableSet]
        refine integral_congr_ae (hae_ne.mono fun x ⟨hn0, hn1⟩ => ?_)
        by_cases hx : x ∈ ΩM
        · rw [indicator_of_mem hx]
          have hfv : f' (x 0) = sawDeriv ε (φ x) := by
            dsimp [f']; rw [if_neg (not_le.mpr hx.2.1), if_pos hx.2.2.le]
          dsimp only
          rcases lt_or_gt_of_ne hn1 with hlt | hgt
          · rw [indicator_of_mem
                (show x ∈ M₁ from ⟨hx, lt_of_le_of_ne (Int.fract_nonneg _) hn0.symm, hlt⟩),
              indicator_of_notMem (fun h : x ∈ M₂ => not_lt.mpr hlt.le h.2.1), add_zero, hfv]
            simp [sawDeriv, hlt]
          · rw [indicator_of_notMem (fun h : x ∈ M₁ => not_lt.mpr hgt.le h.2.2), zero_add,
              indicator_of_mem (show x ∈ M₂ from ⟨hx, hgt, Int.fract_lt_one _⟩), hfv]
            simp only [sawDeriv, if_neg (not_lt.mpr hgt.le), abs_div, abs_neg,
              abs_of_pos (sub_pos.mpr hε1), abs_of_pos hε0]; ring
        · simp [show x ∉ M₁ from fun h => hx h.1, show x ∉ M₂ from fun h => hx h.1, hx]
      have hsub_eq : ∫ x in Ω, |f' (x 0) - 1| = ∫ x in ΩM, |sawDeriv ε (φ x) - 1| := by
        rw [← integral_indicator hΩ_open.measurableSet,
          ← integral_indicator hM_op.measurableSet]
        refine integral_congr_ae (by
          have hb0 : ∀ᵐ x : Eucl N ∂volume, x 0 ≠ b := by rw [ae_iff]; simpa using hhyp b
          filter_upwards [hb0] with x hxb
          by_cases hx : x ∈ Ω
          · rw [indicator_of_mem hx]; dsimp only [f']
            by_cases h1 : x 0 ≤ a
            · rw [if_pos h1, sub_self, abs_zero,
                indicator_of_notMem fun h => not_lt.mpr h1 h.2.1]
            · rw [if_neg h1]
              by_cases h2 : x 0 ≤ b
              · rw [if_pos h2, indicator_of_mem
                  (show x ∈ ΩM from ⟨hx, not_le.mp h1, lt_of_le_of_ne h2 hxb⟩)]
              · rw [if_neg h2, sub_self, abs_zero,
                  indicator_of_notMem fun h => h2 h.2.2.le]
          · simp [hx, show x ∉ ΩM from fun h => hx h.1])
      have hl1_ub : l1Norm N Ω (fun x => f (x 0)) ≤ ILR + volume.real Ω / k := by
        unfold l1Norm
        have h1 : IntegrableOn (ΩL.indicator fun x : Eucl N => a - x 0) Ω volume :=
          ((integrable_indicator_iff hL_op.measurableSet).mpr hi_capL).integrableOn
        have h2 : IntegrableOn (ΩR.indicator fun x : Eucl N => x 0 - b) Ω volume :=
          ((integrable_indicator_iff hR_op.measurableSet).mpr hi_capR).integrableOn
        have h3 : IntegrableOn (fun _ : Eucl N => 1 / k) Ω volume := integrableOn_const (hs := hfin)
        have hds : ∀ r, |sawUnit ε r - sawUnit ε θ| ≤ 1 := fun r =>
          abs_le.mpr ⟨by linarith [(hs_b r).1, (hs_b θ).2], by linarith [(hs_b r).2, (hs_b θ).1]⟩
        calc ∫ x in Ω, |f (x 0)|
            ≤ ∫ x in Ω, (ΩL.indicator (fun y => a - y 0) x +
                ΩR.indicator (fun y => y 0 - b) x + 1 / k) :=
              setIntegral_mono_on hu_bv.1.abs ((h1.add h2).add h3) hΩ_open.measurableSet
                fun x hx => by
                  dsimp only [f]; split_ifs with g1 g2
                  · rcases eq_or_lt_of_le g1 with he | hl
                    · rw [he, sub_self, abs_zero]
                      exact add_nonneg (add_nonneg
                        (indicator_nonneg (fun _ (h : _ ∈ ΩL) => sub_nonneg.mpr h.2.le) _)
                        (indicator_nonneg (fun _ (h : _ ∈ ΩR) => sub_nonneg.mpr h.2.le) _))
                        (by positivity)
                    · rw [indicator_of_mem (show x ∈ ΩL from ⟨hx, hl⟩),
                        indicator_of_notMem (fun h => not_lt.mpr (le_trans g1 hab) h.2),
                        add_zero, abs_of_neg (by linarith)]; linarith [show 0 < 1 / k by positivity]
                  · rw [indicator_of_notMem (fun h => g1 h.2.le),
                      indicator_of_notMem (fun h => not_lt.mpr g2 h.2), add_zero, zero_add,
                      abs_div, abs_of_pos hk0]
                    exact div_le_div_of_nonneg_right (hds _) hk0.le
                  · rw [indicator_of_notMem (fun h => g1 h.2.le), zero_add,
                      indicator_of_mem (show x ∈ ΩR from ⟨hx, not_le.mp g2⟩)]
                    refine le_trans (abs_add_le _ _) (add_le_add
                      (le_of_eq (abs_of_pos (by linarith [not_le.mp g2]))) ?_)
                    rw [abs_div, abs_of_pos hk0]
                    exact div_le_div_of_nonneg_right (hds _) hk0.le
          _ = ILR + volume.real Ω / k := by
              have h12 : IntegrableOn (fun x : Eucl N => ΩL.indicator (fun y => a - y 0) x +
                  ΩR.indicator (fun y => y 0 - b) x) Ω volume := h1.add h2
              rw [integral_add h12 h3, integral_add h1 h2,
                setIntegral_indicator hL_op.measurableSet,
                setIntegral_indicator hR_op.measurableSet,
                inter_eq_right.mpr inter_subset_left, inter_eq_right.mpr inter_subset_left,
                setIntegral_const, smul_eq_mul]; dsimp [ILR]; ring
      rw [hsum_tv] at htv_lb; rw [hsub_eq] at hsub_le
      linarith [mul_le_mul_of_nonneg_left (add_le_add hsub_le hl1_ub) hC0]
    have havg : ∀ (g : ℝ → ℝ) (B : ℝ), Measurable g → Function.Periodic g 1 →
        (∀ t, |g t| ≤ B) →
        IntegrableOn (fun θ : ℝ => ∫ x in ΩM, g (k * (x 0 - a) + θ)) (Ioc 0 1) volume ∧
          ∫ θ in Ioc (0 : ℝ) 1, (∫ x in ΩM, g (k * (x 0 - a) + θ)) =
            (∫ t in (0 : ℝ)..1, g t) * volume.real ΩM := by
      intro g B hgm hgp hgb
      have hKi : IntegrableOn (fun p : ℝ × Eucl N => g (k * (p.2 0 - a) + p.1))
          (Ioc 0 1 ×ˢ ΩM) volume :=
        (integrableOn_const (C := B)
          (hs := by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact
            (ENNReal.mul_lt_top measure_Ioc_lt_top hM_fin.lt_top).ne)).mono'
          (hgm.comp (((measurable_const.mul
            ((hpr_c.measurable.comp measurable_snd).sub measurable_const)).add
            measurable_fst))).aestronglyMeasurable
          (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hgb _)
      have hKi' : Integrable (fun p : ℝ × Eucl N => g (k * (p.2 0 - a) + p.1))
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict ΩM)) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hKi
      refine ⟨hKi'.integral_prod_left, ?_⟩
      rw [← integral_prod _ hKi', integral_prod_symm _ hKi']
      have h1 : ∀ x : Eucl N, ∫ θ in Ioc (0 : ℝ) 1, g (k * (x 0 - a) + θ) =
          ∫ t in (0 : ℝ)..1, g t := fun x => by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        have hgii : ∀ p q, IntervalIntegrable g volume p q := fun p q =>
          intervalIntegrable_iff.mpr ((integrableOn_const (C := B)
            (hs := measure_Ioc_lt_top.ne)).mono' hgm.aestronglyMeasurable
            (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hgb t))
        set c := k * (x 0 - a); set r := Int.fract c; let n : ℤ := Int.floor c
        have hper_z : ∀ (m : ℤ) (t : ℝ), g (t + (m : ℝ)) = g t := fun m t => by
          simpa using hgp.int_mul m t
        have h1s := intervalIntegral.integral_comp_add_left g c (a := (0 : ℝ)) (b := 1)
        rw [add_zero] at h1s; rw [h1s]
        have h2s := intervalIntegral.integral_comp_add_right g (n : ℝ) (a := r) (b := r + 1)
        simp_rw [hper_z n] at h2s
        have hrc : r + (n : ℝ) = c := Int.fract_add_floor c
        rw [hrc, show r + 1 + (n : ℝ) = c + 1 by linarith] at h2s; rw [← h2s]
        have h3s := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := (0 : ℝ)) (b := r)
        simp_rw [hgp _] at h3s; rw [zero_add, add_comm r 1] at h3s
        have ha1 := intervalIntegral.integral_add_adjacent_intervals (hgii r 1) (hgii 1 (1 + r))
        have ha2 := intervalIntegral.integral_add_adjacent_intervals (hgii 0 r) (hgii r 1)
        rw [add_comm r 1]; linarith
      simp_rw [h1]; rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hper1 : ∫ t in (0 : ℝ)..1, |sawDeriv ε t| = 2 * (1 - ε) := by
      have hii : ∀ p q, IntervalIntegrable (fun t => |sawDeriv ε t|) volume p q :=
        fun p q => intervalIntegrable_iff.mpr ((integrableOn_const (C := 1 / ε) (hs :=
          measure_Ioc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp hs_m).aestronglyMeasurable
            (Eventually.of_forall fun t => by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hs_db t))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (1 - ε)) (hii (1 - ε) 1),
        intervalIntegral.integral_of_le (sub_pos.mpr hε1).le,
        intervalIntegral.integral_of_le (show 1 - ε ≤ 1 by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => show _ = (1 : ℝ) by
          have hfr : Int.fract t = t :=
            Int.fract_eq_iff.mpr ⟨ht.1.le, by linarith [ht.2], 0, by simp⟩
          simp [sawDeriv, hfr, ht.2]),
        setIntegral_congr_fun measurableSet_Ioo (fun t (ht : t ∈ Ioo (1 - ε) 1) =>
          show |sawDeriv ε t| = (1 - ε) / ε by
            have hfr : Int.fract t = t :=
              Int.fract_eq_iff.mpr ⟨by linarith [ht.1], ht.2, 0, by simp⟩
            simp only [sawDeriv, hfr, if_neg (not_lt.mpr ht.1.le), neg_div, abs_neg,
              abs_div, abs_of_pos (sub_pos.mpr hε1), abs_of_pos hε0])]
      simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero,
        max_eq_left (sub_pos.mpr hε1).le, max_eq_left (show 0 ≤ 1 - (1 - ε) by linarith)]
      field_simp [hε0.ne']; ring
    have hper2 : ∫ t in (0 : ℝ)..1, |sawDeriv ε t - 1| = 1 := by
      have hii : ∀ p q, IntervalIntegrable (fun t => |sawDeriv ε t - 1|) volume p q :=
        fun p q => intervalIntegrable_iff.mpr ((integrableOn_const (C := 1 / ε + 1)
          (hs := measure_Ioc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp (hs_m.sub measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            simp only [Real.norm_eq_abs, abs_abs]
            exact le_trans (abs_sub _ _) (by rw [abs_one]; linarith [hs_db t])))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (1 - ε)) (hii (1 - ε) 1),
        intervalIntegral.integral_of_le (sub_pos.mpr hε1).le,
        intervalIntegral.integral_of_le (show 1 - ε ≤ 1 by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => show _ = (0 : ℝ) by
          have hfr : Int.fract t = t :=
            Int.fract_eq_iff.mpr ⟨ht.1.le, by linarith [ht.2], 0, by simp⟩
          simp [sawDeriv, hfr, ht.2]),
        setIntegral_congr_fun measurableSet_Ioo (fun t (ht : t ∈ Ioo (1 - ε) 1) =>
          show |sawDeriv ε t - 1| = 1 / ε by
            have hfr : Int.fract t = t :=
              Int.fract_eq_iff.mpr ⟨by linarith [ht.1], ht.2, 0, by simp⟩
            simp only [sawDeriv, hfr, if_neg (not_lt.mpr ht.1.le)]
            rw [show -(1 - ε) / ε - 1 = -(1 / ε) by field_simp [hε0.ne']; ring,
              abs_neg, abs_of_pos (one_div_pos.mpr hε0)])]
      simp only [setIntegral_const, smul_eq_mul, mul_zero, zero_add, Real.volume_real_Ioo,
        max_eq_left (show 0 ≤ 1 - (1 - ε) by linarith)]
      field_simp [hε0.ne']; ring
    obtain ⟨hiA, heqA⟩ := havg (fun t => |sawDeriv ε t|) (1 / ε)
      (continuous_abs.measurable.comp hs_m)
      (fun t => by simp [sawDeriv, Int.fract_add_one])
      (fun t => by rw [abs_of_nonneg (abs_nonneg _)]; exact hs_db t)
    obtain ⟨hiB, heqB⟩ := havg (fun t => |sawDeriv ε t - 1|) (1 / ε + 1)
      (continuous_abs.measurable.comp (hs_m.sub measurable_const))
      (fun t => by simp [sawDeriv, Int.fract_add_one])
      (by intro t; rw [abs_of_nonneg (abs_nonneg _)]; exact le_trans (abs_sub _ _)
            (by rw [abs_one]; linarith [hs_db t]))
    have hci : ∀ r : ℝ, IntegrableOn (fun _ : ℝ => r) (Ioc 0 1) volume :=
      fun _ => integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint := setIntegral_mono_on ((hci _).add hiA)
      (((hiB.add (hci _)).add (hci _)).const_mul C) measurableSet_Ioc fun θ _ => hpt_θ θ
    have hv1 : volume.real (Ioc (0 : ℝ) 1) = 1 := by simp [Real.volume_real_Ioc]
    have hlhs : ∫ θ in Ioc (0 : ℝ) 1,
        (volume.real ΩL + volume.real ΩR +
          ∫ x in ΩM, |sawDeriv ε (k * (x 0 - a) + θ)|) =
        volume.real ΩL + volume.real ΩR + 2 * (1 - ε) * volume.real ΩM := by
      rw [integral_add (hci _) hiA, setIntegral_const, smul_eq_mul, hv1, one_mul, heqA, hper1]
    have hrhs : ∫ θ in Ioc (0 : ℝ) 1,
        C * ((∫ x in ΩM, |sawDeriv ε (k * (x 0 - a) + θ) - 1|) +
          ILR + volume.real Ω / k) =
        C * (volume.real ΩM + ILR + volume.real Ω / k) := by
      have hbi : IntegrableOn (fun θ : ℝ =>
          (∫ x in ΩM, |sawDeriv ε (k * (x 0 - a) + θ) - 1|) + ILR) (Ioc 0 1) volume :=
        hiB.add (hci ILR)
      rw [integral_const_mul, integral_add hbi (hci _), integral_add hiB (hci ILR),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hv1, one_mul, one_mul,
        heqB, hper2, one_mul]
    exact le_trans (le_trans hlhs.symm.le hint) hrhs.le
  have heps : ∀ n : ℕ,
      volume.real ΩL + volume.real ΩR + 2 * (1 - 1 / ((n : ℝ) + 2)) * volume.real ΩM ≤
        C * (volume.real ΩM + ILR) := fun n => by
    have h0 : Tendsto (fun j : ℕ => C * (volume.real ΩM + ILR +
        volume.real Ω / ((j : ℝ) + 1))) atTop (𝓝 (C * (volume.real ΩM + ILR))) := by
      simpa using ((tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 1
          (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))).const_add
        (volume.real ΩM + ILR)).const_mul C
    exact ge_of_tendsto h0 (Eventually.of_forall fun j =>
      hstep (1 / ((n : ℝ) + 2)) ((j : ℝ) + 1) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by positivity))
  have hlim : Tendsto (fun n : ℕ => volume.real ΩL + volume.real ΩR +
      2 * (1 - 1 / ((n : ℝ) + 2)) * volume.real ΩM) atTop
      (𝓝 (volume.real ΩL + volume.real ΩR + 2 * volume.real ΩM)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 2
        (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul 2).mul_const
      (volume.real ΩM)
    simpa [sub_zero] using h1.const_add (volume.real ΩL + volume.real ΩR)
  simpa [ILR, add_assoc] using le_of_tendsto hlim (Eventually.of_forall heps)

/-- **Theorem 6a (Universal Strict Lower Bound `C*(Ω) > 2`)**:
In every dimension `N ≥ 1`, every nonempty bounded open set `Ω ⊂ ℝ^N` satisfies `2 < C*(Ω)`
(without convexity, smoothness, or connectedness assumptions). -/
theorem two_lt_bestConstant {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Eucl N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hadm : (admissibleConstants N Ω).Nonempty) :
    2 < bestConstant N Ω := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  let M := m + 1
  have hfin : volume Ω ≠ ⊤ := (hΩ_bdd.measure_lt_top (μ := volume)).ne
  have hV : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩ_open.measure_ne_zero volume hΩ_ne) hfin
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl M)).mp hΩ_bdd
  let B : ℝ := max R₀ 0 + 1
  have hx_bd : ∀ x ∈ Ω, |x 0| < B := fun x hx => lt_of_le_of_lt
    (le_trans (PiLp.norm_apply_le x 0) (le_trans (by simpa using hR₀ hx) (le_max_left R₀ 0)))
    (by dsimp [B]; linarith)
  let pr : Eucl M → ℝ := fun x => x 0
  have hlb_s : BddBelow (pr '' Ω) := ⟨-B, by
    rintro _ ⟨x, hx, rfl⟩; linarith [(abs_lt.mp (hx_bd x hx)).1]⟩
  let a₀ : ℝ := sInf (pr '' Ω)
  obtain ⟨x₁, hx₁⟩ := hΩ_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₁ hx₁
  let x₂ : Eucl M := x₁ + (δ / 2) • stdBasis M 0
  have hx₂ : x₂ ∈ Ω := hball (by
    rw [mem_ball, dist_eq_norm, show x₂ - x₁ = (δ / 2) • stdBasis M 0 from
      add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ),
      stdBasis, PiLp.norm_single, norm_one, mul_one]
    exact half_lt_self hδ)
  have ha₀_lt : a₀ < x₂ 0 := lt_of_le_of_lt (csInf_le hlb_s ⟨x₁, hx₁, rfl⟩)
    (by simp [x₂, stdBasis]; linarith)
  let ℓ : ℝ := min (1 / 4 : ℝ) ((x₂ 0 - a₀) / 2)
  have hℓ0 : 0 < ℓ := lt_min (by norm_num) (by linarith)
  have hℓ1 : ℓ ≤ 1 / 4 := min_le_left _ _
  let a : ℝ := a₀ + ℓ
  have hab : a ≤ B := le_trans (by
      have := min_le_right (1 / 4) ((x₂ 0 - a₀) / 2); dsimp [a, ℓ]; linarith)
    (abs_lt.mp (hx_bd x₂ hx₂)).2.le
  let ΩL : Set (Eucl M) := Ω ∩ {x | x 0 < a}
  let ΩM : Set (Eucl M) := Ω ∩ {x | a < x 0 ∧ x 0 < B}
  let ΩR : Set (Eucl M) := Ω ∩ {x | B < x 0}
  have hR_empty : ΩR = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hgt⟩ =>
    not_lt.mpr (abs_lt.mp (hx_bd x hx)).2.le hgt
  have hL_op : IsOpen ΩL :=
    hΩ_open.inter (isOpen_lt (eproj M 0).continuous continuous_const)
  have hM_op : IsOpen ΩM := hΩ_open.inter
    ((isOpen_lt continuous_const (eproj M 0).continuous).inter
      (isOpen_lt (eproj M 0).continuous continuous_const))
  have hL_ne : ΩL.Nonempty := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image pr ⟨x₁, hx₁⟩)
      (show a₀ < a by dsimp [a]; linarith)
    exact ⟨y, hy, hlt⟩
  have hWL : 0 < volume.real ΩL := ENNReal.toReal_pos (hL_op.measure_ne_zero volume hL_ne)
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  have hsplit : volume.real Ω = volume.real ΩL + volume.real ΩM := by
    have hnull : volume {x : Eucl M | x 0 = a} = 0 := vol_coord_zero a
    have hv : volume (ΩL ∪ ΩM) = volume Ω := le_antisymm
      (measure_mono (union_subset inter_subset_left inter_subset_left))
      (calc volume Ω ≤ volume ((ΩL ∪ ΩM) ∪ {x : Eucl M | x 0 = a}) :=
              measure_mono fun x hx => by
                rcases lt_trichotomy (x 0) a with h | h | h
                · exact Or.inl (Or.inl ⟨hx, h⟩)
                · exact Or.inr h
                · exact Or.inl (Or.inr ⟨hx, h, (abs_lt.mp (hx_bd x hx)).2⟩)
        _ ≤ volume (ΩL ∪ ΩM) + volume {x : Eucl M | x 0 = a} := measure_union_le _ _
        _ = volume (ΩL ∪ ΩM) := by rw [hnull, add_zero])
    rw [Measure.real, ← hv, measure_union (disjoint_left.mpr fun x h1 h2 => lt_asymm h1.2 h2.2.1)
        hM_op.measurableSet, ENNReal.toReal_add
        (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
        (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))]; rfl
  have hcap_le : ∫ x in ΩL, (a - x 0) ≤ ℓ * volume.real ΩL := by
    calc ∫ x in ΩL, (a - x 0) ≤ ∫ _ in ΩL, ℓ := setIntegral_mono_on
          ((((continuous_const.sub (eproj M 0).continuous
            ).continuousOn).integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set
            (Subset.trans inter_subset_left hR₀))
          (integrableOn_const (hs := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)))
          hL_op.measurableSet (fun x hx => by
            have := csInf_le hlb_s ⟨x, hx.1, rfl⟩; dsimp [a, pr] at this ⊢; linarith)
      _ = ℓ * volume.real ΩL := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  let δ₀ : ℝ := volume.real ΩL / (2 * volume.real Ω)
  have hδ₀ : 0 < δ₀ := by positivity
  refine lt_of_lt_of_le (show 2 < 2 + δ₀ by linarith) (le_csInf hadm fun C hC => ?_)
  have hsl := sawtooth_slab_lower_bound hΩ_open hΩ_bdd hab hC
  change volume.real ΩL + volume.real ΩR + 2 * volume.real ΩM ≤
    C * (volume.real ΩM + (∫ x in ΩL, (a - x 0)) + ∫ x in ΩR, (x 0 - B)) at hsl
  simp only [hR_empty, Measure.real, measure_empty, ENNReal.toReal_zero, add_zero,
    setIntegral_empty] at hsl
  have h1 := le_trans hsl (mul_le_mul_of_nonneg_left (add_le_add_right hcap_le _) hC.1)
  have hWM_nn : 0 ≤ volume.real ΩM := ENNReal.toReal_nonneg
  have hden_pos : 0 < volume.real ΩM + ℓ * volume.real ΩL := by positivity
  have hden_le : volume.real ΩM + ℓ * volume.real ΩL ≤ volume.real Ω := by nlinarith
  have h2 : δ₀ * (volume.real ΩM + ℓ * volume.real ΩL) ≤ volume.real ΩL / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hden_le hδ₀.le)
      (le_of_eq (by dsimp [δ₀]; field_simp [hV.ne']))
  have hℓ_le : ℓ ≤ 1 / 4 := min_le_left _ _
  have h3 : (2 + δ₀) * (volume.real ΩM + ℓ * volume.real ΩL) ≤
      volume.real ΩL + 2 * volume.real ΩM := by nlinarith
  exact le_of_mul_le_mul_right (le_trans h3 h1) hden_pos
/-- **Theorem 6a (Universal Large-Scale Limit)**:
For every `N ≥ 1` and every bounded connected open domain `Ω ⊂ ℝ^N`,
`lim_{r → ∞} C*(r • Ω) = 2`. -/
theorem tendsto_bestConstant_smul_atTop {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Eucl N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) :
    Tendsto (fun r : ℝ => bestConstant N (r • Ω)) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₂, _, hdec⟩ := forall_gt_two_exists_decoupled hΩ_open hΩ_bdd hΩ_conn
    (half_pos hε)
  refine ⟨max 1 (K₂ / (2 + ε / 2)), fun r hr => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hr)
  have hconn_r : IsConnected (r • Ω) :=
    hΩ_conn.image _ (continuous_const_smul r).continuousOn
  have hlb : 2 < bestConstant N (r • Ω) :=
    two_lt_bestConstant hN (hΩ_open.smul₀ hr0.ne') (hΩ_bdd.smul₀ r) hconn_r.nonempty
      ⟨_, (isLeast_bestConstant (hΩ_open.smul₀ hr0.ne') (hΩ_bdd.smul₀ r) hconn_r).1⟩
  have hub : bestConstant N (r • Ω) ≤ 2 + ε / 2 := by
    refine (isLeast_bestConstant (hΩ_open.smul₀ hr0.ne') (hΩ_bdd.smul₀ r)
      (hΩ_conn.image _ (continuous_const_smul r).continuousOn)).2 ?_
    rw [mem_admissibleConstants_smul_iff hΩ_open hr0]
    refine ⟨by linarith, fun u w hu hw => ?_⟩
    have hK_le : K₂ ≤ (2 + ε / 2) * r :=
      (div_le_iff₀' (by linarith)).mp (le_trans (le_max_right _ _) hr)
    have h1 : K₂ * l1Norm N Ω u ≤ (2 + ε / 2) * r * l1Norm N Ω u :=
      mul_le_mul_of_nonneg_right hK_le (l1Norm_nonneg N Ω u)
    linarith [hdec u w hu hw]
  rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith

lemma ball_linear_l1_lower_bound {N : ℕ} (hN : 1 ≤ N) {x₀ : Eucl N} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (e : Eucl N) (c : ℝ), ‖e‖ = 1 →
      η ≤ ∫ x in ball x₀ ρ, |inner ℝ e x - c| := by
  let v : ℝ := volume.real (ball (0 : Eucl N) (ρ / 4))
  have hv : 0 < v := ENNReal.toReal_pos
    (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self (by positivity)⟩) measure_ball_lt_top.ne
  refine ⟨(ρ / 4) * v, by positivity, fun e c he => ?_⟩
  let σ : ℝ := if inner ℝ e x₀ - c ≥ 0 then 1 else -1
  have hσ2 : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_nn : 0 ≤ σ * (inner ℝ e x₀ - c) := by
    dsimp [σ]; split_ifs with h
    · simpa using h
    · nlinarith [not_le.mp h]
  let y₀ : Eucl N := x₀ + ((ρ / 2) * σ) • e
  have hsub : ball y₀ (ρ / 4) ⊆ ball x₀ ρ := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have : x - x₀ = (x - y₀) + ((ρ / 2) * σ) • e := by dsimp [y₀]; abel
    rw [this]; refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, hσ2, mul_one,
      abs_of_pos (half_pos hρ)]; linarith
  have hpt : ∀ x ∈ ball y₀ (ρ / 4), ρ / 4 ≤ |inner ℝ e x - c| := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have hid : σ * (inner ℝ e x - c) =
        σ * (inner ℝ e x₀ - c) + ρ / 2 + σ * inner ℝ e (x - y₀) := by
      have h1 : x = x₀ + ((ρ / 2) * σ) • e + (x - y₀) := by simp [y₀]
      conv_lhs => rw [h1]
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
        mul_one]
      have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
      linear_combination (ρ / 2) * hσ_sq
    have hcs : |σ * inner ℝ e (x - y₀)| ≤ ρ / 4 := by
      rw [abs_mul, hσ2, one_mul]
      exact le_trans (abs_real_inner_le_norm e (x - y₀)) (by rw [he, one_mul]; exact hx.le)
    have : ρ / 4 ≤ |σ * (inner ℝ e x - c)| :=
      le_trans (by linarith [(abs_le.mp hcs).1]) (le_abs_self _)
    rwa [abs_mul, hσ2, one_mul] at this
  have _ := hN
  have hvol_y : volume.real (ball y₀ (ρ / 4)) = v := by
    have htr : ball y₀ (ρ / 4) = (fun z => z + y₀) '' ball (0 : Eucl N) (ρ / 4) := by
      ext z; simp only [mem_ball, dist_eq_norm, sub_zero, mem_image]
      exact ⟨fun h => ⟨z - y₀, h, sub_add_cancel z y₀⟩,
        fun ⟨w, hw, he⟩ => by rw [← he, add_sub_cancel_right]; exact hw⟩
    rw [htr, image_add_right, Measure.real, measure_preimage_add_right]; rfl
  calc (ρ / 4) * v = ∫ _ in ball y₀ (ρ / 4), (ρ / 4 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, hvol_y, mul_comm]
    _ ≤ ∫ x in ball y₀ (ρ / 4), |inner ℝ e x - c| := setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (((((Continuous.inner (𝕜 :=
          ℝ) continuous_const continuous_id).sub continuous_const).abs.continuousOn
          ).integrableOn_compact (isCompact_closedBall y₀ (ρ / 4))).mono_set ball_subset_closedBall)
        isOpen_ball.measurableSet hpt
    _ ≤ ∫ x in ball x₀ ρ, |inner ℝ e x - c| := setIntegral_mono_set
        (((((Continuous.inner (𝕜 :=
          ℝ) continuous_const continuous_id).sub continuous_const).abs.continuousOn
          ).integrableOn_compact (isCompact_closedBall x₀ ρ)).mono_set ball_subset_closedBall)
        (Eventually.of_forall fun _ => abs_nonneg _) hsub.eventuallyLE

/-- Universal pure-gradient lower bound `Λ_1(Ω) ≤ r * C*(r • Ω)` for every `r > 0`, `N ≥ 1`, and
nonempty bounded open set `Ω ⊂ ℝ^N`. -/
theorem affineConstant_le_mul_bestConstant_smul {N : ℕ} (hN : 1 ≤ N) {Ω : Set (Eucl N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {r : ℝ} (hr : 0 < r) :
    0 < affineConstant N Ω ∧ affineConstant N Ω ≤ r * bestConstant N (r • Ω) := by
  let S : Set ℝ := {q : ℝ | ∃ (e : Eucl N) (c : ℝ), ‖e‖ = 1 ∧
    q = volume.real Ω / ∫ x in Ω, |inner ℝ e x - c|}
  rcases hΩ_conn.nonempty with ⟨x₀, hx₀⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  obtain ⟨η, hη, hlb_η⟩ := ball_linear_l1_lower_bound hN hρ
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Eucl N)).mp hΩ_bdd
  have hlint : ∀ (e : Eucl N) (c : ℝ), IntegrableOn (fun x => |inner ℝ e x - c|) Ω volume :=
    fun e c => ((((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).sub
      continuous_const).abs.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R₀)).mono_set hR₀
  have hden_lb : ∀ (e : Eucl N) (c : ℝ), ‖e‖ = 1 → η ≤ ∫ x in Ω, |inner ℝ e x - c| :=
    fun e c he => le_trans (hlb_η e c he)
      (setIntegral_mono_set (hlint e c) (Eventually.of_forall fun _ => abs_nonneg _)
        hball.eventuallyLE)
  have hS_bdd : BddAbove S := ⟨volume.real Ω / η, by
    rintro _ ⟨e, c, he, rfl⟩
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hη (hden_lb e c he)⟩
  let e₀ : Eucl N := stdBasis N ⟨0, hN⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, stdBasis, PiLp.norm_single]
  have hV_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩ_open.measure_ne_zero volume ⟨x₀, hx₀⟩) hΩ_bdd.measure_lt_top.ne
  have hden0 : 0 < ∫ x in Ω, |inner ℝ e₀ x - 0| := lt_of_lt_of_le hη (hden_lb e₀ 0 he₀)
  have hpos : 0 < affineConstant N Ω :=
    lt_of_lt_of_le (div_pos hV_pos hden0) (le_csSup hS_bdd ⟨e₀, 0, he₀, rfl⟩)
  refine ⟨hpos, ?_⟩
  have hmem_le : ∀ C ∈ admissibleConstants N (r • Ω), affineConstant N Ω ≤ r * C := by
    intro C hC
    rw [mem_admissibleConstants_smul_iff hΩ_open hr] at hC
    refine csSup_le ⟨_, e₀, 0, he₀, rfl⟩ ?_
    rintro _ ⟨e, c, he, rfl⟩
    obtain ⟨hu, hw, htv, hsub⟩ := affine_isBV_and_norms hΩ_open hΩ_bdd e (-c)
    have hin := hC.2 _ _ hu hw
    rw [htv, he, one_mul, hsub, zero_add] at hin
    have hl1 : l1Norm N Ω (fun x => inner ℝ e x + -c) = ∫ x in Ω, |inner ℝ e x - c| :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ => by simp [sub_eq_add_neg]
    rw [hl1] at hin
    rw [div_le_iff₀ (lt_of_lt_of_le hη (hden_lb e c he))]; linarith
  have hne : (admissibleConstants N (r • Ω)).Nonempty :=
    ⟨_, (isLeast_bestConstant (hΩ_open.smul₀ hr.ne') (hΩ_bdd.smul₀ r)
      (hΩ_conn.image _ (continuous_const_smul r).continuousOn)).1⟩
  rw [← div_le_iff₀' hr]
  exact le_csInf hne fun C hC => (div_le_iff₀' hr).mpr (hmem_le C hC)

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
  let χ₀ : ContDiffBump (0 : Eucl N) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hχ₀_cd : ContDiff ℝ ∞ χ₀ := χ₀.contDiff
  have hχ₀_cs : HasCompactSupport (χ₀ : Eucl N → ℝ) := χ₀.hasCompactSupport
  obtain ⟨M₀, hM₀⟩ := (hχ₀_cs.fderiv ℝ).exists_bound_of_continuous
    (hχ₀_cd.continuous_fderiv (by simp))
  let M₁ : ℝ := max M₀ 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let P := (Fin N → Fin N → ℝ) × Eucl N
  let wf : P → Eucl N → Eucl N := fun p => killingField N p.1 p.2
  let C₁ : ℝ := (N : ℝ) ^ 2 + 1
  have hwf_c : ∀ p : P, Continuous (wf p) := fun p => ((cd_eucl (n := ∞)).mpr fun i => by
    simp only [wf, killingField, Matrix.mulVec, dotProduct]
    exact (ContDiff.sum fun j _ => contDiff_const.mul
      (eproj N j).contDiff).add contDiff_const).continuous
  have hwf_bd : ∀ (p : P) (y : Eucl N) (S : ℝ), 1 ≤ S → ‖y‖ ≤ S → ‖wf p y‖ ≤ C₁ * S * ‖p‖ :=
    fun p y S hS1 hy => by
      have hA : ∀ i j, |p.1 i j| ≤ ‖p‖ := fun i j =>
        le_trans (le_trans (norm_le_pi_norm (p.1 i) j) (norm_le_pi_norm p.1 i)) (norm_fst_le p)
      have hsp : wf p y =
          (toE N) (fun i => ∑ j, p.1 i j * y j) + p.2 := by
        ext i; simp [wf, killingField, Matrix.mulVec, dotProduct]
      rw [hsp]; refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖(toE N) (fun i => ∑ j, p.1 i j * y j)‖ ≤
          (N : ℝ) ^ 2 * S * ‖p‖ := by
        have hci : ∀ i : Fin N, |∑ j, p.1 i j * y j| ≤ (N : ℝ) * (S * ‖p‖) := fun i =>
          calc |∑ j, p.1 i j * y j| ≤ ∑ j, |p.1 i j * y j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin N, ‖p‖ * S := Finset.sum_le_sum fun j _ => by
                rw [abs_mul]
                exact mul_le_mul (hA i j) (le_trans (PiLp.norm_apply_le y j) hy)
                  (abs_nonneg _) (norm_nonneg _)
            _ = (N : ℝ) * (S * ‖p‖) := by simp [mul_comm, mul_left_comm]
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc ∑ i : Fin N, ‖∑ j, p.1 i j * y j‖ ^ 2
            ≤ ∑ _i : Fin N, ((N : ℝ) * (S * ‖p‖)) ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs]
              have hnn := abs_nonneg (∑ j, p.1 i j * y j)
              exact sq_le_sq' (by linarith [hci i]) (hci i)
          _ = (N : ℝ) * ((N : ℝ) * (S * ‖p‖)) ^ 2 := by simp
          _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) * (S * ‖p‖)) ^ 2 := mul_le_mul_of_nonneg_right
              (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]) (sq_nonneg _)
          _ = ((N : ℝ) ^ 2 * S * ‖p‖) ^ 2 := by ring
      have h2 : ‖p.2‖ ≤ S * ‖p‖ := le_trans (norm_snd_le p)
        (le_mul_of_one_le_left (norm_nonneg p) hS1)
      have : (N : ℝ) ^ 2 * S * ‖p‖ + S * ‖p‖ = C₁ * S * ‖p‖ := by dsimp [C₁]; ring
      linarith
  let B_half := ball (0 : Eucl N) (1 / 2)
  have hwi : ∀ p : P, IntegrableOn (fun y => ‖wf p y‖) B_half volume := fun p =>
    (((hwf_c p).norm.continuousOn).integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set
      ball_subset_closedBall
  have hFc : Continuous (fun p : P => ∫ y in B_half, ‖wf p y‖) :=
    continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε / (C₁ * volume.real B_half + 1), by positivity, fun {q} hq => by
        rw [Real.dist_eq, ← integral_sub (hwi q) (hwi p)]; rw [dist_eq_norm] at hq
        have hle : |∫ y in B_half, (‖wf q y‖ - ‖wf p y‖)| ≤ C₁ * volume.real B_half * ‖q - p‖ := by
          calc |∫ y in B_half, (‖wf q y‖ - ‖wf p y‖)|
              ≤ ∫ y in B_half, |‖wf q y‖ - ‖wf p y‖| := abs_integral_le_integral_abs
            _ ≤ ∫ _ in B_half, C₁ * 1 * ‖q - p‖ := setIntegral_mono_on ((hwi q).sub (hwi p)).abs
                (integrableOn_const (hs := measure_ball_lt_top.ne)) isOpen_ball.measurableSet
                fun y hy => le_trans (abs_norm_sub_norm_le _ _) (by
                  have hsub : wf q y - wf p y = wf (q - p) y := by
                    ext i
                    change (∑ j, q.1 i j * y j + q.2 i) - (∑ j, p.1 i j * y j + p.2 i) =
                      ∑ j, (q.1 i j - p.1 i j) * y j + (q.2 i - p.2 i)
                    simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
                  have hyn : ‖y‖ < 1 / 2 := by simpa [B_half] using hy
                  rw [hsub]; exact hwf_bd (q - p) y 1 le_rfl (by linarith))
            _ = C₁ * volume.real B_half * ‖q - p‖ := by rw [setIntegral_const, smul_eq_mul]; ring
        have hm := (lt_div_iff₀' (show 0 < C₁ * volume.real B_half + 1 by positivity)).mp hq
        have : C₁ * volume.real B_half * ‖q - p‖ ≤ (C₁ * volume.real B_half + 1) * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        linarith⟩
  obtain ⟨pm, hpm_s, hpm⟩ := (isCompact_sphere (0 : P) 1).exists_isMinOn
    ⟨(0, stdBasis N ⟨0, hN⟩), by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_zero, stdBasis, PiLp.norm_single,
        norm_one, max_eq_right zero_le_one]⟩
    hFc.continuousOn
  have hμ : 0 < ∫ y in B_half, ‖wf pm y‖ := by
    by_contra hle
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      (hwi pm)).mp (le_antisymm (not_lt.mp hle)
        (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ => norm_nonneg _))
    obtain ⟨hA0, hb0⟩ := aff_eq_ball (A₁ := pm.1) (A₂ := 0)
      (b₁ := pm.2) (b₂ := 0) (x₀ := 0) (by norm_num : (0 : ℝ) < 1 / 2)
      (h0.mono fun y hy => (norm_eq_zero.mp hy).trans
        (by ext i; simp [killingField, Matrix.mulVec]))
    have hpm0 : pm = 0 := Prod.ext hA0 hb0
    simp [hpm0] at hpm_s
  set μ := ∫ y in B_half, ‖wf pm y‖
  have hp_lb : ∀ p : P, μ * ‖p‖ ≤ ∫ y in B_half, ‖wf p y‖ := fun p => by
    by_cases hp : p = 0
    · rw [hp, norm_zero, mul_zero]
      exact setIntegral_nonneg isOpen_ball.measurableSet fun _ _ => norm_nonneg _
    · have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have h1 : μ ≤ ∫ y in B_half, ‖wf (‖p‖⁻¹ • p) y‖ :=
        hpm (by simp [norm_smul, inv_mul_cancel₀ hpn.ne'])
      have : ∫ y in B_half, ‖wf p y‖ = ‖p‖ * ∫ y in B_half, ‖wf (‖p‖⁻¹ • p) y‖ := by
        rw [← integral_const_mul]; congr 1; ext y
        have : wf p y = ‖p‖ • wf (‖p‖⁻¹ • p) y := by
          ext i
          change ∑ j, p.1 i j * y j + p.2 i =
            ‖p‖ * (∑ j, (‖p‖⁻¹ * p.1 i j) * y j + ‖p‖⁻¹ * p.2 i)
          simp_rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hpn.ne', one_mul]
        rw [this, norm_smul, Real.norm_of_nonneg hpn.le]
      rw [this]; nlinarith
  let v₁ : ℝ := volume.real (ball (0 : Eucl N) 1)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self one_pos⟩) measure_ball_lt_top.ne
  let α : ℝ := C₁ * v₁ / μ
  have hα : 0 < α := by positivity
  refine ⟨α * M₁, by positivity, fun Ω x₀ r R hΩ hconn hr hrR hsub1 hsub2 => ?_⟩
  have hbdd : Bornology.IsBounded Ω := isBounded_ball.subset hsub2
  have hκ_pos : 0 ≤ α * M₁ * (R / r) ^ (N + 1) * max 1 (1 / r) :=
    mul_nonneg (mul_nonneg (mul_nonneg hα.le (by positivity))
      (pow_nonneg (div_nonneg (lt_of_lt_of_le hr hrR).le hr.le) _))
      (le_trans zero_le_one (le_max_left _ _))
  refine (isLeast_bestConstant hΩ hbdd hconn).2 ⟨by linarith, fun u w hu hw => ?_⟩
  obtain ⟨A, b, hA, hae⟩ := (mem_kerSymGrad_iff hΩ hconn w).mp hw
  rw [tvSub_congr EventuallyEq.rfl hae]
  have hwi_Ω : IntegrableOn (killingField N A b) Ω volume :=
    ((((hwf_c (A, b)).continuousOn).integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set (Subset.trans hsub2 ball_subset_closedBall))
  have htri := tv_le_sub_l1 hΩ.measurableSet hu hwi_Ω
  let ζ : Eucl N → ℝ := fun x => χ₀ (r⁻¹ • (x - x₀))
  have hζ_cd : ContDiff ℝ ∞ ζ :=
    hχ₀_cd.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hζ_cs : HasCompactSupport ζ := hχ₀_cs.comp_homeomorph
    ((Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')))
  have hζ_ts : tsupport ζ ⊆ Ω := fun x hx => hsub1 (by
    have h1 : r⁻¹ • (x - x₀) ∈ tsupport (χ₀ : Eucl N → ℝ) := closure_minimal
      (s := Function.support ζ) (t := {y | r⁻¹ • (y - x₀) ∈ tsupport (χ₀ : Eucl N → ℝ)})
      (fun y hy => subset_tsupport _ hy)
      ((isClosed_tsupport _).preimage
        ((continuous_id.sub continuous_const).const_smul r⁻¹)) hx
    rw [χ₀.tsupport_eq, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr] at h1
    rw [mem_ball, dist_eq_norm]; have hr34 : χ₀.rOut = 3 / 4 := rfl; rw [hr34] at h1; linarith)
  have hζ_g : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M₁ / r := fun x => by
    have hd1 := ((hχ₀_cd.of_le le_top₁).differentiable
      one_ne_zero (r⁻¹ • (x - x₀))).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => r⁻¹ • (y - x₀))
        (r⁻¹ • ContinuousLinearMap.id ℝ (Eucl N)) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul r⁻¹
    have hdc : HasFDerivAt ζ _ x :=
      HasFDerivAt.comp (g := (χ₀ : Eucl N → ℝ)) (f := fun y : Eucl N => r⁻¹ • (y - x₀)) x hd1 hd2
    rw [hdc.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_pos hr]
    calc r⁻¹ * |fderiv ℝ (χ₀ : Eucl N → ℝ) (r⁻¹ • (x - x₀)) v|
        ≤ r⁻¹ * (M₁ * ‖v‖) := mul_le_mul_of_nonneg_left
          (le_trans ((fderiv ℝ (χ₀ : Eucl N → ℝ) _).le_opNorm v)
            (mul_le_mul_of_nonneg_right (le_trans (hM₀ _) (le_max_left _ _)) (norm_nonneg v)))
          (inv_pos.mpr hr).le
      _ = M₁ / r * ‖v‖ := by ring
  have hint_le := killingField_interior_l1_le hΩ (isCompact_closedBall x₀ (r / 2))
    (Subset.trans (closedBall_subset_ball (by linarith)) hsub1) hζ_cd hζ_cs hζ_ts
    (fun _ => χ₀.nonneg) (fun _ => χ₀.le_one)
    (fun x hx => χ₀.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
      rw [mem_closedBall, dist_eq_norm] at hx
      have hr12 : χ₀.rIn = 1 / 2 := rfl; rw [hr12]; linarith))
    (by positivity) hζ_g hu hA b (bdd_tvSub hΩ.measurableSet hu hwi_Ω)
  let p' : P := (r • A, killingField N A b x₀)
  have hkf_eq : ∀ y, killingField N A b (r • y + x₀) = wf p' y := fun y => by
    ext i
    change ∑ j, A i j * (r * y j + x₀ j) + b i =
      ∑ j, (r * A i j) * y j + (∑ j, A i j * x₀ j + b i)
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [show (∑ j, A i j * (r * y j)) = ∑ j, r * A i j * y j from
      Finset.sum_congr rfl fun _ _ => by ring, add_assoc]
  have hball_lb : r ^ N * μ * ‖p'‖ ≤ ∫ x in closedBall x₀ (r / 2), ‖killingField N A b x‖ := by
    refine le_trans ?_ (setIntegral_mono_set
      ((((hwf_c (A, b)).norm.continuousOn).integrableOn_compact (isCompact_closedBall x₀ (r / 2))))
      (Eventually.of_forall fun _ => norm_nonneg _) ball_subset_closedBall.eventuallyLE)
    have hcomp := (volume : Measure (Eucl N)).integral_comp_smul
      (fun z => (ball x₀ (r / 2)).indicator (fun x => ‖killingField N A b x‖) (z + x₀)) r
    have hfinr : Module.finrank ℝ (Eucl N) = N := by simp
    rw [smul_eq_mul, hfinr, abs_of_pos (inv_pos.mpr (pow_pos hr N)),
      integral_add_right_eq_self (fun x => (ball x₀ (r / 2)).indicator
        (fun q => ‖killingField N A b q‖) x),
      integral_indicator isOpen_ball.measurableSet] at hcomp
    have hlhs : ∫ y, (ball x₀ (r / 2)).indicator (fun x => ‖killingField N A b x‖) (r • y + x₀) =
        ∫ y in B_half, ‖wf p' y‖ := by
      rw [← integral_indicator isOpen_ball.measurableSet]
      congr 1; ext y
      have hiff : r • y + x₀ ∈ ball x₀ (r / 2) ↔ y ∈ B_half := by
        simp only [B_half, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero, norm_smul,
          Real.norm_eq_abs, abs_of_pos hr]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      by_cases hy : y ∈ B_half
      · rw [indicator_of_mem (hiff.mpr hy), indicator_of_mem hy, hkf_eq]
      · rw [indicator_of_notMem (fun h => hy (hiff.mp h)), indicator_of_notMem hy]
    rw [hlhs] at hcomp
    have hm := congrArg (r ^ N * ·) hcomp
    simp only [← mul_assoc, mul_inv_cancel₀ (pow_pos hr N).ne', one_mul] at hm
    refine (mul_assoc ..).trans_le ((?_ : _ ≤ r ^ N * _).trans_eq hm); gcongr; exact hp_lb p'
  have hvol_R : volume.real (ball x₀ R) = R ^ N * v₁ := by
    have hR0 : 0 < R := lt_of_lt_of_le hr hrR
    rw [Measure.real, show volume (ball x₀ R) = volume (ball (0 : Eucl N) R) by
        have : ball x₀ R = (fun z => z + x₀) '' ball (0 : Eucl N) R := by
          ext z; simp only [mem_ball, dist_eq_norm, sub_zero, mem_image]
          exact ⟨fun h => ⟨z - x₀, h, sub_add_cancel z x₀⟩, fun ⟨w, hw, he⟩ => by
            rw [← he, add_sub_cancel_right]; exact hw⟩
        rw [this, image_add_right, measure_preimage_add_right],
      show ball (0 : Eucl N) R = R • ball (0 : Eucl N) 1 by
        ext z; simp only [mem_smul_set_iff_inv_smul_mem₀ hR0.ne', mem_ball, dist_zero_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0)]
        rw [inv_mul_lt_iff₀ hR0, mul_one],
      Measure.addHaar_smul, show Module.finrank ℝ (Eucl N) = N by simp, abs_of_pos (pow_pos hR0 N),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hR0 N).le]; rfl
  have hΩ_ub : ∫ x in Ω, ‖killingField N A b x‖ ≤
      α * (R / r) ^ (N + 1) * ∫ x in closedBall x₀ (r / 2), ‖killingField N A b x‖ := by
    have hS1 : 1 ≤ R / r := (one_le_div hr).mpr hrR
    calc ∫ x in Ω, ‖killingField N A b x‖
        ≤ ∫ _ in Ω, C₁ * (R / r) * ‖p'‖ := setIntegral_mono_on hwi_Ω.norm
            (integrableOn_const (hs := hbdd.measure_lt_top.ne)) hΩ.measurableSet fun x hx => by
              have hxy : x = r • (r⁻¹ • (x - x₀)) + x₀ := by simp [smul_inv_smul₀ hr.ne']
              conv_lhs => rw [hxy, hkf_eq]
              refine hwf_bd p' _ (R / r) hS1 ?_
              have hlt : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hsub2 hx
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
              exact (div_le_div_iff_of_pos_right hr).mpr hlt.le
      _ ≤ C₁ * (R / r) * ‖p'‖ * (R ^ N * v₁) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, ← hvol_R]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub2)) (by positivity)
      _ = α * (R / r) ^ (N + 1) * (r ^ N * μ * ‖p'‖) := by
          dsimp [α]; rw [pow_succ, div_pow]
          field_simp [hμ.ne', hr.ne', (pow_pos hr N).ne']
      _ ≤ α * (R / r) ^ (N + 1) * ∫ x in closedBall x₀ (r / 2), ‖killingField N A b x‖ :=
          mul_le_mul_of_nonneg_left hball_lb (by positivity)
  have hRr_nn : 0 ≤ (R / r) ^ (N + 1) :=
    pow_nonneg (div_nonneg (lt_of_lt_of_le hr hrR).le hr.le) _
  have hαRr_nn : 0 ≤ α * (R / r) ^ (N + 1) := mul_nonneg hα.le hRr_nn
  have hαMRr_nn : 0 ≤ α * M₁ * (R / r) ^ (N + 1) :=
    mul_nonneg (mul_nonneg hα.le (le_trans zero_le_one (le_max_right _ _))) hRr_nn
  have h1 : α * (R / r) ^ (N + 1) ≤ α * M₁ * (R / r) ^ (N + 1) * max 1 (1 / r) := by
    have hM1 : 1 ≤ M₁ := le_max_right _ _
    have hm1 : 1 ≤ max 1 (1 / r) := le_max_left _ _
    calc α * (R / r) ^ (N + 1) = α * 1 * (R / r) ^ (N + 1) * 1 := by ring
      _ ≤ α * M₁ * (R / r) ^ (N + 1) * max 1 (1 / r) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hα.le)
            hRr_nn) hm1 zero_le_one hαMRr_nn
  have h2 : α * (R / r) ^ (N + 1) * (M₁ / r) ≤
      1 + α * M₁ * (R / r) ^ (N + 1) * max 1 (1 / r) := by
    have : α * (R / r) ^ (N + 1) * (M₁ / r) ≤ α * M₁ * (R / r) ^ (N + 1) * max 1 (1 / r) := by
      rw [show α * (R / r) ^ (N + 1) * (M₁ / r) = α * M₁ * (R / r) ^ (N + 1) * (1 / r) by ring]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hαMRr_nn
    linarith
  have hsub_nn := tvSub_nn (bdd_tvSub hΩ.measurableSet hu hwi_Ω)
  have hl1_nn := l1Norm_nonneg N Ω u
  have hcomb := le_trans hΩ_ub (mul_le_mul_of_nonneg_left hint_le hαRr_nn)
  nlinarith

/-- Every open Euclidean ball `ball x₀ r ⊂ ℝ^N` (`N ≥ 1`, `r > 0`) is a smooth bounded domain. -/
lemma isSmoothBoundedDomain_ball {N : ℕ} (hN : 1 ≤ N) (x₀ : Eucl N) {r : ℝ} (hr : 0 < r) :
    IsSmoothBoundedDomain N (ball x₀ r) := by
  have _ := hN
  refine ⟨isOpen_ball, isBounded_ball, ⟨⟨x₀, mem_ball_self hr⟩, (convex_ball x₀ r).isPreconnected⟩,
    fun p hp => ?_⟩
  rw [frontier_ball x₀ hr.ne', mem_sphere, dist_eq_norm] at hp
  let g : Eucl N → ℝ := fun x => ∑ i : Fin N, (x i - x₀ i) ^ 2 - r ^ 2
  have hsum_eq : ∀ x : Eucl N, ∑ i : Fin N, (x i - x₀ i) ^ 2 = ‖x - x₀‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨univ, g, isOpen_univ, mem_univ p,
    (ContDiff.sum fun i _ => ((eproj N i).contDiff.sub
      contDiff_const).pow 2).sub contDiff_const, ?_, ?_⟩
  · intro h0
    have hd : HasFDerivAt g
        (∑ i : Fin N, (2 * (p i - x₀ i)) • (eproj N i)) p :=
      (HasFDerivAt.fun_sum fun i _ =>
        (((eproj N i).hasFDerivAt (x := p).sub_const (x₀ i)).pow 2).congr_fderiv
          (by ext v; simp [smul_eq_mul])).sub_const (r ^ 2)
    have happ : ∑ i : Fin N, 2 * (p i - x₀ i) * (p i - x₀ i) = 0 := by
      simpa [smul_eq_mul] using
        congrFun (congrArg DFunLike.coe (hd.fderiv.symm.trans h0)) (p - x₀)
    have : ∑ i : Fin N, 2 * (p i - x₀ i) * (p i - x₀ i) = 2 * r ^ 2 := by
      rw [show (∑ i : Fin N, 2 * (p i - x₀ i) * (p i - x₀ i)) =
          2 * ∑ i : Fin N, (p i - x₀ i) ^ 2 by rw [Finset.mul_sum]; congr 1; ext i; ring,
        hsum_eq, hp]
    linarith [sq_pos_of_pos hr]
  · ext x; simp only [inter_univ, mem_ball, dist_eq_norm, g, hsum_eq, mem_univ, true_and]
    change ‖x - x₀‖ < r ↔ ‖x - x₀‖ ^ 2 - r ^ 2 < 0
    rw [sub_lt_zero]; exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm

/-- **Theorem 6d (Exact Range of `C*(Ω)` Across Euclidean Balls and Smooth Bounded Domains)**:
In every dimension `N ≥ 1`, as `r` ranges over `(0, ∞)`, `{C*(B(0, r)) : r > 0} = (2, ∞)`, and as
`Ω` ranges over all smooth bounded connected open domains in `ℝ^N`, `{C*(Ω)} = (2, ∞)`. -/
theorem range_bestConstant_ball {N : ℕ} (hN : 1 ≤ N) :
    {C : ℝ | ∃ r : ℝ, 0 < r ∧ C = bestConstant N (ball (0 : Eucl N) r)} = Ioi 2 := by
  let B₁ : Set (Eucl N) := ball (0 : Eucl N) 1
  have hsm : ∀ r : ℝ, 0 < r → r • B₁ = ball (0 : Eucl N) r := fun r hr => by
    ext x; simp only [B₁, mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_ball, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [inv_mul_lt_iff₀ hr, mul_one]
  have hconn : IsConnected B₁ := ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball 0 1).isPreconnected⟩
  ext C; constructor
  · rintro ⟨r, hr, rfl⟩
    exact two_lt_bestConstant hN isOpen_ball isBounded_ball ⟨0, mem_ball_self hr⟩
      ⟨_, (isLeast_bestConstant isOpen_ball isBounded_ball
        ⟨⟨0, mem_ball_self hr⟩, (convex_ball 0 r).isPreconnected⟩).1⟩
  · intro hC; rw [mem_Ioi] at hC
    have hΛ := (affineConstant_le_mul_bestConstant_smul hN isOpen_ball isBounded_ball hconn
      one_pos).1
    have hlt_lim := tendsto_bestConstant_smul_atTop hN isOpen_ball isBounded_ball hconn
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlt_lim ((C - 2) / 2) (by linarith)
    let r₂ : ℝ := max R 1
    have hr₂ : 0 < r₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hC_r₂ : bestConstant N (r₂ • B₁) < C := by
      have := hR r₂ (le_max_left _ _); rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    let r₁ : ℝ := min (r₂ / 2) (affineConstant N B₁ / (C + 1))
    have hr₁ : 0 < r₁ := lt_min (half_pos hr₂) (by positivity)
    have hC_r₁ : C < bestConstant N (r₁ • B₁) := by
      have h1 := (affineConstant_le_mul_bestConstant_smul hN isOpen_ball isBounded_ball
        hconn hr₁).2
      have h2 : r₁ ≤ affineConstant N B₁ / (C + 1) := min_le_right _ _
      rw [le_div_iff₀ (by linarith)] at h2
      have h3 : r₁ * (C + 1) ≤ r₁ * bestConstant N (r₁ • B₁) := le_trans h2 h1
      have : C + 1 ≤ bestConstant N (r₁ • B₁) :=
        le_of_mul_le_mul_left (by linarith) hr₁
      linarith
    have hr12 : r₁ ≤ r₂ := le_trans (min_le_left _ _) (by linarith)
    have hcont : ContinuousOn (fun r : ℝ => bestConstant N (r • B₁)) (Icc r₁ r₂) :=
      (continuousOn_bestConstant_smul isOpen_ball isBounded_ball hconn).mono
        fun r hr => lt_of_lt_of_le hr₁ hr.1
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hr12 hcont ⟨hC_r₂.le, hC_r₁.le⟩
    exact ⟨r, lt_of_lt_of_le hr₁ hr_mem.1,
      (congrArg (bestConstant N) (hsm r (lt_of_lt_of_le hr₁ hr_mem.1))).symm ▸ hr_eq.symm⟩

/-- Exact range `{C*(Ω) : Ω smooth bounded domain in ℝ^N} = (2, ∞)` for every `N ≥ 1`. -/
theorem range_bestConstant_smoothDomain {N : ℕ} (hN : 1 ≤ N) :
    {C : ℝ | ∃ Ω : Set (Eucl N), IsSmoothBoundedDomain N Ω ∧ C = bestConstant N Ω} = Ioi 2 := by
  ext C; constructor
  · rintro ⟨Ω, ⟨hopen, hbdd, hconn, _⟩, rfl⟩
    exact two_lt_bestConstant hN hopen hbdd hconn.nonempty
      ⟨_, (isLeast_bestConstant hopen hbdd hconn).1⟩
  · intro hC
    rw [← range_bestConstant_ball hN] at hC
    rcases hC with ⟨r, hr, rfl⟩
    exact ⟨ball 0 r, isSmoothBoundedDomain_ball hN 0 hr, rfl⟩

/-- **Theorem 8e (Fixed-Area Unboundedness Across Smooth Planar Domains)**:
For every `M ∈ ℝ`, there exists a smooth bounded connected open domain `Ω ⊂ ℝ^2` (an explicit
area-preserving smooth ellipse) with `volume.real Ω = 1` and `bestConstant 2 Ω > M`. Thus fixing
Lebesgue area does not bound `C*(Ω)` from above: aspect-ratio degeneration forces `C*(Ω) → ∞`. -/
theorem fixedArea_smoothDomains_unbounded (M : ℝ) :
    ∃ Ω : Set (Eucl 2), IsSmoothBoundedDomain 2 Ω ∧ volume.real Ω = 1 ∧
      M < bestConstant 2 Ω := by
  let a : ℝ := max M 1 + 1
  have ha : 1 < a := by dsimp [a]; linarith [le_max_right M 1]
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let R : ℝ := 1 / Real.sqrt Real.pi
  have hR : 0 < R := div_pos one_pos (Real.sqrt_pos.mpr Real.pi_pos)
  let T : Eucl 2 ≃ₜ Eucl 2 :=
    { toFun := fun z => vec2 (a * z 0) (a⁻¹ * z 1)
      invFun := fun x => vec2 (a⁻¹ * x 0) (a * x 1)
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ ha0.ne', mul_inv_cancel₀ ha0.ne']
      right_inv := fun x => by
        ext i; fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ ha0.ne', mul_inv_cancel₀ ha0.ne']
      continuous_toFun := ((cd_eucl (n := ∞)).mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul (eproj 2 0).contDiff
        · exact contDiff_const.mul (eproj 2 1).contDiff).continuous
      continuous_invFun := ((cd_eucl (n := ∞)).mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul (eproj 2 0).contDiff
        · exact contDiff_const.mul (eproj 2 1).contDiff).continuous }
  let Ω : Set (Eucl 2) := T '' ball (0 : Eucl 2) R
  have hmem : ∀ x : Eucl 2, x ∈ Ω ↔ (a⁻¹ * x 0) ^ 2 + (a * x 1) ^ 2 < R ^ 2 := fun x => by
    change x ∈ T '' ball 0 R ↔ _
    rw [show (x ∈ T '' ball 0 R) ↔ T.symm x ∈ ball 0 R from
      ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨T.symm x, h, T.apply_symm_apply x⟩⟩,
      mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR.le, nsq2]; simp [T]
  have hopen : IsOpen Ω := T.isOpenMap _ isOpen_ball
  have hbdd : Bornology.IsBounded Ω := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨a * R, fun x hx => by
      rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        nsq2]
      have h := (hmem x).mp hx
      have h1 : x 0 ^ 2 ≤ a ^ 2 * (a⁻¹ * x 0) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow, one_mul]
      have h2 : x 1 ^ 2 ≤ a ^ 2 * (a * x 1) ^ 2 := by
        have : 1 ≤ a ^ 4 := one_le_pow₀ ha.le
        calc x 1 ^ 2 = 1 * x 1 ^ 2 := (one_mul _).symm
          _ ≤ a ^ 4 * x 1 ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = a ^ 2 * (a * x 1) ^ 2 := by ring
      nlinarith [sq_pos_of_pos ha0]⟩
  have hconn : IsConnected Ω := by
    have hbc : IsConnected (ball (0 : Eucl 2) R) :=
      ⟨⟨0, mem_ball_self hR⟩, (convex_ball (0 : Eucl 2) R).isPreconnected⟩
    exact hbc.image T T.continuous.continuousOn
  have hsmooth : IsSmoothBoundedDomain 2 Ω := by
    refine ⟨hopen, hbdd, hconn, fun p hp => ?_⟩
    let g : Eucl 2 → ℝ := fun x => (a⁻¹ * x 0) ^ 2 + (a * x 1) ^ 2 - R ^ 2
    have hgc : ContDiff ℝ ∞ g :=
      (((contDiff_const.mul (eproj 2 0).contDiff).pow 2).add
        ((contDiff_const.mul (eproj 2 1).contDiff).pow 2)).sub
        contDiff_const
    have hgp : g p = 0 := le_antisymm
      (by have hcl : closure Ω ⊆ {x | g x ≤ 0} := closure_minimal
            (fun x hx => by dsimp [g]; linarith [(hmem x).mp hx])
            (isClosed_le hgc.continuous continuous_const)
          exact hcl hp.1)
      (by have hp2 : p ∉ interior Ω := hp.2
          rw [hopen.interior_eq] at hp2
          by_contra hlt; exact hp2 ((hmem p).mpr (by dsimp [g] at hlt; linarith)))
    refine ⟨univ, g, isOpen_univ, mem_univ p, hgc, fun h0 => ?_, by
      ext x; simp only [inter_univ, hmem, mem_univ, true_and, g]; exact sub_lt_zero.symm⟩
    have hd : HasFDerivAt g
        ((2 * a⁻¹ ^ 2 * p 0) • (eproj 2 0) +
          (2 * a ^ 2 * p 1) • (eproj 2 1)) p :=
      (HasFDerivAt.add
        (((((eproj 2 0).hasFDerivAt (x := p)).const_mul
          a⁻¹).pow 2).congr_fderiv (by ext v; simp [smul_eq_mul]; ring))
        (((((eproj 2 1).hasFDerivAt (x := p)).const_mul
          a).pow 2).congr_fderiv (by ext v; simp [smul_eq_mul]; ring))).sub_const _
    have happ : 2 * (a ^ 2)⁻¹ * p 0 * p 0 + 2 * a ^ 2 * p 1 * p 1 = 0 := by
      simpa using congrFun (congrArg DFunLike.coe (hd.fderiv.symm.trans h0)) p
    have : 2 * ((a⁻¹ * p 0) ^ 2 + (a * p 1) ^ 2) = 0 := by
      have hrew : 2 * ((a⁻¹ * p 0) ^ 2 + (a * p 1) ^ 2) =
        2 * (a ^ 2)⁻¹ * p 0 * p 0 + 2 * a ^ 2 * p 1 * p 1 := by rw [← inv_pow]; ring
      rw [hrew]; exact happ
    dsimp [g] at hgp; linarith [sq_pos_of_pos hR]
  have hvol : volume.real Ω = 1 := by
    let hmp : MeasurePreserving (fun q : ℝ × ℝ => vec2 q.1 q.2) (volume.prod volume) volume :=
      (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
    have hmpT : MeasurePreserving T volume volume := by
      refine ⟨T.continuous.measurable, ?_⟩
      let S : ℝ × ℝ → ℝ × ℝ := fun q => (a * q.1, a⁻¹ * q.2)
      have hS : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
        ⟨(measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd), by
          symm; refine Measure.prod_eq fun s t hs ht => ?_
          have hSm : Measurable S :=
            (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
          rw [Measure.map_apply hSm (hs.prod ht)]
          have hpre : S ⁻¹' (s ×ˢ t) = (a⁻¹ • s) ×ˢ (a • t) := by
            ext ⟨x, y⟩; simp [S, mem_smul_set_iff_inv_smul_mem₀ ha0.ne',
              mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha0.ne')]
          rw [hpre, Measure.prod_prod, Measure.addHaar_smul, Measure.addHaar_smul,
            Module.finrank_self, pow_one, pow_one, abs_of_pos (inv_pos.mpr ha0), abs_of_pos ha0]
          calc ENNReal.ofReal a⁻¹ * volume s * (ENNReal.ofReal a * volume t)
              = (ENNReal.ofReal a⁻¹ * ENNReal.ofReal a) * (volume s * volume t) := by ring
            _ = volume s * volume t := by
                rw [← ENNReal.ofReal_mul (inv_pos.mpr ha0).le, inv_mul_cancel₀ ha0.ne',
                  ENNReal.ofReal_one, one_mul]⟩
      have hcomm : (T : Eucl 2 → Eucl 2) ∘ (fun q : ℝ × ℝ => vec2 q.1 q.2) =
          (fun q : ℝ × ℝ => vec2 q.1 q.2) ∘ S := by ext ⟨x, y⟩ i; fin_cases i <;> simp [T, S]
      calc Measure.map T volume
          = Measure.map T (Measure.map (fun q : ℝ × ℝ => vec2 q.1 q.2) (volume.prod volume)) := by
            rw [hmp.map_eq]
        _ = Measure.map ((fun q : ℝ × ℝ => vec2 q.1 q.2) ∘ S) (volume.prod volume) := by
            rw [Measure.map_map T.continuous.measurable hmp.measurable, hcomm]
        _ = volume := by rw [← Measure.map_map hmp.measurable hS.measurable, hS.map_eq, hmp.map_eq]
    have hv : volume Ω = volume (ball (0 : Eucl 2) R) := by
      have h1 := hmpT.measure_preimage hopen.nullMeasurableSet
      rw [show T ⁻¹' Ω = ball 0 R from T.preimage_image _] at h1
      exact h1.symm
    rw [Measure.real, hv, EuclideanSpace.volume_ball_fin_two]
    simp [R, ENNReal.toReal_ofReal Real.pi_nonneg,
      Real.sq_sqrt Real.pi_pos.le, Real.pi_pos.ne']
  refine ⟨Ω, hsmooth, hvol, ?_⟩
  set C := bestConstant 2 Ω
  have hC_mem : C ∈ admissibleConstants 2 Ω := (isLeast_bestConstant hopen hbdd hconn).1
  obtain ⟨hu, hw, htv, hsub⟩ := affine_isBV_and_norms hopen hbdd (vec2 0 1) 0
  have hin := hC_mem.2 _ _ hu hw
  have hbn : ‖vec2 0 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, nsq2, vec2_zero, vec2_one]; norm_num
  have hR_lt1 : R < 1 := by
    dsimp [R]; rw [div_lt_one (Real.sqrt_pos.mpr Real.pi_pos)]
    exact Real.lt_sqrt_of_sq_lt (by linarith [Real.two_le_pi])
  have hl1_le : l1Norm 2 Ω (fun x => inner ℝ (vec2 0 1) x + 0) ≤ 1 / a := by
    unfold l1Norm
    calc ∫ x in Ω, |inner ℝ (vec2 0 1) x + 0|
        ≤ ∫ _ in Ω, (1 / a : ℝ) := setIntegral_mono_on hu.1.abs
            (integrableOn_const (hs := hbdd.measure_lt_top.ne)) hopen.measurableSet fun x hx => by
              have h := (hmem x).mp hx
              have h1 : (a * x 1) ^ 2 ≤ 1 := by
                have := (sq_lt_sq₀ hR.le zero_le_one).mpr hR_lt1
                nlinarith [sq_nonneg (a⁻¹ * x 0)]
              have h2 : a * |x 1| ≤ 1 := by
                rw [← abs_of_pos ha0, ← abs_mul]
                exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
              have hfn : |inner ℝ (vec2 0 1) x + 0| = |x 1| := by
                rw [add_zero, inn2, vec2_zero, vec2_one]; congr 1; ring
              rw [hfn, le_div_iff₀' ha0]; exact h2
      _ = 1 / a := by rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
  rw [htv, hbn, one_mul, hvol, hsub, zero_add] at hin
  have h1 : (1 : ℝ) ≤ C * (1 / a) := le_trans hin (mul_le_mul_of_nonneg_left hl1_le hC_mem.1)
  have hCa : a ≤ C := by
    have := mul_le_mul_of_nonneg_right h1 ha0.le
    rwa [one_mul, mul_assoc, one_div_mul_cancel ha0.ne', mul_one] at this
  have hm1 : M ≤ max M 1 := le_max_left M 1
  have ha_eq : a = max M 1 + 1 := rfl
  linarith

/-! ### Section 7: Exact One-Dimensional Phase Transition and Loss of Compactness -/

/-- The centered 1D open interval `(-L / 2, L / 2) ⊂ ℝ^1`. -/
def cInt1D (L : ℝ) : Set (Eucl 1) :=
  {x : Eucl 1 | x 0 ∈ Ioo (-(L / 2)) (L / 2)}

/-- One-coordinate constructor for `Eucl 1 = ℝ^1`. -/
noncomputable def vec1 (t : ℝ) : Eucl 1 :=
  (toE 1) (fun _ => t)

@[simp] lemma vec1_zero (t : ℝ) : vec1 t 0 = t := rfl

lemma isOpen_openInterval1D (L : ℝ) : IsOpen (openInterval1D L) :=
  isOpen_Ioo.preimage (eproj 1 0).continuous

lemma isOpen_cI1 (L : ℝ) : IsOpen (cInt1D L) :=
  isOpen_Ioo.preimage (eproj 1 0).continuous

lemma int_cI1 {L : ℝ} {f : Eucl 1 → ℝ} :
    ∫ x in cInt1D L, f x = ∫ t in Ioo (-(L / 2)) (L / 2), f (vec1 t) := by
  let e : Eucl 1 ≃ᵐ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e.symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e.symm ⁻¹' cInt1D L = Ioo (-(L / 2)) (L / 2) := by
    ext t; rfl
  have h := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f (cInt1D L)
  rw [hpre] at h; exact h.symm

private lemma iTrap_props {L : ℝ} (hL : 0 < L) :
    let C := intervalBestConst L
    let h := max (L / 2 - (C - 1) / C) 0
    2 < C ∧ 0 ≤ h ∧ h < L / 2 ∧
      (∀ η : Eucl 1 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ z in cInt1D L,
          min (C - 1) (C * (L / 2 - |z 0|)) * fderiv ℝ η z (stdBasis 1 0) =
          -∫ z in cInt1D L,
            (if h < z 0 then -C else if z 0 < -h then C else 0) * η z) ∧
      ∫ z in cInt1D L, min (C - 1) (C * (L / 2 - |z 0|)) = L := by
  intro C h
  have hC2 : 2 < C := by
    dsimp only [C, intervalBestConst]
    by_cases hle : L ≤ 4 / 3
    · rw [if_pos hle]; rw [lt_div_iff₀ hL]; linarith
    · rw [if_neg hle]; have hL1 : 0 < L - 1 := by linarith
      have : 1 < Real.sqrt (L / (L - 1)) := by
        have h1lt : 1 < L / (L - 1) := (one_lt_div hL1).mpr (by linarith)
        simpa using Real.sqrt_lt_sqrt zero_le_one h1lt
      linarith
  have hC0 : 0 < C := by linarith
  have hC1 : 0 < C - 1 := by linarith
  have hh0 : 0 ≤ h := le_max_right _ _
  have hhL : h < L / 2 := max_lt (by have hq : 0 < (C - 1) / C := div_pos hC1 hC0; linarith)
    (half_pos hL)
  let p : ℝ → ℝ := fun t => min (C - 1) (C * (L / 2 - |t|))
  let g : ℝ → ℝ := fun t => if h < t then -C else if t < -h then C else 0
  have hp_val : ∀ t : ℝ, h ≤ |t| → |t| ≤ L / 2 → p t = C * (L / 2 - |t|) := fun t h1 _ => by
    dsimp only [p]; refine min_eq_right ?_
    by_cases hle : L ≤ 4 / 3
    · have hCL : 4 = C * L := by
        dsimp only [C, intervalBestConst]; rw [if_pos hle]; field_simp [hL.ne']
      have : C * (L / 2) ≤ C - 1 := by nlinarith
      nlinarith [abs_nonneg t]
    · have : L / 2 - (C - 1) / C ≤ |t| := le_trans (le_max_left _ _) h1
      have : L / 2 - |t| ≤ (C - 1) / C := by linarith
      have := mul_le_mul_of_nonneg_left this hC0.le
      rwa [mul_div_cancel₀ _ hC0.ne'] at this
  have hp_mid : ∀ t : ℝ, |t| ≤ h → 0 < h → p t = C - 1 := fun t h1 hhp => by
    dsimp only [p]; refine min_eq_left ?_
    have hhe : h = L / 2 - (C - 1) / C := max_eq_left_iff.mpr (by
      by_contra hn; simp [h, max_eq_right (not_le.mp hn).le] at hhp)
    have : (C - 1) / C ≤ L / 2 - |t| := by linarith
    have := mul_le_mul_of_nonneg_left this hC0.le
    rwa [mul_div_cancel₀ _ hC0.ne'] at this
  have hp_end : p (L / 2) = 0 ∧ p (-(L / 2)) = 0 := by
    have h1 : p (L / 2) = C * (L / 2 - |L / 2|) :=
      hp_val (L / 2) (by rw [abs_of_pos (half_pos hL)]; exact hhL.le)
        (by rw [abs_of_pos (half_pos hL)])
    have h2 : p (-(L / 2)) = C * (L / 2 - |-(L / 2)|) :=
      hp_val (-(L / 2)) (by rw [abs_neg, abs_of_pos (half_pos hL)]; exact hhL.le)
        (by rw [abs_neg, abs_of_pos (half_pos hL)])
    rw [h1, h2, abs_neg, abs_of_pos (half_pos hL), sub_self, mul_zero]; exact ⟨rfl, rfl⟩
  have hibp : ∀ η : Eucl 1 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z in cInt1D L, p (z 0) * fderiv ℝ η z (stdBasis 1 0) =
        -∫ z in cInt1D L, g (z 0) * η z := by
    intro η hη _
    rw [int_cI1, int_cI1]
    let q : ℝ → ℝ := fun t => η (vec1 t)
    have hq_cd : ContDiff ℝ 1 q := (hη.of_le le_top₁).comp
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id))
    have hq_d : ∀ t : ℝ, HasDerivAt q (fderiv ℝ η (vec1 t) (stdBasis 1 0)) t := fun t => by
      have hv : HasDerivAt vec1 (stdBasis 1 0) t := by
        have hp : HasDerivAt (fun r : ℝ => fun _ : Fin 1 => r) (Pi.single 0 (1 : ℝ)) t :=
          hasDerivAt_pi.mpr fun i => by
            rw [Subsingleton.elim i 0]; simpa using hasDerivAt_id' t
        exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt
          ).comp_hasDerivAt t hp
      exact ((hη.of_le le_top₁).differentiable one_ne_zero
        (vec1 t)).hasFDerivAt.comp_hasDerivAt t hv
    have hp_cont : Continuous p := continuous_const.min
      (continuous_const.mul (continuous_const.sub continuous_abs))
    have hq'_cont : Continuous (fun t => fderiv ℝ η (vec1 t) (stdBasis 1 0)) :=
      (((hη.of_le le_top₁).continuous_fderiv one_ne_zero).comp
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun _ => continuous_id))).clm_apply continuous_const
    have hg_ii : ∀ a b, IntervalIntegrable (fun t => g t * q t) volume a b := fun a b =>
      bdd_mul_ii hC0.le (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const)) hq_cd.continuous a b
        fun t _ => by split_ifs <;> simp [abs_of_pos hC0, hC0.le]
    have hpq_ii : ∀ a b, IntervalIntegrable (fun t => p t * fderiv ℝ η (vec1 t) (stdBasis 1 0))
        volume a b := fun a b => (hp_cont.mul hq'_cont).intervalIntegrable a b
    have hseg1 : ∫ t in (-(L / 2))..(-h),
        (p t * fderiv ℝ η (vec1 t) (stdBasis 1 0) + g t * q t) = p (-h) * q (-h) := by
      rw [seg_ibp (by linarith) (P := fun t => C * (L / 2 + t)) (P' := fun _ => C)
        (fun t => (((hasDerivAt_id' t).const_add (L / 2)).const_mul C).congr_deriv (by ring))
        (continuous_const.mul (continuous_const.add continuous_id)) continuous_const
        hq_d hq_cd.continuous hq'_cont fun t ht => by
          have hn : t < 0 := lt_of_lt_of_le ht.2 (neg_nonpos.mpr hh0)
          refine ⟨by rw [hp_val t (by rw [abs_of_neg hn]; linarith [ht.2])
            (by rw [abs_of_neg hn]; linarith [ht.1]), abs_of_neg hn]; ring,
            by dsimp only [g]; rw [if_neg (by linarith [ht.2]), if_pos ht.2]⟩,
        hp_val (-h) (by rw [abs_neg, abs_of_nonneg hh0])
          (by rw [abs_neg, abs_of_nonneg hh0]; exact hhL.le),
        abs_neg, abs_of_nonneg hh0]; ring
    have hseg2 : ∫ t in (-h)..h,
        (p t * fderiv ℝ η (vec1 t) (stdBasis 1 0) + g t * q t) =
        p h * q h - p (-h) * q (-h) := by
      rcases eq_or_lt_of_le hh0 with hhz | hhp
      · simp [← hhz]
      · rw [seg_ibp (by linarith) (P := fun _ => C - 1) (P' := fun _ => 0)
          (fun t => hasDerivAt_const t (C - 1)) continuous_const continuous_const
          hq_d hq_cd.continuous hq'_cont fun t ht =>
            ⟨hp_mid t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) hhp,
             by dsimp only [g]; rw [if_neg (not_lt.mpr ht.2.le), if_neg (not_lt.mpr ht.1.le)]⟩,
          hp_mid h (by rw [abs_of_pos hhp]) hhp, hp_mid (-h) (by rw [abs_neg, abs_of_pos hhp]) hhp]
    have hseg3 : ∫ t in h..(L / 2),
        (p t * fderiv ℝ η (vec1 t) (stdBasis 1 0) + g t * q t) = -(p h * q h) := by
      rw [seg_ibp hhL.le (P := fun t => C * (L / 2 - t)) (P' := fun _ => -C)
        (fun t => (((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id' t)).const_mul C).congr_deriv
          (by ring))
        (continuous_const.mul (continuous_const.sub continuous_id)) continuous_const
        hq_d hq_cd.continuous hq'_cont fun t ht => by
          have hp0 : 0 < t := lt_of_le_of_lt hh0 ht.1
          exact ⟨by rw [hp_val t (by rw [abs_of_pos hp0]; exact ht.1.le)
            (by rw [abs_of_pos hp0]; exact ht.2.le), abs_of_pos hp0],
            by dsimp only [g]; rw [if_pos ht.1]⟩,
        hp_val h (by rw [abs_of_nonneg hh0]) (by rw [abs_of_nonneg hh0]; exact hhL.le),
        abs_of_nonneg hh0]; ring
    have hsum : ∫ t in (-(L / 2))..(L / 2),
        (p t * fderiv ℝ η (vec1 t) (stdBasis 1 0) + g t * q t) = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hpq_ii _ _).add (hg_ii _ _)) ((hpq_ii (h) (L / 2)).add (hg_ii h (L / 2))),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((hpq_ii _ _).add (hg_ii _ _)) ((hpq_ii (-h) h).add (hg_ii (-h) h)),
        hseg1, hseg2, hseg3]; ring
    rw [intervalIntegral.integral_add (hpq_ii _ _) (hg_ii _ _)] at hsum
    simp only [vec1_zero, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -(L / 2) ≤ L / 2 by linarith)]
    change ∫ t in (-(L / 2))..(L / 2), p t * fderiv ℝ η (vec1 t) (stdBasis 1 0) =
      -∫ t in (-(L / 2))..(L / 2), g t * q t
    linarith
  have hmass : ∫ z in cInt1D L, p (z 0) = L := by
    rw [int_cI1]
    simp only [vec1_zero, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -(L / 2) ≤ L / 2 by linarith)]
    have hp_cont : Continuous p := continuous_const.min
      (continuous_const.mul (continuous_const.sub continuous_abs))
    have hev : ∫ t in (-(L / 2))..(L / 2), p t = 2 * ∫ t in (0 : ℝ)..(L / 2), p t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable (-(L / 2)) 0) (hp_cont.intervalIntegrable 0 (L / 2))]
      have hc := intervalIntegral.integral_comp_neg p (a := 0) (b := L / 2)
      simp only [p, abs_neg, neg_zero] at hc; linarith
    rw [hev, ← intervalIntegral.integral_add_adjacent_intervals
      (hp_cont.intervalIntegrable 0 h) (hp_cont.intervalIntegrable h (L / 2))]
    have hi2 : ∫ t in h..(L / 2), p t = C * (L / 2 - h) ^ 2 / 2 := by
      have hcg : EqOn p (fun t => C * (L / 2 - t)) (uIcc h (L / 2)) := fun t ht => by
        rw [uIcc_of_le hhL.le] at ht
        have ht0 : 0 ≤ t := le_trans hh0 ht.1
        rw [hp_val t (by rw [abs_of_nonneg ht0]; exact ht.1)
          (by rw [abs_of_nonneg ht0]; exact ht.2), abs_of_nonneg ht0]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -C * (L / 2 - t) ^ 2 / 2) (f' := fun t => C * (L / 2 - t))
        (fun t _ => (((((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id' t)).pow 2).const_mul
          (-C)).div_const 2).congr_deriv (by simp only [Pi.sub_apply]; ring))
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable h (L / 2))
      rw [intervalIntegral.integral_congr hcg, hftc]
      ring
    by_cases hle : L ≤ 4 / 3
    · have hC_eq : C = 4 / L := by simp [C, intervalBestConst, hle]
      have hh_eq : h = 0 := max_eq_right (by
        rw [sub_nonpos, div_le_div_iff₀ (by norm_num) hC0, hC_eq]
        field_simp [hL.ne']; linarith)
      rw [hi2, hh_eq, intervalIntegral.integral_same, zero_add, hC_eq]
      field_simp [hL.ne']; ring
    · have hgt : 4 / 3 < L := not_le.mp hle
      have hL1 : 0 < L - 1 := by linarith
      have hC_eq : C = 1 + Real.sqrt (L / (L - 1)) := by simp [C, intervalBestConst, hle]
      have hC_sq : (C - 1) ^ 2 = L / (L - 1) := by
        rw [hC_eq, add_sub_cancel_left, Real.sq_sqrt (by positivity)]
      have hhh_pos : 0 < L / 2 - (C - 1) / C := by
        rw [sub_pos, div_lt_div_iff₀ hC0 (by norm_num)]
        have : (2 - L) * (C - 1) < L := by
          rcases le_or_gt 2 L with h2 | h2
          · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) hC1.le) hL
          · have hsq : ((2 - L) * (C - 1)) ^ 2 < L ^ 2 := by
              rw [mul_pow, hC_sq, ← mul_div_assoc, div_lt_iff₀ hL1]; nlinarith
            exact lt_of_pow_lt_pow_left₀ 2 hL.le hsq
        linarith
      have hh_eq : h = L / 2 - (C - 1) / C := max_eq_left hhh_pos.le
      have hi1 : ∫ t in (0 : ℝ)..h, p t = (C - 1) * h := by
        have hcg : EqOn p (fun _ => C - 1) (uIcc 0 h) := fun t ht => by
          rw [uIcc_of_le hh0] at ht
          exact hp_mid t (by rw [abs_of_nonneg ht.1]; exact ht.2) (hh_eq ▸ hhh_pos)
        rw [intervalIntegral.integral_congr hcg,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      rw [hi1, hi2, hh_eq]
      have hrel : (L - 1) * (C - 1) ^ 2 = L := by rw [hC_sq, mul_div_cancel₀ _ hL1.ne']
      field_simp [hC0.ne']; nlinarith
  exact ⟨hC2, hh0, hhL, hibp, hmass⟩

/-- **Theorem 7 (Exact One-Dimensional Phase Transition for All `L > 0`)**:
For every `L > 0`, the best constant on the open interval `(0, L) ⊂ ℝ^1` is
`C*((0, L)) = 4 / L` if `L ≤ 4 / 3`, and `C*((0, L)) = 1 + √(L / (L - 1))` if `L > 4 / 3`. -/
theorem isLeast_interval {L : ℝ} (hL : 0 < L) :
    IsLeast (admissibleConstants 1 (openInterval1D L)) (intervalBestConst L) := by
  let c₀ : Eucl 1 := vec1 (L / 2)
  have himg : (fun z : Eucl 1 => (LinearIsometryEquiv.refl ℝ (Eucl 1)) z + c₀) ''
      cInt1D L = openInterval1D L := by
    ext x; constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      change 0 < z 0 + L / 2 ∧ z 0 + L / 2 < L; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨x - c₀, ?_, sub_add_cancel x c₀⟩
      change -(L / 2) < x 0 - L / 2 ∧ x 0 - L / 2 < L / 2; exact ⟨by linarith, by linarith⟩
  rw [← himg, admissibleConstants_isometry_eq (LinearIsometryEquiv.refl ℝ (Eucl 1)) c₀
    (cInt1D L) (isOpen_cI1 L)]
  let I := cInt1D L
  let C := intervalBestConst L
  let h := max (L / 2 - (C - 1) / C) 0
  obtain ⟨hC2, hh0, hhL, hibp, hmass⟩ := iTrap_props hL
  have hC0 : 0 < C := by linarith
  have hC1 : 0 < C - 1 := by linarith
  have hI_open : IsOpen I := isOpen_cI1 L
  have hI_sub : I ⊆ closedBall (0 : Eucl 1) L := fun z ⟨h1, h2⟩ => by
    change -(L / 2) < z 0 at h1; change z 0 < L / 2 at h2
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hI_bdd : Bornology.IsBounded I :=
    (Metric.isBounded_iff_subset_closedBall (0 : Eucl 1)).mpr ⟨L, hI_sub⟩
  have hI_conv : Convex ℝ I := fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab => by
    change -(L / 2) < a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 < L / 2
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact ⟨hy1, hy2⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have h0I : (0 : Eucl 1) ∈ I := by change -(L / 2) < 0 ∧ (0 : ℝ) < L / 2; exact ⟨by linarith,
    by linarith⟩
  have hI_conn : IsConnected I := ⟨⟨0, h0I⟩, hI_conv.isPreconnected⟩
  have hvol_I : volume.real I = L := by
    have : volume.real I = ∫ _ in I, (1 : ℝ) := by simp
    rw [this, int_cI1, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo, sub_neg_eq_add, add_halves, max_eq_left hL.le]
  refine ⟨⟨hC0.le, fun u w hu hw => ?_⟩, ?_⟩
  · obtain ⟨A, b, hA, hae⟩ := (mem_kerSymGrad_iff hI_open hI_conn w).mp hw
    have hA0 : A 0 0 = 0 := by
      have := congr_fun (congr_fun hA 0) 0; simp [Matrix.transpose_apply] at this; linarith
    have hw_b : w =ᵐ[volume.restrict I] fun _ => b := hae.mono fun z hz => by
      rw [hz]; ext i; rw [Subsingleton.elim i 0]
      simp [killingField, Matrix.mulVec, dotProduct, hA0]
    rw [tvSub_congr EventuallyEq.rfl hw_b]
    have hwb_int : IntegrableOn (fun _ : Eucl 1 => b) I volume :=
      integrableOn_const (hs := hI_bdd.measure_lt_top.ne)
    have htri := tv_le_sub_l1 hI_open.measurableSet hu hwb_int
    have hnorm_b : ‖b‖ = |b 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    have hint_wb : ∫ z in I, ‖b‖ = |b 0| * L := by
      rw [setIntegral_const, smul_eq_mul, hvol_I, hnorm_b, mul_comm]
    let σ : ℝ := if 0 ≤ b 0 then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    have hσ_b : b 0 * σ = |b 0| := by
      dsimp only [σ]; split_ifs with hb
      · rw [mul_one, abs_of_nonneg hb]
      · rw [mul_neg, mul_one, abs_of_neg (not_le.mp hb)]
    let ψ : Eucl 1 → Eucl 1 := fun z => vec1 (σ * min (C - 1) (C * (L / 2 - |z 0|)))
    let g : Eucl 1 → ℝ := fun z => σ * (if h < z 0 then -C else if z 0 < -h then C else 0)
    have hcal := (star_calibration_pairing (ψ := ψ) (g := g)
      hI_open hI_bdd hI_conv h0I hC1.le hC0.le
      ((((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ => continuous_id)).comp
        (continuous_const.mul (continuous_const.min
          (continuous_const.mul (continuous_const.sub
            (continuous_abs.comp
              (eproj 1 0).continuous)))))).continuousOn)
      (fun z ⟨hz1, hz2⟩ => by
        have hnn : 0 ≤ min (C - 1) (C * (L / 2 - |z 0|)) :=
          le_min hC1.le (mul_nonneg hC0.le (by rw [sub_nonneg]; exact abs_le.mpr ⟨hz1.le, hz2.le⟩))
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
          Real.norm_eq_abs, vec1_zero, abs_mul, hσ_abs, one_mul, abs_of_nonneg hnn]
        exact min_le_left _ _)
      ((measurable_const.mul (Measurable.ite
        (measurableSet_lt measurable_const (eproj 1 0).continuous.measurable)
        measurable_const (Measurable.ite
          (measurableSet_lt (eproj 1 0).continuous.measurable
            measurable_const) measurable_const measurable_const))).aestronglyMeasurable)
      (fun z _ => by
        dsimp only [g]; rw [abs_mul, hσ_abs, one_mul]
        split_ifs <;> simp [abs_of_pos hC0, hC0.le])
      (fun η hη hη_cs => by
        simp only [Fin.sum_univ_one, ψ, g, vec1_zero, mul_assoc, integral_const_mul, ← mul_neg]
        exact congrArg (σ * ·) (hibp η hη hη_cs))
      hu hwb_int).1
    have hcal_lhs : ∫ z in I, inner ℝ b (ψ z) = |b 0| * L := by
      have : ∀ z : Eucl 1,
        inner ℝ b (ψ z) = |b 0| * min (C - 1) (C * (L / 2 - |z 0|)) := fun z => by
        rw [PiLp.inner_apply, Fin.sum_univ_one]; dsimp only [ψ]
        rw [vec1_zero, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial]
        calc σ * min (C - 1) (C * (L / 2 - |z 0|)) * b 0
            = (b 0 * σ) * min (C - 1) (C * (L / 2 - |z 0|)) := by ring
          _ = |b 0| * min (C - 1) (C * (L / 2 - |z 0|)) := by rw [hσ_b]
      simp_rw [this]; rw [integral_const_mul, hmass]
    rw [hcal_lhs] at hcal; rw [hint_wb] at htri; linarith
  · rintro D ⟨hD0, hD⟩
    by_cases hle : L ≤ 4 / 3
    · have hC_eq : C = 4 / L := by simp [C, intervalBestConst, hle]
      obtain ⟨hu_bv, hw_ker, htv, hsub⟩ :=
        affine_isBV_and_norms hI_open hI_bdd (stdBasis 1 0) 0
      have hineq := hD _ _ hu_bv hw_ker
      have hnb : ‖stdBasis 1 0‖ = 1 := by simp [stdBasis, PiLp.norm_single]
      rw [htv, hnb, one_mul, hvol_I, hsub, zero_add] at hineq
      have hl1 : l1Norm 1 I (fun z => inner ℝ (stdBasis 1 0) z + 0) = L ^ 2 / 4 := by
        unfold l1Norm; rw [int_cI1]
        have hfn : ∀ t : ℝ, |inner ℝ (stdBasis 1 0) (vec1 t) + 0| = |t| := fun t => by
          simp [PiLp.inner_apply, stdBasis]
        simp_rw [hfn]
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (show -(L / 2) ≤ L / 2 by linarith),
          ← intervalIntegral.integral_add_adjacent_intervals
            (continuous_abs.intervalIntegrable (-(L / 2)) 0)
            (continuous_abs.intervalIntegrable 0 (L / 2))]
        have hc := intervalIntegral.integral_comp_neg (fun t : ℝ => |t|) (a := 0) (b := L / 2)
        simp only [abs_neg, neg_zero] at hc
        have hr : ∫ t in (0 : ℝ)..(L / 2), |t| = L ^ 2 / 8 := by
          have hcg : EqOn (fun t : ℝ => |t|) (fun t => t) (uIcc 0 (L / 2)) := fun t ht => by
            rw [uIcc_of_le (half_pos hL).le] at ht; exact abs_of_nonneg ht.1
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => t ^ 2 / 2) (f' := fun t => t)
            (fun t _ => ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
            (continuous_id.intervalIntegrable 0 (L / 2))
          rw [intervalIntegral.integral_congr hcg, hftc]
          ring
        linarith
      rw [hl1] at hineq; change C ≤ D; rw [hC_eq, div_le_iff₀ hL]
      have := mul_le_mul_of_nonneg_right hineq (by norm_num : (0 : ℝ) ≤ 4)
      have : L * 4 ≤ D * L * L := by linarith
      nlinarith
    · -- Supercritical `L > 4 / 3`: boundary ramps of slope `1` on `(-L/2, -h)` and `(h, L/2)`
      have hgt : 4 / 3 < L := not_le.mp hle
      have hL1 : 0 < L - 1 := by linarith
      have hC_eq : C = 1 + Real.sqrt (L / (L - 1)) := by simp [C, intervalBestConst, hle]
      have hC_sq : (C - 1) ^ 2 = L / (L - 1) := by
        rw [hC_eq, add_sub_cancel_left, Real.sq_sqrt (by positivity)]
      let ℓ : ℝ := (C - 1) / C
      have hℓ0 : 0 < ℓ := by positivity
      have hh_pos : 0 < L / 2 - ℓ := by
        rw [sub_pos, div_lt_div_iff₀ hC0 (by norm_num)]
        rcases le_or_gt 2 L with h2 | h2
        · have : (2 - L) * (C - 1) < L :=
            lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) hC1.le) hL
          linarith
        · have hsq : ((2 - L) * (C - 1)) ^ 2 < L ^ 2 := by
            rw [mul_pow, hC_sq, ← mul_div_assoc, div_lt_iff₀ hL1]; nlinarith
          have := lt_of_pow_lt_pow_left₀ 2 hL.le hsq; linarith
      have hrat_eq : (2 * L - 2 * ℓ) / (L - 2 * ℓ + ℓ ^ 2) = C := by
        have hden : 0 < L - 2 * ℓ + ℓ ^ 2 := by nlinarith [sq_nonneg (ℓ - 1)]
        rw [div_eq_iff hden.ne']; dsimp only [ℓ]
        have hrel : (L - 1) * (C - 1) ^ 2 = L := by rw [hC_sq, mul_div_cancel₀ _ hL1.ne']
        field_simp [hC0.ne']; nlinarith
      let a : ℝ := L / 2 - ℓ
      have ha_pos : 0 < a := hh_pos
      have ha_lt : a < L / 2 := by dsimp [a]; linarith
      have hsl := sawtooth_slab_lower_bound (m := 0) hI_open hI_bdd
        (a := -a) (b := a) (by linarith) ⟨hD0, hD⟩
      have hvol_ioo : ∀ p q : ℝ, -(L / 2) ≤ p → p ≤ q → q ≤ L / 2 →
          volume.real ({z : Eucl 1 | z 0 ∈ Ioo p q} : Set (Eucl 1)) = q - p :=
        fun p q h1 h2 h3 => by
          have hs : {z : Eucl 1 | z 0 ∈ Ioo p q} ⊆ I :=
            fun z hz => ⟨lt_of_le_of_lt h1 hz.1, lt_of_lt_of_le hz.2 h3⟩
          have hm : MeasurableSet ({z : Eucl 1 | z 0 ∈ Ioo p q} : Set (Eucl 1)) :=
            (isOpen_Ioo.preimage
              (eproj 1 0).continuous).measurableSet
          have heq : volume.real ({z : Eucl 1 | z 0 ∈ Ioo p q} : Set (Eucl 1)) =
              ∫ z in I, ({w : Eucl 1 | w 0 ∈ Ioo p q}).indicator (fun _ => (1 : ℝ)) z := by
            rw [setIntegral_indicator hm, inter_eq_right.mpr hs,
              setIntegral_const, smul_eq_mul, mul_one]
          rw [heq, int_cI1]
          have hind : (fun t : ℝ => ({w : Eucl 1 | w 0 ∈ Ioo p q}).indicator
              (fun _ => (1 : ℝ)) (vec1 t)) = (Ioo p q).indicator (fun _ => (1 : ℝ)) := by
            ext t; by_cases ht : t ∈ Ioo p q
            · rw [indicator_of_mem (show vec1 t ∈ {w : Eucl 1 | w 0 ∈ Ioo p q} from ht),
                indicator_of_mem ht]
            · rw [indicator_of_notMem (show vec1 t ∉ {w : Eucl 1 | w 0 ∈ Ioo p q} from ht),
                indicator_of_notMem ht]
          rw [hind, setIntegral_indicator measurableSet_Ioo,
            inter_eq_right.mpr (Ioo_subset_Ioo h1 h3), setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr h2)]
      have heqL : I ∩ {z : Eucl 1 | z 0 < -a} = {z | z 0 ∈ Ioo (-(L / 2)) (-a)} := by
        ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by linarith⟩, h2⟩⟩
      have heqM : I ∩ {z : Eucl 1 | -a < z 0 ∧ z 0 < a} = {z | z 0 ∈ Ioo (-a) a} := by
        ext z; exact ⟨fun ⟨_, h2⟩ => h2, fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, h1, h2⟩⟩
      have heqR : I ∩ {z : Eucl 1 | a < z 0} = {z | z 0 ∈ Ioo a (L / 2)} := by
        ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, h1⟩⟩
      have hvL : volume.real (I ∩ {z : Eucl 1 | z 0 < -a}) = ℓ := by
        rw [heqL, hvol_ioo _ _ le_rfl (by linarith) (by linarith)]; dsimp [a]; ring
      have hvM : volume.real (I ∩ {z : Eucl 1 | -a < z 0 ∧ z 0 < a}) = L - 2 * ℓ := by
        rw [heqM, hvol_ioo _ _ (by linarith) (by linarith) (by linarith)]; dsimp [a]; ring
      have hvR : volume.real (I ∩ {z : Eucl 1 | a < z 0}) = ℓ := by
        rw [heqR, hvol_ioo _ _ (by linarith) (by linarith) le_rfl]; dsimp [a]; ring
      have hiL : ∫ z in I ∩ {z : Eucl 1 | z 0 < -a}, (-a - z 0) = ℓ ^ 2 / 2 := by
        have hm : MeasurableSet (I ∩ {z : Eucl 1 | z 0 < -a}) := hI_open.measurableSet.inter
          (isOpen_lt (eproj 1 0).continuous continuous_const).measurableSet
        have hsi := setIntegral_indicator (μ := volume) (s := I)
          (f := fun z : Eucl 1 => -a - z 0) hm
        rw [inter_eq_right.mpr inter_subset_left] at hsi
        rw [← hsi, int_cI1]
        have : (fun t : ℝ => (I ∩ {z : Eucl 1 | z 0 < -a}).indicator (fun z => -a - z 0) (vec1 t)) =
            (Ioo (-(L / 2)) (-a)).indicator (fun t => -a - t) := by
          ext t; rw [heqL]; by_cases ht : t ∈ Ioo (-(L / 2)) (-a)
          · rw [indicator_of_mem (show vec1 t ∈ {z : Eucl 1 | z 0 ∈ Ioo (-(L / 2)) (-a)} from ht),
              indicator_of_mem ht, vec1_zero]
          · rw [indicator_of_notMem
              (show vec1 t ∉ {z : Eucl 1 | z 0 ∈ Ioo (-(L / 2)) (-a)} from ht),
              indicator_of_notMem ht]
        rw [this, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo le_rfl (by linarith)),
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => -((-a - t) ^ 2 / 2)) (f' := fun t => -a - t)
            (fun t _ => (((((hasDerivAt_const t (-a)).sub (hasDerivAt_id' t)).pow 2).div_const
              2).neg).congr_deriv (by simp only [Pi.sub_apply]; ring))
            ((continuous_const.sub continuous_id).intervalIntegrable _ _)]; dsimp [a]; ring
      have hiR : ∫ z in I ∩ {z : Eucl 1 | a < z 0}, (z 0 - a) = ℓ ^ 2 / 2 := by
        have hm : MeasurableSet (I ∩ {z : Eucl 1 | a < z 0}) := hI_open.measurableSet.inter
          (isOpen_lt continuous_const (eproj 1 0).continuous).measurableSet
        have hsi := setIntegral_indicator (μ := volume) (s := I)
          (f := fun z : Eucl 1 => z 0 - a) hm
        rw [inter_eq_right.mpr inter_subset_left] at hsi
        rw [← hsi, int_cI1]
        have : (fun t : ℝ => (I ∩ {z : Eucl 1 | a < z 0}).indicator (fun z => z 0 - a) (vec1 t)) =
            (Ioo a (L / 2)).indicator (fun t => t - a) := by
          ext t; rw [heqR]; by_cases ht : t ∈ Ioo a (L / 2)
          · rw [indicator_of_mem (show vec1 t ∈ {z : Eucl 1 | z 0 ∈ Ioo a (L / 2)} from ht),
              indicator_of_mem ht, vec1_zero]
          · rw [indicator_of_notMem
              (show vec1 t ∉ {z : Eucl 1 | z 0 ∈ Ioo a (L / 2)} from ht),
              indicator_of_notMem ht]
        rw [this, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo (by linarith) le_rfl),
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => (t - a) ^ 2 / 2) (f' := fun t => t - a)
            (fun t _ => ((((hasDerivAt_id' t).sub_const a).pow 2).div_const 2).congr_deriv
              (by ring))
            ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
        dsimp [a]; ring
      change volume.real (I ∩ {z : Eucl 1 | z 0 < -a}) +
        volume.real (I ∩ {z : Eucl 1 | a < z 0}) +
        2 * volume.real (I ∩ {z : Eucl 1 | -a < z 0 ∧ z 0 < a}) ≤
        D * (volume.real (I ∩ {z : Eucl 1 | -a < z 0 ∧ z 0 < a}) +
          (∫ z in I ∩ {z : Eucl 1 | z 0 < -a}, (-a - z 0)) +
          ∫ z in I ∩ {z : Eucl 1 | a < z 0}, (z 0 - a)) at hsl
      rw [hvL, hvR, hvM, hiL, hiR] at hsl
      have hfinal : 2 * L - 2 * ℓ ≤ D * (L - 2 * ℓ + ℓ ^ 2) := by linarith
      have hden : 0 < L - 2 * ℓ + ℓ ^ 2 := by nlinarith [sq_nonneg (ℓ - 1)]
      change C ≤ D; rw [← hrat_eq, div_le_iff₀ hden]; exact hfinal

/-- Closed-form 1D best constant `bestConstant 1 (openInterval1D L) = intervalBestConst L` for all
`L > 0`. -/
theorem bestConstant_interval {L : ℝ} (hL : 0 < L) :
    bestConstant 1 (openInterval1D L) =
      if L ≤ 4 / 3 then 4 / L else 1 + Real.sqrt (L / (L - 1)) :=
  (isLeast_interval hL).csInf_eq

end Mathoverflow212234

end

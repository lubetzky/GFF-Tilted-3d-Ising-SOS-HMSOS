-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic

/-!
# Ergodic correction under rescaling

The L² coboundary argument in §6.2 [`sec:transfer-criteria`].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Topology ENNReal ContDiff

namespace TiltedIsing.Impl

/-- A Koopman representation on a real Hilbert space, together with its invariant constants.
Given the probability space and commuting measure-preserving shifts in
§6.2 [`sec:transfer-criteria`], take `H = L²(Ω)`, the shift operators induced by
composition, and `one` to be the constant-one function. The ergodicity field is the fixed-vector
characterization of invariant random variables as constants. -/
structure ErgodicShiftSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  shift : ℤ × ℤ → H ≃ₗᵢ[ℝ] H
  shift_zero : shift (0, 0) = LinearIsometryEquiv.refl ℝ H
  shift_add (x y : ℤ × ℤ) : shift (x + y) = (shift x).trans (shift y)
  one : H
  one_norm : ‖one‖ = 1
  shift_one (x : ℤ × ℤ) : shift x one = one
  ergodic (g : H) :
    shift (1, 0) g = g → shift (0, 1) g = g →
      g = (inner ℝ one g) • one

namespace ErgodicShiftSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Expectation in the probability-space realization of the Koopman Hilbert space. -/
noncomputable def meanMap (A : ErgodicShiftSystem H) : H →ₗ[ℝ] ℝ :=
  (innerSL ℝ A.one).toLinearMap

/-- Expectation of a vector in the Koopman space, corresponding to `E R₀` at
§6.2 [`sec:transfer-criteria`]. -/
noncomputable def mean (A : ErgodicShiftSystem H) (g : H) : ℝ := A.meanMap g

/-- The mean-zero subspace used in the orthogonal-complement argument at
§6.2 [`sec:transfer-criteria`]. -/
noncomputable def meanZero (A : ErgodicShiftSystem H) : Submodule ℝ H := A.meanMap.ker

/-- The algebraic span of the two coordinate coboundary ranges at
§6.2 [`sec:transfer-criteria`]. -/
def coboundarySubmodule (A : ErgodicShiftSystem H) : Submodule ℝ H :=
  LinearMap.range ((A.shift (1, 0)).toLinearMap - 1) ⊔
    LinearMap.range ((A.shift (0, 1)).toLinearMap - 1)

private theorem coboundary_le_meanZero (A : ErgodicShiftSystem H) :
    A.coboundarySubmodule ≤ A.meanZero := by
  apply sup_le
  · rintro x ⟨g, rfl⟩
    change A.meanMap (((A.shift (1, 0)).toLinearMap - (1 : H →ₗ[ℝ] H)) g) = 0
    have hs : (A.shift (1, 0)).symm A.one = A.one := by
      apply (A.shift (1, 0)).injective
      rw [(A.shift (1, 0)).apply_symm_apply, A.shift_one]
    have hmean : A.mean ((A.shift (1, 0)) g) = A.mean g := by
      change inner ℝ A.one ((A.shift (1, 0)) g) = inner ℝ A.one g
      calc
        _ = inner ℝ ((A.shift (1, 0)) ((A.shift (1, 0)).symm A.one))
              ((A.shift (1, 0)) g) := by rw [(A.shift (1, 0)).apply_symm_apply]
        _ = inner ℝ ((A.shift (1, 0)).symm A.one) g :=
          (A.shift (1, 0)).inner_map_map _ _
        _ = inner ℝ A.one g := by rw [hs]
    change A.meanMap ((A.shift (1, 0)) g) = A.meanMap g at hmean
    simp only [map_sub, LinearMap.sub_apply, LinearMap.id_apply]
    exact sub_eq_zero.mpr hmean
  · rintro x ⟨g, rfl⟩
    change A.meanMap (((A.shift (0, 1)).toLinearMap - (1 : H →ₗ[ℝ] H)) g) = 0
    have hs : (A.shift (0, 1)).symm A.one = A.one := by
      apply (A.shift (0, 1)).injective
      rw [(A.shift (0, 1)).apply_symm_apply, A.shift_one]
    have hmean : A.mean ((A.shift (0, 1)) g) = A.mean g := by
      change inner ℝ A.one ((A.shift (0, 1)) g) = inner ℝ A.one g
      calc
        _ = inner ℝ ((A.shift (0, 1)) ((A.shift (0, 1)).symm A.one))
              ((A.shift (0, 1)) g) := by rw [(A.shift (0, 1)).apply_symm_apply]
        _ = inner ℝ ((A.shift (0, 1)).symm A.one) g :=
          (A.shift (0, 1)).inner_map_map _ _
        _ = inner ℝ A.one g := by rw [hs]
    change A.meanMap ((A.shift (0, 1)) g) = A.meanMap g at hmean
    simp only [map_sub, LinearMap.sub_apply, LinearMap.id_apply]
    exact sub_eq_zero.mpr hmean

/-- In an ergodic Koopman representation, centered vectors lie in the closed span of the two
coordinate coboundary ranges. This is the orthogonal-complement argument at
§6.2 [`sec:transfer-criteria`]. -/
theorem meanZero_mem_closure_coboundary (A : ErgodicShiftSystem H) {r : H}
    (hr : A.mean r = 0) : r ∈ A.coboundarySubmodule.topologicalClosure := by
  let K := A.coboundarySubmodule.topologicalClosure
  have hclosed : IsClosed (A.meanZero : Set H) := by
    change IsClosed (A.meanMap.ker : Set H)
    exact ContinuousLinearMap.isClosed_ker (innerSL ℝ A.one)
  have hKmean : K ≤ A.meanZero := by
    intro x hx
    change x ∈ closure (A.coboundarySubmodule : Set H) at hx
    change x ∈ (A.meanZero : Set H)
    apply (closure_minimal (fun y hy => A.coboundary_le_meanZero hy) hclosed) hx
  obtain ⟨y, hyK, hyorth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K := K) r
  have hymean : A.mean y = 0 := hKmean hyK
  let z := r - y
  have hzorth : z ∈ Kᗮ := by simpa [z] using hyorth
  have hzmean : A.mean z = 0 := by
    change A.meanMap (r - y) = 0
    simp only [mean] at hr hymean
    rw [map_sub, hr, hymean, sub_self]
  have hfixed₁ : A.shift (1, 0) z = z := by
    let U := A.shift (1, 0)
    have horth₀ := (Submodule.mem_orthogonal K z).mp hzorth
    have horth (w : H) : inner ℝ (U w - w) z = 0 := by
      apply horth₀
      change (U.toLinearMap - (1 : H →ₗ[ℝ] H)) w ∈ K
      change (U.toLinearMap - (1 : H →ₗ[ℝ] H)) w ∈ closure (A.coboundarySubmodule : Set H)
      exact subset_closure (Submodule.mem_sup_left ⟨w, rfl⟩)
    have hmap (w : H) : inner ℝ (U w) z = inner ℝ w (U.symm z) := by
      rw [← U.inner_map_map w (U.symm z)]
      simp
    let d := U.symm z - z
    have hz : inner ℝ d d = 0 := by
      have h := horth d
      rw [inner_sub_left, hmap, ← inner_sub_right] at h
      simpa [d] using h
    have heq : U.symm z - z = 0 := inner_self_eq_zero.mp hz
    have hs : U.symm z = z := sub_eq_zero.mp heq
    simpa [U, hs] using U.apply_symm_apply z
  have hfixed₂ : A.shift (0, 1) z = z := by
    let U := A.shift (0, 1)
    have horth₀ := (Submodule.mem_orthogonal K z).mp hzorth
    have horth (w : H) : inner ℝ (U w - w) z = 0 := by
      apply horth₀
      change (U.toLinearMap - (1 : H →ₗ[ℝ] H)) w ∈ K
      change (U.toLinearMap - (1 : H →ₗ[ℝ] H)) w ∈ closure (A.coboundarySubmodule : Set H)
      exact subset_closure (Submodule.mem_sup_right ⟨w, rfl⟩)
    have hmap (w : H) : inner ℝ (U w) z = inner ℝ w (U.symm z) := by
      rw [← U.inner_map_map w (U.symm z)]
      simp
    let d := U.symm z - z
    have hz : inner ℝ d d = 0 := by
      have h := horth d
      rw [inner_sub_left, hmap, ← inner_sub_right] at h
      simpa [d] using h
    have heq : U.symm z - z = 0 := inner_self_eq_zero.mp hz
    have hs : U.symm z = z := sub_eq_zero.mp heq
    simpa [U, hs] using U.apply_symm_apply z
  have hzconst := A.ergodic z hfixed₁ hfixed₂
  have : z = 0 := by
    change inner ℝ A.one z = 0 at hzmean
    rw [hzconst, hzmean, zero_smul]
  have hry : r = y := sub_eq_zero.mp (by simpa [z] using this)
  simpa [hry] using hyK

end ErgodicShiftSystem

/-- The lattice cell containing `u`, so that its index is the coordinatewise floor of `k u` as in
§6.2 [`sec:transfer-criteria`]. -/
noncomputable def ergodicCorrectionCell (k : ℕ+) (u : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(k : ℝ) * u.1⌋, ⌊(k : ℝ) * u.2⌋)

/-- Lebesgue measure on the plane used in the pairings at
§6.2 [`sec:transfer-criteria`]. -/
noncomputable def ergodicCorrectionPlaneVolume : Measure (ℝ × ℝ) := volume

/-- The stationary field value at the lattice cell containing `u`, corresponding to
`R_{⌊ku⌋}` at §6.2 [`sec:transfer-criteria`]. -/
noncomputable def ergodicCorrectionOrbitVector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    (g : H) (u : ℝ × ℝ) : H := A.shift (ergodicCorrectionCell k u) g

/-- The tested rescaled field, represented as its Bochner integral in the Koopman `L²` space.
The orbit vector at `u` is `R_{⌊ku⌋}`; centering `R₀` is supplied by the caller. See
§6.2 [`sec:transfer-criteria`]. -/
noncomputable def ergodicCorrectionPairing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    (f : ℝ × ℝ → ℝ) (r : H) : H :=
  ∫ u, f u • ergodicCorrectionOrbitVector A k r u ∂ergodicCorrectionPlaneVolume

private theorem measurable_ergodicCorrectionCell (k : ℕ+) :
    Measurable (ergodicCorrectionCell k) := by
  fun_prop [ergodicCorrectionCell, Int.measurable_floor]

private theorem stronglyMeasurable_ergodicCorrectionOrbitVector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : ErgodicShiftSystem H) (k : ℕ+) (g : H) :
    StronglyMeasurable (ergodicCorrectionOrbitVector A k g) := by
  have hindex : StronglyMeasurable (fun x : ℤ × ℤ => A.shift x g) :=
    StronglyMeasurable.of_discrete
  exact hindex.comp_measurable (measurable_ergodicCorrectionCell k)

private theorem integrable_ergodicCorrectionIntegrand
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : ErgodicShiftSystem H) (k : ℕ+) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ergodicCorrectionPlaneVolume) (g : H) :
    Integrable (fun u => f u • ergodicCorrectionOrbitVector A k g u) ergodicCorrectionPlaneVolume := by
  have hsm := hf.aestronglyMeasurable.smul
    (stronglyMeasurable_ergodicCorrectionOrbitVector A k g).aestronglyMeasurable
  have hbound : Integrable (fun u : ℝ × ℝ => ‖f u‖ * ‖g‖) ergodicCorrectionPlaneVolume :=
    by simpa [mul_comm] using (hf.norm.const_mul ‖g‖)
  refine hbound.mono' hsm ?_
  filter_upwards with u
  simp [ergodicCorrectionOrbitVector, norm_smul]

/-- Uniform `L¹` operator bound for the tested field, corresponding to Minkowski's estimate at
§6.2 [`sec:transfer-criteria`]. -/
theorem ergodicCorrectionPairing_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume) (g : H) :
    ‖ergodicCorrectionPairing A k f g‖ ≤
      (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) * ‖g‖ := by
  rw [ergodicCorrectionPairing]
  calc
    ‖∫ u, f u • ergodicCorrectionOrbitVector A k g u‖ ≤
        ∫ u, ‖f u • ergodicCorrectionOrbitVector A k g u‖ ∂ergodicCorrectionPlaneVolume :=
          norm_integral_le_integral_norm _
    _ = (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) * ‖g‖ := by
      simp_rw [norm_smul, ergodicCorrectionOrbitVector, LinearIsometryEquiv.norm_map]
      rw [integral_mul_const]

/-- Translations preserve Lebesgue measure on the plane. -/
private theorem ergodicCorrection_translateMeasurePreserving (t : ℝ × ℝ) :
    MeasurePreserving (fun u : ℝ × ℝ => t +ᵥ u)
      ergodicCorrectionPlaneVolume ergodicCorrectionPlaneVolume := by
  change MeasurePreserving (fun u : ℝ × ℝ => t +ᵥ u) volume volume
  have h₁ : MeasurePreserving (fun x : ℝ => t.1 + x) volume volume :=
    measurePreserving_add_left volume t.1
  have h₂ : MeasurePreserving (fun x : ℝ => t.2 + x) volume volume :=
    measurePreserving_add_left volume t.2
  have hp := MeasurePreserving.prod h₁ h₂
  have heq : (fun x : ℝ × ℝ => t +ᵥ x) = Prod.map (fun x : ℝ => t.1 + x)
      (fun x : ℝ => t.2 + x) := by
    funext x
    ext <;> simp [Prod.map]
  simpa only [Measure.volume_eq_prod, heq] using hp

/-- Translation continuity in `L¹(ℝ²)`, used below for the coboundary estimate. -/
private theorem ergodicCorrection_translationL1_tendsto
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume) (v : ℝ × ℝ) :
    Tendsto (fun k : ℕ+ =>
      ∫ u, ‖f ((k : ℝ)⁻¹ • v + u) - f u‖ ∂ergodicCorrectionPlaneVolume)
      atTop (𝓝 0) := by
  let F : MeasureTheory.Lp ℝ 1 ergodicCorrectionPlaneVolume := hf.toL1 f
  have hcoe : Tendsto (fun k : ℕ+ => (k : ℕ)) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun n => ?_
    refine Filter.eventually_atTop.2 ?_
    refine ⟨⟨n + 1, Nat.succ_pos n⟩, ?_⟩
    intro k hk
    have hkN : n + 1 ≤ (k : ℕ) :=
      (PNat.coe_le_coe ⟨n + 1, Nat.succ_pos n⟩ k).2 hk
    exact le_trans (Nat.le_succ n) hkN
  have hreal : Tendsto (fun k : ℕ+ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hcoe
  have hinv : Tendsto (fun k : ℕ+ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hreal
  have hstep : Tendsto (fun k : ℕ+ => (k : ℝ)⁻¹ • v) atTop (𝓝 (0 : ℝ × ℝ)) := by
    have hc : Continuous fun x : ℝ => x • v := by fun_prop
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hinv
  letI : VAddInvariantMeasure (ℝ × ℝ) (ℝ × ℝ) ergodicCorrectionPlaneVolume := by
    constructor
    intro c s hs
    exact (ergodicCorrection_translateMeasurePreserving c).measure_preimage
      hs.nullMeasurableSet
  letI : ContinuousVAdd (ℝ × ℝ) (ℝ × ℝ) := ⟨continuous_add⟩
  letI : BorelSpace (ℝ × ℝ) := inferInstance
  letI : IsLocallyFiniteMeasure ergodicCorrectionPlaneVolume := by
    change IsLocallyFiniteMeasure (volume : Measure (ℝ × ℝ))
    infer_instance
  letI : ergodicCorrectionPlaneVolume.InnerRegularCompactLTTop := by
    change (volume : Measure (ℝ × ℝ)).InnerRegularCompactLTTop
    infer_instance
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by simp⟩
  have hcv : ContinuousVAdd (DomAddAct (ℝ × ℝ))
      (MeasureTheory.Lp ℝ 1 ergodicCorrectionPlaneVolume) := by
    infer_instance
  have hAct : Continuous fun t : ℝ × ℝ => DomAddAct.mk t +ᵥ F := by
    have hmap : Continuous fun t : ℝ × ℝ => (DomAddAct.mk t, F) := by fun_prop
    exact hcv.continuous_vadd.comp hmap
  have hcontNorm : Continuous fun t : ℝ × ℝ => ‖(DomAddAct.mk t +ᵥ F) - F‖ := by
    exact continuous_norm.comp (hAct.sub continuous_const)
  have hnorm : Tendsto (fun k : ℕ+ =>
      ‖(DomAddAct.mk ((k : ℝ)⁻¹ • v) +ᵥ F) - F‖) atTop (𝓝 0) := by
    have ht := (hcontNorm.tendsto (0 : ℝ × ℝ)).comp hstep
    have hzero : DomAddAct.mk (0 : ℝ × ℝ) +ᵥ F = F := by
      apply Lp.ext
      filter_upwards [DomAddAct.vadd_Lp_ae_eq
        (DomAddAct.mk (0 : ℝ × ℝ)) F] with u hu
      change ((DomAddAct.mk (0 : ℝ × ℝ) +ᵥ F) u) = F u
      calc
        (DomAddAct.mk (0 : ℝ × ℝ) +ᵥ F) u =
            F (DomAddAct.mk.symm (DomAddAct.mk (0 : ℝ × ℝ)) +ᵥ u) := hu
        _ = F u := by congr 1 <;> simp
    have hz : ‖(DomAddAct.mk (0 : ℝ × ℝ) +ᵥ F) - F‖ = 0 := by
      rw [hzero]
      simp
    rw [hz] at ht
    simpa [Function.comp_def] using ht
  have h3translated (t : ℝ × ℝ) :
      (fun u => F (t + u)) =ᵐ[ergodicCorrectionPlaneVolume] (fun u => f (t + u)) := by
    exact (ergodicCorrection_translateMeasurePreserving t).quasiMeasurePreserving.ae
      hf.coeFn_toL1
  have hfun (t : ℝ × ℝ) :
      (fun u => ((DomAddAct.mk t +ᵥ F) - F) u) =ᵐ[ergodicCorrectionPlaneVolume]
        (fun u => f (t + u) - f u) := by
    filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk t) F,
      Lp.coeFn_sub (DomAddAct.mk t +ᵥ F) F, h3translated t, hf.coeFn_toL1]
      with u h₁ h₂ h₃ h₄
    calc
      ((DomAddAct.mk t +ᵥ F) - F) u = (DomAddAct.mk t +ᵥ F) u - F u := h₂
      _ = f (t + u) - f u := by
        have h₁' : (DomAddAct.mk t +ᵥ F) u = F (t + u) := by simpa using h₁
        rw [h₁', h₃, h₄]
  have hnormEq (t : ℝ × ℝ) :
      (∫ u, ‖f (t + u) - f u‖ ∂ergodicCorrectionPlaneVolume) =
        ‖(DomAddAct.mk t +ᵥ F) - F‖ := by
    calc
      (∫ u, ‖f (t + u) - f u‖ ∂ergodicCorrectionPlaneVolume) =
          ∫ u, ‖((DomAddAct.mk t +ᵥ F) - F) u‖ ∂ergodicCorrectionPlaneVolume := by
            apply integral_congr_ae
            filter_upwards [hfun t] with u hu
            exact congrArg norm hu.symm
      _ = ‖(DomAddAct.mk t +ᵥ F) - F‖ :=
        (L1.norm_eq_integral_norm ((DomAddAct.mk t +ᵥ F) - F)).symm
  simpa only [hnormEq] using hnorm

private noncomputable def ergodicCorrectionUnit₁ : ℝ × ℝ := (1, 0)

private noncomputable def ergodicCorrectionUnit₂ : ℝ × ℝ := (0, 1)

private noncomputable def ergodicCorrectionGenerator₁ : ℤ × ℤ := (1, 0)

private noncomputable def ergodicCorrectionGenerator₂ : ℤ × ℤ := (0, 1)

private noncomputable def ergodicCorrectionStep (k : ℕ+) (v : ℝ × ℝ) : ℝ × ℝ :=
  (k : ℝ)⁻¹ • v

private theorem ergodicCorrectionCell_step₁ (k : ℕ+) (u : ℝ × ℝ) :
    ergodicCorrectionCell k (ergodicCorrectionStep k ergodicCorrectionUnit₁ + u) =
      ergodicCorrectionGenerator₁ + ergodicCorrectionCell k u := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  apply Prod.ext
  · simp only [ergodicCorrectionCell, ergodicCorrectionGenerator₁,
      ergodicCorrectionStep, ergodicCorrectionUnit₁, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, mul_one]
    change ⌊(k : ℝ) * ((k : ℝ)⁻¹ + u.1)⌋ = 1 + ⌊(k : ℝ) * u.1⌋
    rw [show (k : ℝ) * ((k : ℝ)⁻¹ + u.1) = (k : ℝ) * u.1 + 1 by
      rw [mul_add, mul_inv_cancel₀ hk0]
      ring]
    rw [Int.floor_add_one]
    omega
  · simp [ergodicCorrectionCell, ergodicCorrectionGenerator₁, ergodicCorrectionStep,
      ergodicCorrectionUnit₁]

private theorem ergodicCorrectionCell_step₂ (k : ℕ+) (u : ℝ × ℝ) :
    ergodicCorrectionCell k (ergodicCorrectionStep k ergodicCorrectionUnit₂ + u) =
      ergodicCorrectionGenerator₂ + ergodicCorrectionCell k u := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  apply Prod.ext
  · simp [ergodicCorrectionCell, ergodicCorrectionGenerator₂, ergodicCorrectionStep,
      ergodicCorrectionUnit₂]
  · simp only [ergodicCorrectionCell, ergodicCorrectionGenerator₂,
      ergodicCorrectionStep, ergodicCorrectionUnit₂, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, mul_one]
    change ⌊(k : ℝ) * ((k : ℝ)⁻¹ + u.2)⌋ = 1 + ⌊(k : ℝ) * u.2⌋
    rw [show (k : ℝ) * ((k : ℝ)⁻¹ + u.2) = (k : ℝ) * u.2 + 1 by
      rw [mul_add, mul_inv_cancel₀ hk0]
      ring]
    rw [Int.floor_add_one]
    omega

private theorem ergodicCorrection_orbitShift₁ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    (g : H) (u : ℝ × ℝ) :
    A.shift (ergodicCorrectionCell k u) (A.shift ergodicCorrectionGenerator₁ g) =
      A.shift (ergodicCorrectionCell k
        (ergodicCorrectionStep k ergodicCorrectionUnit₁ + u)) g := by
  calc
    A.shift (ergodicCorrectionCell k u) (A.shift ergodicCorrectionGenerator₁ g) =
        ((A.shift ergodicCorrectionGenerator₁).trans
          (A.shift (ergodicCorrectionCell k u))) g := rfl
    _ = A.shift (ergodicCorrectionGenerator₁ + ergodicCorrectionCell k u) g := by
      rw [← A.shift_add]
    _ = A.shift (ergodicCorrectionCell k
        (ergodicCorrectionStep k ergodicCorrectionUnit₁ + u)) g := by
      rw [ergodicCorrectionCell_step₁]

private theorem ergodicCorrection_orbitShift₂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    (g : H) (u : ℝ × ℝ) :
    A.shift (ergodicCorrectionCell k u) (A.shift ergodicCorrectionGenerator₂ g) =
      A.shift (ergodicCorrectionCell k
        (ergodicCorrectionStep k ergodicCorrectionUnit₂ + u)) g := by
  calc
    A.shift (ergodicCorrectionCell k u) (A.shift ergodicCorrectionGenerator₂ g) =
        ((A.shift ergodicCorrectionGenerator₂).trans
          (A.shift (ergodicCorrectionCell k u))) g := rfl
    _ = A.shift (ergodicCorrectionGenerator₂ + ergodicCorrectionCell k u) g := by
      rw [← A.shift_add]
    _ = A.shift (ergodicCorrectionCell k
        (ergodicCorrectionStep k ergodicCorrectionUnit₂ + u)) g := by
      rw [ergodicCorrectionCell_step₂]

private theorem ergodicCorrectionPairing_sub_field {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume) (g h : H) :
    ergodicCorrectionPairing A k f (g - h) =
      ergodicCorrectionPairing A k f g - ergodicCorrectionPairing A k f h := by
  rw [ergodicCorrectionPairing, ergodicCorrectionPairing, ergodicCorrectionPairing]
  rw [← integral_sub (integrable_ergodicCorrectionIntegrand A k hf g)
      (integrable_ergodicCorrectionIntegrand A k hf h)]
  congr 1
  funext u
  simp [ergodicCorrectionOrbitVector, LinearIsometryEquiv.map_sub, smul_sub]

private theorem ergodicCorrectionPairing_add_field {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume) (g h : H) :
    ergodicCorrectionPairing A k f (g + h) =
      ergodicCorrectionPairing A k f g + ergodicCorrectionPairing A k f h := by
  rw [ergodicCorrectionPairing, ergodicCorrectionPairing, ergodicCorrectionPairing]
  rw [← integral_add (integrable_ergodicCorrectionIntegrand A k hf g)
      (integrable_ergodicCorrectionIntegrand A k hf h)]
  congr 1
  funext u
  simp [ergodicCorrectionOrbitVector, LinearIsometryEquiv.map_add, smul_add]

private theorem ergodicCorrectionPairing_sub_test {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    {f q : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume)
    (hq : Integrable q ergodicCorrectionPlaneVolume) (g : H) :
    ergodicCorrectionPairing A k (fun u => f u - q u) g =
      ergodicCorrectionPairing A k f g - ergodicCorrectionPairing A k q g := by
  rw [ergodicCorrectionPairing, ergodicCorrectionPairing, ergodicCorrectionPairing]
  rw [← integral_sub (integrable_ergodicCorrectionIntegrand A k hf g)
      (integrable_ergodicCorrectionIntegrand A k hq g)]
  congr 1
  funext u
  simp [sub_smul]

private theorem ergodicCorrection_integrable_translate {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ergodicCorrectionPlaneVolume) (t : ℝ × ℝ) :
    Integrable (fun u => f (u - t)) ergodicCorrectionPlaneVolume := by
  rw [← memLp_one_iff_integrable]
  have h := (memLp_one_iff_integrable.mpr hf).comp_measurePreserving
    (ergodicCorrection_translateMeasurePreserving (-t))
  convert h using 1
  ext u <;> simp [sub_eq_add_neg, add_comm]

private theorem ergodicCorrectionPairing_shift₁ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume) (g : H) :
    ergodicCorrectionPairing A k f (A.shift ergodicCorrectionGenerator₁ g) =
      ergodicCorrectionPairing A k
        (fun u => f (u - ergodicCorrectionStep k ergodicCorrectionUnit₁)) g := by
  let t := ergodicCorrectionStep k ergodicCorrectionUnit₁
  have hft : Integrable (fun u => f (u - t)) ergodicCorrectionPlaneVolume :=
    ergodicCorrection_integrable_translate hf t
  let F : ℝ × ℝ → H := fun u => f (u - t) • ergodicCorrectionOrbitVector A k g u
  have hFI : Integrable F ergodicCorrectionPlaneVolume :=
    integrable_ergodicCorrectionIntegrand A k hft g
  rw [ergodicCorrectionPairing, ergodicCorrectionPairing]
  calc
    (∫ u, f u • ergodicCorrectionOrbitVector A k
        (A.shift ergodicCorrectionGenerator₁ g) u ∂ergodicCorrectionPlaneVolume) =
      ∫ u, F (t +ᵥ u) ∂ergodicCorrectionPlaneVolume := by
        apply integral_congr_ae
        filter_upwards with u
        dsimp [F, ergodicCorrectionOrbitVector]
        rw [ergodicCorrection_orbitShift₁]
        congr 1
        congr 1
        simp [t, sub_add_cancel]
    _ = ∫ u, F u ∂ergodicCorrectionPlaneVolume := by
      exact (ergodicCorrection_translateMeasurePreserving t).integral_comp
        (measurableEmbedding_const_vadd t) F
    _ = ergodicCorrectionPairing A k (fun u => f (u - t)) g := rfl

private theorem ergodicCorrectionPairing_shift₂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H) (k : ℕ+)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume) (g : H) :
    ergodicCorrectionPairing A k f (A.shift ergodicCorrectionGenerator₂ g) =
      ergodicCorrectionPairing A k
        (fun u => f (u - ergodicCorrectionStep k ergodicCorrectionUnit₂)) g := by
  let t := ergodicCorrectionStep k ergodicCorrectionUnit₂
  have hft : Integrable (fun u => f (u - t)) ergodicCorrectionPlaneVolume :=
    ergodicCorrection_integrable_translate hf t
  let F : ℝ × ℝ → H := fun u => f (u - t) • ergodicCorrectionOrbitVector A k g u
  have hFI : Integrable F ergodicCorrectionPlaneVolume :=
    integrable_ergodicCorrectionIntegrand A k hft g
  rw [ergodicCorrectionPairing, ergodicCorrectionPairing]
  calc
    (∫ u, f u • ergodicCorrectionOrbitVector A k
        (A.shift ergodicCorrectionGenerator₂ g) u ∂ergodicCorrectionPlaneVolume) =
      ∫ u, F (t +ᵥ u) ∂ergodicCorrectionPlaneVolume := by
        apply integral_congr_ae
        filter_upwards with u
        dsimp [F, ergodicCorrectionOrbitVector]
        rw [ergodicCorrection_orbitShift₂]
        congr 1
        congr 1
        simp [t, sub_add_cancel]
    _ = ∫ u, F u ∂ergodicCorrectionPlaneVolume := by
      exact (ergodicCorrection_translateMeasurePreserving t).integral_comp
        (measurableEmbedding_const_vadd t) F
    _ = ergodicCorrectionPairing A k (fun u => f (u - t)) g := rfl

private theorem ergodicCorrectionPairing_tendsto_zero_coboundary₁
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : ErgodicShiftSystem H) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ergodicCorrectionPlaneVolume) (g : H) :
    Tendsto (fun k : ℕ+ => ergodicCorrectionPairing A k f
      (A.shift ergodicCorrectionGenerator₁ g - g)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k : ℕ+ =>
      (∫ u, ‖f ((k : ℝ)⁻¹ • (-ergodicCorrectionUnit₁) + u) - f u‖
        ∂ergodicCorrectionPlaneVolume) * ‖g‖) atTop (𝓝 0) := by
    simpa using
      (ergodicCorrection_translationL1_tendsto hf (-ergodicCorrectionUnit₁)).mul_const ‖g‖
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hev := hupper.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with k hk
  let t := ergodicCorrectionStep k ergodicCorrectionUnit₁
  let q : ℝ × ℝ → ℝ := fun u => f (u - t)
  let d : ℝ × ℝ → ℝ := fun u => q u - f u
  have hq : Integrable q ergodicCorrectionPlaneVolume :=
    ergodicCorrection_integrable_translate hf t
  have hd : Integrable d ergodicCorrectionPlaneVolume := hq.sub hf
  have hL1 : (∫ u, ‖d u‖ ∂ergodicCorrectionPlaneVolume) =
      ∫ u, ‖f ((k : ℝ)⁻¹ • (-ergodicCorrectionUnit₁) + u) - f u‖
        ∂ergodicCorrectionPlaneVolume := by
    apply integral_congr_ae
    filter_upwards with u
    simp [d, q, t, ergodicCorrectionStep, sub_eq_add_neg, add_comm, smul_neg]
  have hpair : ergodicCorrectionPairing A k f
      (A.shift ergodicCorrectionGenerator₁ g - g) =
        ergodicCorrectionPairing A k d g := by
    calc
      ergodicCorrectionPairing A k f
          (A.shift ergodicCorrectionGenerator₁ g - g) =
        ergodicCorrectionPairing A k f (A.shift ergodicCorrectionGenerator₁ g) -
          ergodicCorrectionPairing A k f g :=
            ergodicCorrectionPairing_sub_field A k hf _ _
      _ = ergodicCorrectionPairing A k q g - ergodicCorrectionPairing A k f g := by
        rw [ergodicCorrectionPairing_shift₁ A k hf g]
      _ = ergodicCorrectionPairing A k d g := by
        simpa [d, q] using
          (ergodicCorrectionPairing_sub_test A k hq hf g).symm
  have hnorm : ‖ergodicCorrectionPairing A k f
      (A.shift ergodicCorrectionGenerator₁ g - g)‖ ≤
        (∫ u, ‖f ((k : ℝ)⁻¹ • (-ergodicCorrectionUnit₁) + u) - f u‖
          ∂ergodicCorrectionPlaneVolume) * ‖g‖ := by
    rw [hpair]
    simpa only [hL1] using ergodicCorrectionPairing_norm_le A k hd g
  have hlt := hnorm.trans_lt hk
  simpa only [dist_zero_right] using hlt

private theorem ergodicCorrectionPairing_tendsto_zero_coboundary₂
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : ErgodicShiftSystem H) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ergodicCorrectionPlaneVolume) (g : H) :
    Tendsto (fun k : ℕ+ => ergodicCorrectionPairing A k f
      (A.shift ergodicCorrectionGenerator₂ g - g)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k : ℕ+ =>
      (∫ u, ‖f ((k : ℝ)⁻¹ • (-ergodicCorrectionUnit₂) + u) - f u‖
        ∂ergodicCorrectionPlaneVolume) * ‖g‖) atTop (𝓝 0) := by
    simpa using
      (ergodicCorrection_translationL1_tendsto hf (-ergodicCorrectionUnit₂)).mul_const ‖g‖
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hev := hupper.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with k hk
  let t := ergodicCorrectionStep k ergodicCorrectionUnit₂
  let q : ℝ × ℝ → ℝ := fun u => f (u - t)
  let d : ℝ × ℝ → ℝ := fun u => q u - f u
  have hq : Integrable q ergodicCorrectionPlaneVolume :=
    ergodicCorrection_integrable_translate hf t
  have hd : Integrable d ergodicCorrectionPlaneVolume := hq.sub hf
  have hL1 : (∫ u, ‖d u‖ ∂ergodicCorrectionPlaneVolume) =
      ∫ u, ‖f ((k : ℝ)⁻¹ • (-ergodicCorrectionUnit₂) + u) - f u‖
        ∂ergodicCorrectionPlaneVolume := by
    apply integral_congr_ae
    filter_upwards with u
    simp [d, q, t, ergodicCorrectionStep, sub_eq_add_neg, add_comm, smul_neg]
  have hpair : ergodicCorrectionPairing A k f
      (A.shift ergodicCorrectionGenerator₂ g - g) =
        ergodicCorrectionPairing A k d g := by
    calc
      ergodicCorrectionPairing A k f
          (A.shift ergodicCorrectionGenerator₂ g - g) =
        ergodicCorrectionPairing A k f (A.shift ergodicCorrectionGenerator₂ g) -
          ergodicCorrectionPairing A k f g :=
            ergodicCorrectionPairing_sub_field A k hf _ _
      _ = ergodicCorrectionPairing A k q g - ergodicCorrectionPairing A k f g := by
        rw [ergodicCorrectionPairing_shift₂ A k hf g]
      _ = ergodicCorrectionPairing A k d g := by
        simpa [d, q] using
          (ergodicCorrectionPairing_sub_test A k hq hf g).symm
  have hnorm : ‖ergodicCorrectionPairing A k f
      (A.shift ergodicCorrectionGenerator₂ g - g)‖ ≤
        (∫ u, ‖f ((k : ℝ)⁻¹ • (-ergodicCorrectionUnit₂) + u) - f u‖
          ∂ergodicCorrectionPlaneVolume) * ‖g‖ := by
    rw [hpair]
    simpa only [hL1] using ergodicCorrectionPairing_norm_le A k hd g
  have hlt := hnorm.trans_lt hk
  simpa only [dist_zero_right] using hlt

private theorem ergodicCorrectionPairing_tendsto_zero_of_mem_coboundary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : ErgodicShiftSystem H) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ergodicCorrectionPlaneVolume) {c : H}
    (hc : c ∈ A.coboundarySubmodule) :
    Tendsto (fun k : ℕ+ => ergodicCorrectionPairing A k f c) atTop (𝓝 0) := by
  rcases Submodule.mem_sup.mp hc with ⟨x, hx, y, hy, hxy⟩
  rcases LinearMap.mem_range.mp hx with ⟨g₁, hg₁⟩
  rcases LinearMap.mem_range.mp hy with ⟨g₂, hg₂⟩
  have hlim :=
    (ergodicCorrectionPairing_tendsto_zero_coboundary₁ A hf g₁).add
      (ergodicCorrectionPairing_tendsto_zero_coboundary₂ A hf g₂)
  have hfun : (fun k : ℕ+ => ergodicCorrectionPairing A k f c) =
      (fun k => ergodicCorrectionPairing A k f
          (A.shift ergodicCorrectionGenerator₁ g₁ - g₁) +
        ergodicCorrectionPairing A k f
          (A.shift ergodicCorrectionGenerator₂ g₂ - g₂)) := by
    funext k
    rw [← hxy, ergodicCorrectionPairing_add_field A k hf]
    rw [← hg₁, ← hg₂]
    simp [LinearMap.sub_apply, ergodicCorrectionGenerator₁, ergodicCorrectionGenerator₂]
  rw [hfun]
  simpa using hlim

/-- For every integrable test function, the rescaled pairing of a centered vector tends to zero
in `L²`; this is the integrable extension in §6.2 [`sec:transfer-criteria`]. -/
theorem ergodicCorrection_pairing_tendsto_zero_of_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : ErgodicShiftSystem H) (r : H) (hr : A.mean r = 0)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f ergodicCorrectionPlaneVolume) :
    Tendsto (fun k : ℕ+ => ergodicCorrectionPairing A k f r) atTop (𝓝 0) := by
  have hrclose : r ∈ A.coboundarySubmodule.topologicalClosure :=
    A.meanZero_mem_closure_coboundary hr
  have hcerr : r ∈ closure (A.coboundarySubmodule : Set H) := hrclose
  have hmass : 0 ≤ ∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume :=
    integral_nonneg fun _ => norm_nonneg _
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε / (2 * ((∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) + 1))
  have hden : 0 < (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) + 1 := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c, hc, hdist⟩ := (Metric.mem_closure_iff.mp hcerr) δ hδ
  have hnormrc : ‖r - c‖ < δ := by
    simpa [dist_eq_norm] using hdist
  have hclim := ergodicCorrectionPairing_tendsto_zero_of_mem_coboundary A hf hc
  have hsmall := (Metric.tendsto_nhds.mp hclim) (ε / 2) (by linarith)
  have hsmall' : ∀ᶠ k : ℕ+ in atTop,
      ‖ergodicCorrectionPairing A k f c‖ < ε / 2 := by
    simpa only [dist_zero_right] using hsmall
  have hratio : (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) /
      ((∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) + 1) < 1 :=
    (div_lt_one hden).2 (by linarith)
  have hmassδ : (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) * δ < ε / 2 := by
    dsimp [δ]
    calc
      (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) *
          (ε / (2 * ((∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) + 1))) =
          (ε / 2) * ((∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) /
            ((∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) + 1)) := by
              field_simp [ne_of_gt hden]
      _ < ε / 2 := by
        have hp : 0 < ε / 2 := by linarith
        have hq : 0 < 1 -
            (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) /
              ((∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) + 1) := by linarith
        nlinarith [mul_pos hp hq]
  filter_upwards [hsmall'] with k hk
  have hdecomp : r = c + (r - c) := by abel
  have hsum : ergodicCorrectionPairing A k f r =
      ergodicCorrectionPairing A k f c + ergodicCorrectionPairing A k f (r - c) := by
    calc
      ergodicCorrectionPairing A k f r =
          ergodicCorrectionPairing A k f (c + (r - c)) := by
            exact congrArg (ergodicCorrectionPairing A k f) hdecomp
      _ = ergodicCorrectionPairing A k f c +
          ergodicCorrectionPairing A k f (r - c) :=
        ergodicCorrectionPairing_add_field A k hf c (r - c)
  have hrem := ergodicCorrectionPairing_norm_le A k hf (r - c)
  have hrem' : ‖ergodicCorrectionPairing A k f (r - c)‖ < ε / 2 := by
    calc
      ‖ergodicCorrectionPairing A k f (r - c)‖ ≤
          (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) * ‖r - c‖ := hrem
      _ ≤ (∫ u, ‖f u‖ ∂ergodicCorrectionPlaneVolume) * δ := by
        have hdiff : 0 ≤ δ - ‖r - c‖ := by linarith
        nlinarith [mul_nonneg hmass hdiff]
      _ < ε / 2 := hmassδ
  have htriangle := norm_add_le
      (ergodicCorrectionPairing A k f c) (ergodicCorrectionPairing A k f (r - c))
  have hnorm : ‖ergodicCorrectionPairing A k f r‖ < ε := by
    calc
      ‖ergodicCorrectionPairing A k f r‖ ≤
          ‖ergodicCorrectionPairing A k f c‖ +
            ‖ergodicCorrectionPairing A k f (r - c)‖ := by
              rw [hsum]
              exact htriangle
      _ < ε / 2 + ε / 2 := add_lt_add hk hrem'
      _ = ε := by ring
  simpa [dist_eq_norm] using hnorm

/-- The smooth compactly supported case of the ergodic correction lemma at
§6.2 [`sec:transfer-criteria`]. -/
theorem ergodicCorrection_pairing_tendsto_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : ErgodicShiftSystem H) (r : H) (hr : A.mean r = 0)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    Tendsto (fun k : ℕ+ => ergodicCorrectionPairing A k f r) atTop (𝓝 0) := by
  letI : IsLocallyFiniteMeasure ergodicCorrectionPlaneVolume := by
    change IsLocallyFiniteMeasure (volume : Measure (ℝ × ℝ))
    infer_instance
  letI : IsFiniteMeasureOnCompacts ergodicCorrectionPlaneVolume := inferInstance
  apply ergodicCorrection_pairing_tendsto_zero_of_integrable A r hr
  exact hf.continuous.integrable_of_hasCompactSupport hcompact

end TiltedIsing.Impl

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCylinderSupport
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitHorizontalDensity
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
public import TiltedIsing.Impl.Probability.JointLimitCore
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Complete window convergence and horizontal-face conditioning

§6.3.1 [`sec:hmsos-reconstruction`]. The cylinder convergence from the joint-limit
criterion gives weak convergence on the actual decorated carrier.
The finite-volume Palm counting identity supplies the limiting mass.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Convert the event bound used by the HMSOS switching argument into
the full ℓ¹ total variation used by the countable joint-limit criterion. -/
theorem hmsosJointLimitTV_le_two_of_event_bound
    {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : ℝ) (h : ∀ E : Set α, |μ.real E - ν.real E| ≤ b) :
    jointLimitTV μ ν ≤ 2 * b := by
  have hatoms (m : Measure α) [IsProbabilityMeasure m] (E : Set α) :
      HasSum (fun x : E => m.real {x.1}) (m.real E) := by
    have he : (∑' x : E, m {x.1}) = m E := by
      simpa only [Set.preimage_id_eq, id_eq] using
        (tsum_measure_preimage_singleton (μ := m) (f := id) (Set.to_countable E)
          (fun x _ => measurableSet_singleton x))
    have hsum := ENNReal.hasSum_toReal (ne_of_eq_of_ne he (measure_ne_top m E))
    rw [← ENNReal.tsum_toReal_eq (fun x : E => measure_ne_top m {x.1}), he] at hsum
    exact hsum
  let d (x : α) := μ.real {x} - ν.real {x}
  let E : Set α := {x | 0 ≤ d x}
  have htotal : HasSum d 0 := by
    have hd : HasSum (fun x : (Set.univ : Set α) => d x) (μ.real Set.univ - ν.real Set.univ) :=
      (hatoms μ Set.univ).sub (hatoms ν Set.univ)
    have he : HasSum ((Set.univ : Set α).indicator d) (μ.real Set.univ - ν.real Set.univ) :=
      hasSum_subtype_iff_indicator.mp hd
    simpa only [Set.indicator_univ, Measure.real, measure_univ, ENNReal.toReal_one, sub_self] using he
  have hd : HasSum (fun x : E => d x) (μ.real E - ν.real E) :=
    (hatoms μ E).sub (hatoms ν E)
  have hpos : HasSum (E.indicator d) (μ.real E - ν.real E) :=
    hasSum_subtype_iff_indicator.mp hd
  have heq (x : α) : |d x| = 2 * E.indicator d x - d x := by
    by_cases hx : 0 ≤ d x
    · rw [Set.indicator_of_mem (show x ∈ E from hx), abs_of_nonneg hx]
      ring
    · rw [Set.indicator_of_notMem (show x ∉ E from hx), abs_of_neg (lt_of_not_ge hx)]
      ring
  calc
    jointLimitTV μ ν = 2 * (μ.real E - ν.real E) := by
      unfold jointLimitTV
      change (∑' x, |d x|) = _
      simp_rw [heq]
      simpa using ((hpos.mul_left 2).sub htotal).tsum_eq
    _ ≤ 2 * b := by linarith [le_abs_self (μ.real E - ν.real E), h E]

/-- Product-discrete matching and decoration cylinders determine the weak
limit of the actual joint probability laws. -/
theorem hmsosCommonDiagonal_tendsto_of_cylinders
    {P : ℕ → ProbabilityMeasure HmsosCommonDiagonalData}
    {Q : ProbabilityMeasure HmsosCommonDiagonalData}
    (h : ∀ E W x, Tendsto (fun n => P n (hmsosCylinderRecord E W ⁻¹' {x})) atTop
      (𝓝 (Q (hmsosCylinderRecord E W ⁻¹' {x})))) :
    Tendsto P atTop (𝓝 Q) := by
  let S : Set (Set HmsosCommonDiagonalData) :=
    {U | ∃ (E : Finset (HexVertex × HexVertex)) (W : Finset (Finset HexVertex))
      (x : (E → Bool) × (W → HmsosCommonMarkedList)), U = hmsosCylinderRecord E W ⁻¹' {x}}
  have hπ : IsPiSystem S := by
    rintro _ ⟨E, W, x, rfl⟩ _ ⟨F, Z, y, rfl⟩ ⟨ω, hx, hy⟩
    refine ⟨E ∪ F, W ∪ Z, hmsosCylinderRecord (E ∪ F) (W ∪ Z) ω, ?_⟩
    change hmsosCylinderRecord E W ω = x at hx
    change hmsosCylinderRecord F Z ω = y at hy
    rw [← hx, ← hy]
    ext η
    change (hmsosCylinderRecord E W η = hmsosCylinderRecord E W ω ∧
      hmsosCylinderRecord F Z η = hmsosCylinderRecord F Z ω) ↔
      hmsosCylinderRecord (E ∪ F) (W ∪ Z) η = hmsosCylinderRecord (E ∪ F) (W ∪ Z) ω
    simp only [hmsosCylinderRecord, Prod.mk.injEq, funext_iff]
    constructor
    · rintro ⟨⟨hE,hW⟩,⟨hF,hZ⟩⟩
      exact ⟨fun e => (Finset.mem_union.mp e.2).elim (fun he => hE ⟨e,he⟩)
        (fun he => hF ⟨e,he⟩), fun w =>
        (Finset.mem_union.mp w.2).elim (fun hw => hW ⟨w,hw⟩) (fun hw => hZ ⟨w,hw⟩)⟩
    · rintro ⟨he, hw⟩
      exact ⟨⟨fun e => he ⟨e,Finset.mem_union_left _ e.2⟩,
        fun w => hw ⟨w,Finset.mem_union_left _ w.2⟩⟩,
        ⟨fun e => he ⟨e,Finset.mem_union_right _ e.2⟩,
        fun w => hw ⟨w,Finset.mem_union_right _ w.2⟩⟩⟩
  refine hπ.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨E, W, x, rfl⟩
    exact (isClopen_discrete {x}).2.measurableSet.preimage
      (hmsosCylinderRecord_continuous E W).measurable
  · intro U hU ω hω
    obtain ⟨V, X, hV, hX, hωV, hωX, hVX⟩ := isOpen_prod_iff.mp hU ω.1 ω.2 hω
    obtain ⟨E, v, hv, hvV⟩ := isOpen_pi_iff.mp hV ω.1 hωV
    obtain ⟨W, w, hw, hwX⟩ := isOpen_pi_iff.mp hX ω.2 hωX
    let x := hmsosCylinderRecord E W ω
    refine ⟨hmsosCylinderRecord E W ⁻¹' {x}, ⟨E,W,x,rfl⟩,
      (isClopen_discrete {x}).2.preimage (hmsosCylinderRecord_continuous E W)
        |>.mem_nhds rfl, ?_⟩
    intro η hη
    have he : hmsosCylinderRecord E W η = hmsosCylinderRecord E W ω := hη
    apply hVX
    refine ⟨hvV (fun i hi => ?_), hwX (fun j hj => ?_)⟩
    · rw [show η.1 i = ω.1 i from congrFun (congrArg Prod.fst he) ⟨i, hi⟩]
      exact (hv i hi).2
    · rw [show η.2 j = ω.2 j from congrFun (congrArg Prod.snd he) ⟨j, hj⟩]
      exact (hw j hj).2
  · rintro _ ⟨E, W, x, rfl⟩
    exact h E W x

/-- Specialize the countable joint-limit criterion to the raw decorated
carrier, exchanging the order of the base and decoration coordinates. -/
theorem hmsosCommonDiagonal_tendsto_of_jointLimitLocally
    {P : ℕ → ProbabilityMeasure HmsosCommonDiagonalData}
    {Q : ProbabilityMeasure HmsosCommonDiagonalData}
    (h : jointLimitLocally (fun k => (P k : Measure HmsosCommonDiagonalData).map Prod.swap)
      ((Q : Measure HmsosCommonDiagonalData).map Prod.swap)) :
    Tendsto P atTop (𝓝 Q) := by
  apply hmsosCommonDiagonal_tendsto_of_cylinders
  intro E W x
  have hπ := h W E x.swap
  have he (μ : ProbabilityMeasure HmsosCommonDiagonalData) :
      jointLimitWindowLaw ((μ : Measure HmsosCommonDiagonalData).map Prod.swap) W E {x.swap} =
        (μ : Measure _) (hmsosCylinderRecord E W ⁻¹' {x}) := by
    unfold jointLimitWindowLaw
    rw [Measure.map_map (jointLimitProjection_measurable W E) measurable_swap,
      Measure.map_apply ((jointLimitProjection_measurable W E).comp measurable_swap)
        (measurableSet_singleton _)]
    congr 1
    ext ω
    change (hmsosCylinderRecord E W ω).swap = x.swap ↔ hmsosCylinderRecord E W ω = x
    exact ⟨fun hc => congrArg Prod.swap hc, congrArg Prod.swap⟩
  simp_rw [he, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hπ
  exact ENNReal.tendsto_coe.mp hπ

/-- The joint convergence clause follows from unconditioned convergence
on all admissible sequences. Conditioning uses the exact horizontal-face
mass, and does not require a separate Palm-limit hypothesis. -/
theorem hmsosCommonDiagonalConverges_of_unconditioned
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k)))
        atTop (𝓝 Q)) :
    HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q := by
  obtain ⟨n, Θ₁, Θ₂, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hdensity := hmsosPhysicalLocalLimit_horizontalDensity β θ₁ θ₂ hβ hθ₁ hθ₂
    n Θ₁ Θ₂ hw (fun k => observe (n k) (Θ₁ k) (Θ₂ k)) Q (hQ n Θ₁ Θ₂ hw)
  have hpos : 0 < (Q : Measure HmsosCommonDiagonalData).real
      (physicalPalmCylinder HmsosCommonDecoration) := by
    rw [hdensity]
    positivity
  refine ⟨hpos, fun _ n Θ₁ Θ₂ hw => ⟨hQ n Θ₁ Θ₂ hw, ?_⟩⟩
  apply physicalPalm_conditioning_converges (hQ n Θ₁ Θ₂ hw)
  simp only [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toReal] at hpos
  exact_mod_cast hpos

end
end TiltedIsing.Impl.Transfer
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceBaseFields
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderProbability

/-! # Almost sure validity of the base field of a local limit

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (Corollary 6.14 [`cor:history-joint-diagonal`]: the joint law of the
reference and the groups converges locally) and Lemma 6.15 [`lem:physical-reconstruction`] (the limiting
reference is the orientation field of a tiling).  In every finite volume the base field is the black
orientation field of a torus tiling, hence a valid field (`InterfaceBaseValid`).  Validity is a countable
intersection of conditions on three coordinates, each a cylinder event, so it survives local convergence:
a local limit of laws that are supported on valid fields is supported on valid fields.

* `interfaceJointMeasure_not_valid_null`, `interfaceJointLaw_not_valid_null`: the finite-volume laws are
  supported on valid fields.
* `interfaceJoint_null_of_box`: a null cylinder event of the base field is null in the limit.
* `interfaceBaseValid_ae_of_convergesLocally`: the limit is supported on valid fields.

Source: Corollary 6.14 [`cor:history-joint-diagonal`] §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  Lean:
`interfaceBaseValid_ae_of_convergesLocally`: if `P n` is supported on valid fields for large `n` and
`P` converges locally to `μ` (`InterfaceJointConvergesLocally`), then `μ`-almost every configuration has a
valid base field.  No other premise; no constants.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

theorem measurableSet_not_valid :
    MeasurableSet {c : InterfaceJointLimitConfiguration | ¬ InterfaceBaseValid c.2} :=
  measurableSet_interfaceBaseValid.compl.preimage measurable_snd

/-- **The finite-volume diagonal history law is supported on valid base fields.** -/
theorem interfaceJointMeasure_not_valid_null {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) :
    interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn
      {c | ¬ InterfaceBaseValid c.2} = 0 := by
  unfold interfaceJointMeasure
  rw [Measure.sum_apply _ measurableSet_not_valid]
  refine ENNReal.tsum_eq_zero.mpr fun M => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_interfaceJointEncode U β M)
    measurableSet_not_valid]
  have : (interfaceJointEncode U β M) ⁻¹' {c | ¬ InterfaceBaseValid c.2} = ∅ := by
    ext X
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact interfaceBaseValid_of_matching _ (physicalMatchingEquiv n Θ₁ Θ₂ M.1).property.2
  rw [this]
  simp

/-- **The actual joint law is supported on valid base fields** (`3 ≤ n`, `β` large). -/
theorem interfaceJointLaw_not_valid_null {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) (_ : 3 ≤ (n : ℕ)),
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)
        {c | ¬ InterfaceBaseValid c.2} = 0 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceJointLaw_coe_of_large_beta U
  refine ⟨β₀, fun β hβ θ₁ θ₂ Θ n hn => ?_⟩
  rw [hβ₀ β hβ θ₁ θ₂ Θ n hn]
  exact interfaceJointMeasure_not_valid_null U β hn

/-- **A null cylinder event of the base field is null in the local limit.** -/
theorem interfaceJoint_null_of_box {P : ℕ+ → Measure InterfaceJointLimitConfiguration}
    {μ : Measure InterfaceJointLimitConfiguration} (hconv : InterfaceJointConvergesLocally P μ)
    (C : Finset (ℤ × ℤ)) (E : Set (ℤ × ℤ → Fin 3))
    (hE : ∀ b b' : ℤ × ℤ → Fin 3, (∀ z ∈ C, b z = b' z) → (b ∈ E ↔ b' ∈ E))
    (h : ∀ᶠ n in atTop, P n {c | c.2 ∈ E} = 0) : μ {c | c.2 ∈ E} = 0 := by
  let proj := jointLimitProjection (V := InterfaceJointLimitBase) (W := InterfaceJointLimitSurface)
    (∅ : Finset (ℤ × ℤ)) C
  have hproj : Measurable proj := jointLimitProjection_measurable _ _
  let S := proj '' {c : InterfaceJointLimitConfiguration | c.2 ∈ E}
  have hpre : {c : InterfaceJointLimitConfiguration | c.2 ∈ E} = proj ⁻¹' S := by
    ext c
    constructor
    · intro hc
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c', hc', hcc⟩
      have h2 : C.restrict c'.2 = C.restrict c.2 := congrArg Prod.snd hcc
      have h3 : ∀ z ∈ C, c'.2 z = c.2 z := fun z hz => congrFun h2 ⟨z, hz⟩
      exact (hE _ _ h3).1 hc'
  have hunion : proj ⁻¹' S = ⋃ s ∈ S, proj ⁻¹' {s} := by
    ext c
    simp
  rw [hpre, hunion, measure_biUnion_null_iff (Set.to_countable S)]
  intro s hs
  have hmapμ : μ (proj ⁻¹' {s}) = jointLimitWindowLaw μ ∅ C {s} := by
    unfold jointLimitWindowLaw
    rw [Measure.map_apply hproj (measurableSet_singleton s)]
  have hmapP : ∀ n, P n (proj ⁻¹' {s}) = jointLimitWindowLaw (P n) ∅ C {s} := by
    intro n
    unfold jointLimitWindowLaw
    rw [Measure.map_apply hproj (measurableSet_singleton s)]
  have hlim := hconv ∅ C s
  have hzero : ∀ᶠ n in atTop, jointLimitWindowLaw (P n) ∅ C {s} = 0 := by
    filter_upwards [h] with n hn
    rw [← hmapP n]
    refine le_antisymm ?_ zero_le
    calc P n (proj ⁻¹' {s}) ≤ P n (proj ⁻¹' S) :=
          measure_mono (Set.preimage_mono (Set.singleton_subset_iff.mpr hs))
      _ = P n {c | c.2 ∈ E} := by rw [hpre]
      _ = 0 := hn
  have hlim0 : Tendsto (fun n => jointLimitWindowLaw (P n) ∅ C {s}) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun n hn => hn.symm)
  rw [hmapμ]
  exact tendsto_nhds_unique hlim hlim0

/-- **The base field of a local limit of laws supported on valid fields is almost surely valid.** -/
theorem interfaceBaseValid_ae_of_convergesLocally
    {P : ℕ+ → Measure InterfaceJointLimitConfiguration}
    {μ : Measure InterfaceJointLimitConfiguration} (hconv : InterfaceJointConvergesLocally P μ)
    (h : ∀ᶠ n in atTop, P n {c | ¬ InterfaceBaseValid c.2} = 0) :
    ∀ᵐ c ∂μ, InterfaceBaseValid c.2 := by
  rw [ae_iff]
  have e : {c : InterfaceJointLimitConfiguration | ¬ InterfaceBaseValid c.2} =
      ⋃ w : ℤ × ℤ, {c | c.2 ∈ {b : ℤ × ℤ → Fin 3 |
        ¬ ∃! i : Fin 3, b (honeycombWhiteNeighborCoord w i) = i}} := by
    ext c
    simp [InterfaceBaseValid]
  have e2 : {c : InterfaceJointLimitConfiguration | ¬ InterfaceBaseValid c.2} = _ := e
  rw [e2]
  refine measure_iUnion_null fun w => ?_
  refine interfaceJoint_null_of_box hconv (Finset.univ.image (honeycombWhiteNeighborCoord w)) _
    (fun b b' hbb => ?_) ?_
  · have hh : ∀ i : Fin 3, b (honeycombWhiteNeighborCoord w i) =
        b' (honeycombWhiteNeighborCoord w i) :=
      fun i => hbb _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [Set.mem_setOf_eq, hh]
  · filter_upwards [h] with n hn
    refine le_antisymm ?_ zero_le
    calc P n {c | c.2 ∈ {b : ℤ × ℤ → Fin 3 |
          ¬ ∃! i : Fin 3, b (honeycombWhiteNeighborCoord w i) = i}} ≤
        P n {c | ¬ InterfaceBaseValid c.2} := by
          refine measure_mono fun c hc => ?_
          intro hv
          exact hc (hv w)
      _ = 0 := hn

end

end TiltedIsing.Impl.Transfer

end

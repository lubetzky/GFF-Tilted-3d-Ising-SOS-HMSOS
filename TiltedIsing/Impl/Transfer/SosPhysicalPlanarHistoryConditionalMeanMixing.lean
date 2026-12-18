-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryConditionalShift
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPatchKernel
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryBaseWindows
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The cutoff conditional means are mixing reference cylinders -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical TiltedIsing.Impl.Transfer
noncomputable section

local notation "Edge" => HexVertex × HexVertex

/-- The restricted-kernel probability of a joint window event is a
bounded cylinder function of the same reference tiling. Its finite
window includes both the tested edges and the radius cutoff. -/
def sosHistoryCutoffEventMean {n a b : ℕ+} {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β) (B : SosEnlargedCoefficientScales n a b β)
    (o : DiagonalPoint) (r : ℝ) (A : Finset HexVertex) (C : Finset Edge)
    (E : Set ((C → Bool) × SosPlanarHistoryObservation)) : JointLimitCylinder Edge Bool where
  window := C ∪ sosPlanarRadiusTiles o r
  value := fun x =>
    let p := sosHistoryPatchKernel hβ B (sosPlanarRadiusTiles o r) A
      (Finset.restrict₂ (π := fun _ => Bool) (show _ ⊆ C ∪ _ from Finset.subset_union_right) x)
    let s := Finset.restrict₂ (π := fun _ => Bool) (show C ⊆ C ∪ _ from Finset.subset_union_left) x
    p.toMeasure.real {d | (s,d) ∈ E}
  bound := 1
  bound_nonneg := zero_le_one
  bounded := fun _ => by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

/-- On every actual reference, the cutoff cylinder produces the
physical normalized kernel's conditional event probability. -/
theorem sosHistoryCutoffEventMean_eval_on_reference
    {n a b n' a' b' : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (hβ : sosPlanarKernelThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β) (B' : SosEnlargedCoefficientScales n' a' b' β)
    (M : RootingVolumeTorusTiling n' a' b')
    (D : SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β r o)
    (A : Finset HexVertex) (C : Finset Edge)
    (E : Set ((C → Bool) × SosPlanarHistoryObservation)) :
    (sosHistoryCutoffEventMean hβ B o r A C E).eval (hmsosPhysicalReferenceEdgeField M) =
      (sosPlanarNormalizedHistoryKernel hβ B' D.tiles
        ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
          D.inReference⟩ A).toMeasure.real
        {d | (C.restrict (hmsosPhysicalReferenceEdgeField M),d) ∈ E} := by
  change (sosHistoryPatchKernel hβ B (sosPlanarRadiusTiles o r) A
    ((sosPlanarRadiusTiles o r).restrict (hmsosPhysicalReferenceEdgeField M))).toMeasure.real _ = _
  rw [sosHistoryPatchKernel_eq_on_reference hβ B B' M D A]
  rfl

/-- The two localized conditional means have vanishing reference
covariance under the diagonal mixing clause. -/
theorem sosHistoryCutoffEventMean_mixing_of_source
    {n a b : ℕ+} {β θ₁ θ₂ : ℝ} {hβ : 0 < β}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (hmix : HmsosMixingLozengeLaw L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (hβ' : sosPlanarKernelThreshold ≤ β) (B : SosEnlargedCoefficientScales n a b β)
    (p q : DiagonalPoint) (r s : ℝ) (A W : Finset HexVertex) (C D : Finset Edge)
    (E : Set ((C → Bool) × SosPlanarHistoryObservation))
    (F : Set ((D → Bool) × SosPlanarHistoryObservation)) :
    let f := sosHistoryCutoffEventMean hβ' B p r A C E
    let g := sosHistoryCutoffEventMean hβ' B q s W D F
    let μ := (Q : Measure SosHistoryJointRecord).map sosHistoryRecordEdgeField
    Tendsto (fun u : HexCoord => jointLimitCovariance μ f.eval
      (fun x => g.eval (x ∘ translatedEdge u))) cofinite (𝓝 0) := by
  intro f g μ
  have hm := (sosHistoryJoint_referenceBaseMixing_of_source hθ₁ hθ₂ L hL hmix hQ) f g
  have ht : Tendsto (Multiplicative.ofAdd : HexCoord → Multiplicative HexCoord)
      cofinite cofinite := Multiplicative.ofAdd.injective.tendsto_cofinite
  apply (hm.comp ht).congr
  intro u
  dsimp only [Function.comp_apply]
  congr 1
  funext x
  congr 1
  funext e
  change x (translatedEdge (-((Multiplicative.ofAdd u)⁻¹).toAdd) e) = x (translatedEdge u e)
  simp

/-- Reference averages of a cylinder converge to its integral under the
actual joint limit's reference marginal. The equality with the finite
reference law holds at every temperature-admissible scale. -/
theorem sosHistoryReferenceCylinder_average_tendsto
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (f : JointLimitCylinder Edge Bool)
    (hscale : ∀ᶠ j in atTop, Nonempty (SosEnlargedCoefficientScales (n j) (a j) (b j) β))
    (hβ' : sosKernelTemperatureThreshold ≤ β) :
    Tendsto (fun j => sosImageExpectation β (fun M : RootingVolumeTorusTiling (n j) (a j) (b j) =>
      f.eval (hmsosPhysicalReferenceEdgeField M))) atTop
      (𝓝 (∫ x, f.eval x ∂((Q : Measure SosHistoryJointRecord).map sosHistoryRecordEdgeField))) := by
  let V := f.window
  have hweak := sosHistoryCode_tendsto_of_cylinderTV (hQ.localTV n a b hw)
  have hm := sosHistoryJointLimit_referenceMarginal hβ L hL o n a b hw Q hweak
  let η : Measure (Edge → Bool) :=
    (Q : Measure SosHistoryJointRecord).map sosHistoryRecordEdgeField
  have href : η = (((hmsosLozengeProbabilityLaw L).map
      (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})) : Measure (PhysicalPalmDiagonalData PUnit.{1})).map Prod.fst := by
    rw [← hm]
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst sosHistoryJointReference_continuous.measurable]
    rfl
  have hmap : η.map V.restrict = sosHistoryReferenceWindowLimit L V := by
    rw [href, Measure.map_map (Finset.measurable_restrict V) measurable_fst]
    rfl
  have hi : (∫ x, f.eval x ∂η) =
      ∑ t, (sosHistoryReferenceWindowLimit L V).real {t} * f.value t := by
    have hf : Measurable f.value := measurable_of_countable _
    have hfin : Integrable f.value (sosHistoryReferenceWindowLimit L V) :=
      Integrable.of_bound hf.aestronglyMeasurable f.bound
        (ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using f.bounded t))
    change (∫ x, f.value (V.restrict x) ∂η) = _
    rw [← integral_map (Finset.measurable_restrict V).aemeasurable hf.aestronglyMeasurable,
      hmap, integral_fintype hfin]
    simp only [smul_eq_mul]
    rfl
  rw [hi]
  have ht := sosHistoryReferenceWindow_tendsto hβ L hL n a b hw V
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hb : 0 < f.bound + 1 := by linarith [f.bound_nonneg]
  have he := (Metric.tendsto_nhds.1 ht) (ε / (f.bound + 1)) (div_pos hε hb)
  filter_upwards [hscale, he] with j hB hj
  change dist (sosImageExpectation β (fun M : RootingVolumeTorusTiling (n j) (a j) (b j) =>
    f.value (V.restrict (hmsosPhysicalReferenceEdgeField M)))) _ < ε
  rw [sosHistoryReferenceWindow_expectation hB.some hβ hβ' V f.value, Real.dist_eq]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hj
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  let err (t : V → Bool) :=
    (sosHistoryReferenceWindowLaw (n := n j) (a := a j) (b := b j) β hβ V).real {t} -
      (sosHistoryReferenceWindowLimit L V).real {t}
  calc
    |∑ t, err t * f.value t| ≤ ∑ t, |err t * f.value t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ t, |err t|) * f.bound := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (f.bounded t) (abs_nonneg _)
    _ < ε := by
      change (∑ t, |err t|) < ε / (f.bound + 1) at hj
      have h := (lt_div_iff₀ hb).mp hj
      have hn : 0 ≤ ∑ t, |err t| := Finset.sum_nonneg fun t _ => abs_nonneg _
      nlinarith

end
end TiltedIsing.Impl.Transfer
end

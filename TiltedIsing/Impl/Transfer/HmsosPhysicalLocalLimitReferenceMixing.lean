-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointSiteKernel
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMatchingAction

/-! # Mixing of the raw fixed-sector reference data

The edge-indicator reference of Lemma 6.7 [`lem:joint-limit`] is the equivariant
image of the mixing plane tiling law (§6.3.1 [`sec:hmsos-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open scoped Classical Topology TiltedIsing.Impl.Transfer
noncomputable section

local notation "Edges" => HexVertex × HexVertex
local notation "ShiftGroup" => Multiplicative HexCoord

private def edgeShift (z : ShiftGroup) (x : Edges → Bool) : Edges → Bool :=
  fun e => x (z⁻¹ • e)

private theorem edgeShift_measurable (z : ShiftGroup) : Measurable (edgeShift z) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem edgeShift_observe (z : ShiftGroup) (M : PlaneHoneycombMatching) :
    edgeShift z (hmsosRawMatchingObservation M) =
      hmsosRawMatchingObservation (translatePlaneMatching (-z.toAdd) M) := by
  rw [hmsosRawMatchingObservation_translate]
  funext e
  change hmsosRawMatchingObservation M
    (translateHex (-(z⁻¹).toAdd) e.1, translateHex (-(z⁻¹).toAdd) e.2) = _
  simp

private theorem edgeMixing (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (E F : Set (Edges → Bool)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    let μ := L.measure.map hmsosRawMatchingObservation
    Tendsto (fun z : ShiftGroup => μ.real (E ∩ edgeShift z ⁻¹' F)) cofinite
      (𝓝 (μ.real E * μ.real F)) := by
  dsimp only
  have hm := hmsosRawMatchingObservation_continuous.measurable
  have ht := (hmix (hmsosRawMatchingObservation ⁻¹' E)
    (hmsosRawMatchingObservation ⁻¹' F) (hm hE) (hm hF)).comp
    ((neg_injective.comp Multiplicative.toAdd.injective : Function.Injective
      (fun z : ShiftGroup => -z.toAdd)).tendsto_cofinite)
  rw [map_measureReal_apply hm hE, map_measureReal_apply hm hF]
  apply ht.congr
  intro z
  rw [map_measureReal_apply hm (hE.inter (edgeShift_measurable z hF))]
  have heq : hmsosRawMatchingObservation ⁻¹' (E ∩ edgeShift z ⁻¹' F) =
      (hmsosRawMatchingObservation ⁻¹' E) ∩
        translatePlaneMatching (-z.toAdd) ⁻¹' (hmsosRawMatchingObservation ⁻¹' F) := by
    ext M
    simp only [Set.mem_preimage, Set.mem_inter_iff, edgeShift_observe]
  rw [heq]
  rfl

/-- Fixed-sector mixing transfers to every bounded raw reference cylinder.
A Boolean window has finitely many assignments, so its covariance is a
finite linear combination of mixing event covariances. -/
theorem hmsosJointReferenceBaseMixing (L : StationaryErgodicLozengeLaw)
    (hmix : HmsosMixingLozengeLaw L) :
    JointLimitBaseMixing (G := ShiftGroup)
      (((hmsosLozengeProbabilityLaw L).map
        (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})).map
          Prod.fst : Measure (Edges → Bool)) := by
  let μ := L.measure.map hmsosRawMatchingObservation
  have hμ : (((hmsosLozengeProbabilityLaw L).map
        (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})).map
          Prod.fst : Measure (Edges → Bool)) = μ := by
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_fst hmsosDiagonalMatchingObservation_continuous.measurable
  rw [hμ]
  intro f g
  let E (a : f.window → Bool) : Set (Edges → Bool) := f.window.restrict ⁻¹' {a}
  let F (b : g.window → Bool) : Set (Edges → Bool) := g.window.restrict ⁻¹' {b}
  have he (a) : MeasurableSet (E a) :=
    (measurableSet_singleton _).preimage (Finset.measurable_restrict f.window)
  have hf (b) : MeasurableSet (F b) :=
    (measurableSet_singleton _).preimage (Finset.measurable_restrict g.window)
  have hpres (z : ShiftGroup) (b) : μ.real (edgeShift z ⁻¹' F b) = μ.real (F b) := by
    have hm := hmsosRawMatchingObservation_continuous.measurable
    unfold μ
    rw [map_measureReal_apply hm (edgeShift_measurable z (hf b)), map_measureReal_apply hm (hf b)]
    unfold Measure.real
    congr 1
    have hpre : hmsosRawMatchingObservation ⁻¹' (edgeShift z ⁻¹' F b) =
        translatePlaneMatching (-z.toAdd) ⁻¹' (hmsosRawMatchingObservation ⁻¹' F b) := by
      ext x
      simp only [Set.mem_preimage, edgeShift_observe]
    rw [hpre, L.stationary_set z.toAdd _ (hm (hf b))]
  let : IsProbabilityMeasure L.measure := L.probability
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmsosRawMatchingObservation_continuous.measurable.aemeasurable).2 inferInstance
  let I (A : Set (Edges → Bool)) := A.indicator (fun _ => (1 : ℝ))
  have hint (A : Set (Edges → Bool)) (hA : MeasurableSet A) : Integrable (I A) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hval (k : JointLimitCylinder Edges Bool) (x : Edges → Bool) :
      k.eval x = ∑ a : k.window → Bool, k.value a * I (k.window.restrict ⁻¹' {a}) x := by
    rw [Finset.sum_eq_single (k.window.restrict x)]
    · simp [I, JointLimitCylinder.eval]
    · intro a _ ha
      simp [I, Ne.symm ha]
    · simp
  have hcov (z : ShiftGroup) :
      jointLimitCovariance μ f.eval (g.eval ∘ edgeShift z) =
        ∑ a : f.window → Bool, ∑ b : g.window → Bool,
          f.value a * g.value b *
            (μ.real (E a ∩ edgeShift z ⁻¹' F b) - μ.real (E a) * μ.real (F b)) := by
    have h₁ : f.eval = fun x => ∑ a : f.window → Bool, f.value a * I (E a) x :=
      funext (hval f)
    have h₂ : g.eval ∘ edgeShift z =
        fun x => ∑ b : g.window → Bool, g.value b * I (edgeShift z ⁻¹' F b) x := by
      funext x
      exact hval g (edgeShift z x)
    have hmul (a : f.window → Bool) (b : g.window → Bool) (x : Edges → Bool) :
        (f.value a * I (E a) x) * (g.value b * I (edgeShift z ⁻¹' F b) x) =
          (f.value a * g.value b) * I (E a ∩ edgeShift z ⁻¹' F b) x := by
      by_cases h₁ : x ∈ E a <;> by_cases h₂ : x ∈ edgeShift z ⁻¹' F b <;>
        simp [I, h₁, h₂]
    have hI (A : Set (Edges → Bool)) (hA : MeasurableSet A) (c : ℝ) :
        (∫ x, c * I A x ∂μ) = c * μ.real A := by
      rw [integral_const_mul]
      exact congrArg (c * ·) (integral_indicator_one hA)
    have hmeanF : (∫ x, f.eval x ∂μ) =
        ∑ a : f.window → Bool, f.value a * μ.real (E a) := by
      rw [h₁, integral_finsetSum _ (fun a _ => (hint _ (he a)).const_mul _)]
      exact Finset.sum_congr rfl fun a _ => hI _ (he a) _
    have hmeanG : (∫ x, (g.eval ∘ edgeShift z) x ∂μ) =
        ∑ b : g.window → Bool, g.value b * μ.real (F b) := by
      rw [h₂, integral_finsetSum _
        (fun b _ => (hint _ (edgeShift_measurable z (hf b))).const_mul _)]
      apply Finset.sum_congr rfl
      intro b _
      rw [hI _ (edgeShift_measurable z (hf b)), hpres]
    have hprod : (∫ x, f.eval x * (g.eval ∘ edgeShift z) x ∂μ) =
        ∑ a : f.window → Bool, ∑ b : g.window → Bool,
          (f.value a * g.value b) * μ.real (E a ∩ edgeShift z ⁻¹' F b) := by
      rw [h₁, h₂]
      simp_rw [Finset.sum_mul, Finset.mul_sum, hmul]
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
        (hint _ ((he a).inter (edgeShift_measurable z (hf b)))).const_mul _)]
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_finsetSum _ (fun b _ =>
        (hint _ ((he a).inter (edgeShift_measurable z (hf b)))).const_mul _)]
      exact Finset.sum_congr rfl fun b _ => hI _ ((he a).inter (edgeShift_measurable z (hf b))) _
    unfold jointLimitCovariance
    rw [hprod, hmeanF, hmeanG]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  change Tendsto (fun z : ShiftGroup => jointLimitCovariance μ f.eval (g.eval ∘ edgeShift z))
    cofinite (𝓝 0)
  simp_rw [hcov]
  have ht (a : f.window → Bool) (b : g.window → Bool) :
      Tendsto (fun z : ShiftGroup => f.value a * g.value b *
        (μ.real (E a ∩ edgeShift z ⁻¹' F b) - μ.real (E a) * μ.real (F b))) cofinite (𝓝 0) := by
    have h₀ : Tendsto (fun z : ShiftGroup => μ.real (E a ∩ edgeShift z ⁻¹' F b))
        cofinite (𝓝 (μ.real (E a) * μ.real (F b))) := edgeMixing L hmix _ _ (he a) (hf b)
    have h := (h₀.sub (tendsto_const_nhds (x := μ.real (E a) * μ.real (F b)))).const_mul
      (f.value a * g.value b)
    simpa only [sub_self, mul_zero] using h
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => ht a b)

end
end TiltedIsing.Impl.Transfer
end

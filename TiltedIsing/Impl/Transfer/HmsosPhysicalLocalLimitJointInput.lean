-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointMarginal
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointCriterion
import TiltedIsing.Impl.Hmsos.ConditionalLocalityMetric

/-! # Construct the joint-limit input on the actual diagonal carrier -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal Topology
noncomputable section

/-- The triangle union of a finite collection of observation windows. -/
def hmsosJointWindowUnion (W : Finset (Finset HexVertex)) : Finset HexVertex :=
  W.biUnion id

theorem hmsosJointWindow_subset_union (W : Finset (Finset HexVertex)) (A : W) :
    A.val ⊆ hmsosJointWindowUnion W :=
  fun _ hv => Finset.mem_biUnion.mpr ⟨A.val, A.property, hv⟩

/-- Every finite union of observation windows lies in a fixed ball.
The chosen radius is a finite maximum of path lengths. -/
def jointWindowPathLength (v : HexVertex) : ℕ :=
  (hmsosHoneycombLiftMetricComparison (v := v) (w := blackVertex 0)).choose.length

/-- Add the fixed window margin to the variable locality radius. -/
def hmsosJointWindowRadius (W : Finset (Finset HexVertex)) (r : ℕ) : ℕ :=
  r + 2 * ((hmsosJointWindowUnion W).sup jointWindowPathLength + 1)

theorem hmsosJointWindowUnion_mem_halfBall (W : Finset (Finset HexVertex)) (r : ℕ)
    (v : HexVertex) (hv : v ∈ hmsosJointWindowUnion W) :
    v ∈ honeycomb.ball (blackVertex 0) ((hmsosJointWindowRadius W r / 2 : ℕ) : ℕ∞) := by
  have hlen : jointWindowPathLength v ≤ (hmsosJointWindowUnion W).sup jointWindowPathLength :=
    Finset.le_sup hv
  have hlt : jointWindowPathLength v < hmsosJointWindowRadius W r / 2 := by
    unfold hmsosJointWindowRadius
    omega
  change honeycomb.edist v (blackVertex 0) < _
  exact ((hmsosHoneycombLiftMetricComparison (v := v) (w := blackVertex 0)).choose.edist_le).trans_lt
    (by exact_mod_cast hlt)

def sourceJointLaw {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hβ : 0 < β) :
    ProbabilityMeasure HmsosCommonDiagonalData :=
  physicalPalmDiagonalLaw β hβ (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)

def sourceJointSwappedLaw (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    ProbabilityMeasure (HmsosCommonDecoration × ((HexVertex × HexVertex) → Bool)) :=
  (sourceJointLaw (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ).map Prod.swap

/-- The actual physical coupling satisfies the concrete cylinder hypotheses
once the annealed TV estimate has been obtained on the same tiling law. -/
theorem hmsosSourceJointLimitHypotheses_of_tilingAnnealed
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (L : StationaryErgodicLozengeLaw) (hL : HmsosDiagonalReferenceLimit β θ₁ θ₂ L)
    (margin : ℕ) (δ : Finset (Finset HexVertex) → ℕ → ℝ)
    (hδ : ∀ W, Tendsto (δ W) atTop (𝓝 0))
    (hAnnealed : ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ (W : Finset (Finset HexVertex)) (r : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ k in atTop,
          let μ := sourceJointSwappedLaw β hβ (n k) (Θ₁ k) (Θ₂ k)
          let R := hmsosJointWindowRadius W (r + margin)
          let o := blackVertex 0
          (∫ p : HmsosCommonDecoration × ((HexVertex × HexVertex) → Bool),
            jointLimitTV (jointLimitConditional (μ : Measure _) W p.2)
            (hmsosRawFiniteTilingJointKernel β W o R
              ((hmsosRawRadiusPatchEdges o R).restrict p.2)) ∂(μ : Measure _)) ≤ δ W r + ε) :
    ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∃ D : JointLimitHypotheses (HexVertex × HexVertex) (Finset HexVertex) Bool HmsosCommonMarkedList,
        (D.P = fun k => (sourceJointSwappedLaw β hβ (n k) (Θ₁ k) (Θ₂ k) : Measure _)) ∧
        D.baseLimit = (((hmsosLozengeProbabilityLaw L).map
          (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})).map
            Prod.fst : Measure ((HexVertex × HexVertex) → Bool)) := by
  intro n Θ₁ Θ₂ hw
  let μ := fun k => sourceJointSwappedLaw β hβ (n k) (Θ₁ k) (Θ₂ k)
  let p := ((hmsosLozengeProbabilityLaw L).map
    (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})).map Prod.fst
  let o := blackVertex 0
  let D : JointLimitHypotheses (HexVertex × HexVertex) (Finset HexVertex) Bool HmsosCommonMarkedList :=
    { P := fun k => (μ k : Measure _)
      probability := fun _ => inferInstance
      baseLimit := p
      baseProbability := inferInstance
      baseConverges := by
        intro C η
        let E : Set ((HexVertex × HexVertex) → Bool) := {x | ∀ i ∈ C, x i = η i}
        have hE : IsClopen E := by
          have h : E = (C.restrict : ((HexVertex × HexVertex) → Bool) → C → Bool) ⁻¹'
              {C.restrict η} := by
            ext x
            exact ⟨fun hx => funext (fun i : C => hx i.val i.property),
              fun hx i hi => congrFun hx ⟨i, hi⟩⟩
          rw [h]
          exact (isClopen_discrete _).preimage (continuous_pi fun i : C => continuous_apply i.val)
        have hbase := hmsosJointReferenceMarginal_tendsto_of_diagonalReferenceLimit hβ L hL
          n Θ₁ Θ₂ hw (fun k => hmsosReferenceFiberObservationSystem (n k) (Θ₁ k) (Θ₂ k))
        have hconv := ENNReal.continuous_coe.continuousAt.tendsto.comp
          (physicalPalm_tendsto_measure_clopen hbase E hE)
        convert hconv using 1
        · funext k
          let ν := sourceJointLaw (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k) β hβ
          change (μ k).toMeasure (Prod.snd ⁻¹' E) = (↑((ν.map Prod.fst) E) : ℝ≥0∞)
          have hm : (μ k).toMeasure.map Prod.snd = (ν.map Prod.fst).toMeasure := by
            simp only [μ, sourceJointSwappedLaw, ProbabilityMeasure.toMeasure_map]
            exact Measure.map_map measurable_snd measurable_swap
          rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← hm,
            Measure.map_apply measurable_snd hE.2.measurableSet]
        · rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      B := fun W r => hmsosRawRadiusPatchEdges o (hmsosJointWindowRadius W (r + margin))
      K := fun W r => hmsosRawFiniteTilingJointKernel β W o (hmsosJointWindowRadius W (r + margin))
      markov := fun _ _ => inferInstance
      delta := δ
      delta_zero := hδ
      annealed := hAnnealed n Θ₁ Θ₂ hw }
  exact ⟨D, rfl, rfl⟩

/-- Apply the countable-data joint-limit criterion to the faithful
observation of the actual physical Gibbs law. The averaged
bound is stated on that law and the period-independent finite patch
kernel (Lemma 6.7 [`lem:joint-limit`]; §6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosCommonDiagonalConverges_of_tilingAnnealed
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hL : HmsosDiagonalReferenceLimit β θ₁ θ₂ L)
    (δ : Finset (Finset HexVertex) → ℕ → ℝ)
    (hδ : ∀ W, Tendsto (δ W) atTop (𝓝 0))
    (hAnnealed : ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ (W : Finset (Finset HexVertex)) (r : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ k in atTop,
          let μ := sourceJointSwappedLaw β hβ (n k) (Θ₁ k) (Θ₂ k)
          let R := hmsosJointWindowRadius W r
          let o := blackVertex 0
          (∫ p : HmsosCommonDecoration × ((HexVertex × HexVertex) → Bool),
            jointLimitTV (jointLimitConditional (μ : Measure _) W p.2)
            (hmsosRawFiniteTilingJointKernel β W o R
              ((hmsosRawRadiusPatchEdges o R).restrict p.2)) ∂(μ : Measure _)) ≤ δ W r + ε) :
    ∃! Q : ProbabilityMeasure HmsosCommonDiagonalData,
      HmsosCommonDiagonalConverges β θ₁ θ₂ hmsosReferenceFiberObservationSystem Q := by
  apply hmsosCommonDiagonalConverges_of_jointLimitHypotheses hβ hθ₁ hθ₂
  intro n Θ₁ Θ₂ hw
  obtain ⟨D, hD, _⟩ := hmsosSourceJointLimitHypotheses_of_tilingAnnealed hβ
    L hL 0 δ hδ (by simpa only [Nat.add_zero] using hAnnealed) n Θ₁ Θ₂ hw
  refine ⟨D, hD.trans ?_⟩
  funext k
  exact ProbabilityMeasure.toMeasure_map _

end
end TiltedIsing.Impl.Transfer
end

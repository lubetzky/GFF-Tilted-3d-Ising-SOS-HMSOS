-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExport
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPlane
import TiltedIsing.Impl.RG.CriticalFlowCofinalTori
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawMeasurableMixing

/-! # Identifying the canonical bulk response from the native T3 comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Topology Transfer

/-- Positive-source T3 and the zero-source floor on the same normalization
construct the canonical plane probability without a pressure chart.
The geometry cutoff accounts for short tori with parallel edge orbits
(Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalPacketFive_canonicalPlaneLimit_of_source_and_denominator
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ) (B : HmsosCanonicalAnalyticBulkResponse)
    (r C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)
    (hr : ∀ E, 0 < r E)
    (hshape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H)
    (hcofinal : ∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ F.tori) ∧
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hden : ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ∅ ≤ (T.scale : ℕ) →
      c * hmsosCanonicalSourceNormalization T D Δ ≤ ∑' M : RGTorusPerfectEdgeMatching T,
        interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M)
    (hs : PhysicalT3SourceAt hb hξ w D Δ (fun E => (B.sourceFunctional E).limit) r C N H)
    {Ngeo : ℕ}
    (hgeo : ∀ T : RGTorusShape, Ngeo ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    HmsosCanonicalPlaneLimitAt F hb hξ w B r (fun E => 4 * C E / c)
      (fun E => max Ngeo (max (N ∅) (N E))) := by
  refine coefficientRgCanonicalPlaneLimit_of_sourceMgfComparison hb hξ w B r _
    hr _ H hshape hcofinal ?_
  intro E T hT hN A hA
  have ht := hshape T hT
  have hn : max (N ∅) (N E) ≤ (T.scale : ℕ) := (le_max_right ..).trans hN
  exact physicalT3_canonical_of_source hb hξ w D Δ _ r C N H hs T hT ht
    (rgTorusPerfectEdgeMatching_nonempty T) (hgeo T ((le_max_left ..).trans hN) ht)
    E A hA hc hn (hden T hT ((le_max_left ..).trans hn))

/-- An eventual singleton floor on one cofinal sequence gives the positive
orientation densities required by the lozenge-law carrier. The canonical
source estimate identifies the response and proves mixing before any other
sequence is chosen (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalPacketFive_canonicalLawAt_of_planeLimit_and_orientationLower
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (B : HmsosCanonicalAnalyticBulkResponse) (r C : Finset CoefficientRgEdge → ℝ)
    (N : Finset CoefficientRgEdge → ℕ)
    (hr : ∀ E, 0 < r E) (hRad : ∀ E, r E ≤ (B.sourceFunctional E).radius)
    (hPlane : HmsosCanonicalPlaneLimitAt F hb hξ w B r C N)
    (U : ℕ+ → RGTorusShape) (hU : ∀ k, U k ∈ F.tori)
    (hscaleU : Tendsto (fun k => ((U k).scale : ℕ)) atTop atTop)
    (horient : ∀ i : Fin 3, ∃ δ > (0 : ℝ),
      ∀ᶠ k : ℕ+ in atTop, δ ≤ coefficientRgCanonicalCylinderMass
        (coefficientRgCanonicalLaw F hb hξ (U k) (hU k) w (rgTorusPerfectEdgeMatching_nonempty (U k)))
        {blackVertex 0} (fun _ => i)) :
    ∃ ν : StationaryErgodicLozengeLaw,
      HmsosMixingLozengeLaw ν ∧ CoefficientRgCanonicalInfiniteVolumeLaw F hb hξ w ν ∧
      ∃ R : CoefficientRgBulkSourceResponseData ν,
        R.C = B.C ∧ R.s₀ = B.s₀ ∧ R.sourceFunctional = B.sourceFunctional ∧
        ∀ E, r E ≤ (R.sourceFunctional E).radius ∧
          ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori),
            Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop →
            ∃ hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)),
              (∀ (S : Finset HexVertex) (η : S → Fin 3),
                Tendsto (fun k => coefficientRgCanonicalCylinderMass
                  (coefficientRgCanonicalLaw F hb hξ (T k) (hT k) w (hne k)) S η)
                  atTop (𝓝 (ν.measure.real {M | ∀ v : S, M.val v.val = η v}))) ∧
              ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
                ∀ k : ℕ+, N E ≤ ((T k).scale : ℕ) →
                  ‖coefficientRgCanonicalSourceMgf F hb hξ (T k) (hT k) w (hne k) E A -
                    Complex.exp ((R.sourceFunctional E).limit A)‖ ≤
                    C E * Real.rpow ((T k).scale : ℝ) (-(1 / 2)) := by
  obtain ⟨L, hne, hstat, hmgf, hcyl, hrate⟩ := hPlane
  let μ := (L : Measure Lozenge.PlaneHoneycombMatching)
  let : IsProbabilityMeasure μ := L.prop
  have hgerm (E : Finset CoefficientRgEdge) : hmsosPlaneSourceMgf μ E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A) := by
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) (hr E)] with A hA
    rw [Metric.mem_ball, dist_zero_right] at hA
    exact hmgf E A hA.le
  have hmix := hmsosCanonical_eventMixing_of_bulkSource μ hstat B hgerm
  have hdensity (i : Fin 3) : 0 < μ.real {M | M.val (blackVertex 0) = i} := by
    obtain ⟨δ, hδ, hfloor⟩ := horient i
    let S : Finset HexVertex := {blackVertex 0}
    have he : {M : Lozenge.PlaneHoneycombMatching | ∀ v : S, M.val v.val = i} =
        {M | M.val (blackVertex 0) = i} := by
      ext M
      simp [S, Subtype.forall]
    have hl := hcyl U hU hscaleU S (fun _ => i)
    rw [he] at hl
    exact hδ.trans_le (ge_of_tendsto hl hfloor)
  let ν : StationaryErgodicLozengeLaw :=
    { measure := μ
      probability := inferInstance
      stationary_integral := fun k g hg => by
        have hf := measurable_translatePlaneMatching (-k)
        have hgi : AEStronglyMeasurable g (μ.map (translatePlaneMatching (-k))) := by
          rw [hstat]
          exact hg.aestronglyMeasurable
        have hi := integral_map hf.aemeasurable hgi
        rw [hstat] at hi
        exact hi.symm
      stationary_set := fun k S hS => by
        rw [← Measure.map_apply (measurable_translatePlaneMatching (-k)) hS, hstat]
      ergodic := hmsosCanonical_ergodic_of_eventMixing μ hmix
      density_positive := hdensity }
  let R := hmsosCanonicalBulkResponse_of_mgfGerm ν B hgerm
  refine ⟨ν, hmix, ⟨U, hU, hscaleU, fun k => hne _ (hU k), hcyl U hU hscaleU⟩,
    R, rfl, rfl, rfl, fun E => ⟨hRad E, ?_⟩⟩
  intro T hT hscale
  refine ⟨fun k => hne _ (hT k), hcyl T hT hscale, ?_⟩
  exact fun A hA k hk => hrate E (T k) (hT k) hk A hA

end TiltedIsing.Impl.RG.Packet3

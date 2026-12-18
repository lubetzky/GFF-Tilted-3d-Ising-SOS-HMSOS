-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingKineticRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # Signed auxiliary limits on the grouped ordinary cut index -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann PlaneContract

/-- A raw ordinary cut with the logarithmic factor included in its measure.
The geometry can be the auxiliary torus or its prescribed planar limit. -/
@[expose] noncomputable def finiteWindowGroupedOrdinaryCutAt
    (G : NativePositionShellGeometry) (U : SelectedPlaneWords)
    {r : ℕ} (p : FiniteWindowGroupedCutIndex r) :
    VM (finiteWindowGroupedCut p.1 p.2).degree 0 :=
  (finiteWindowGroupedCut p.1 p.2).coefficient G 0
    (fun i => selectedPlaneDirections ∘ (p.1 i).2)
    (Fin.elim0 : Fin 0 → Σ i : Fin (r+1), Fin 0)
    (fun i => U (p.1 i).1.val 0 (p.1 i).2 Fin.elim0) (fun _ => 1) ((r+1 : ℂ)⁻¹)

/-- Each grouped ordinary cut converges under the auxiliary kinetic test to
the signed undivided plane contact on the same ordered labels. -/
theorem finiteWindowGroupedOrdinaryKinetic_tendsto_of_movingInput_and_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (z : ℝ → ℂ) (z₀ : ℂ), ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ {r : ℕ} (p : FiniteWindowGroupedCutIndex r)
        (U : {B : ℝ // 0 < B} → SelectedPlaneWords) (V : SelectedPlaneWords)
        (cap : ℝ≥0∞), cap ≠ ⊤ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Δ := (packet7C3Parameters D).sqrtDisc
      let R := ((2 : ℝ)^j)⁻¹
      let Side := {B : ℝ // 0 < B}
      let l : Filter Side := comap Subtype.val atTop
      let T (B : Side) := c/2 * B.val
      let hT (B : Side) : Fact (0 < T B) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
      let mass (B : Side) {f : ℕ} (μ : VM f 0) :=
        letI : Fact (0 < R*T B) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) (hT B).out⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T B) κ (R • x) ∂μ.variation
      let row (Y : SelectedPlaneWords) (k : Fin (r+1)) :=
        Y (p.1 k).1.val 0 (p.1 k).2 Fin.elim0
      let K := finiteWindowGroupedCut p.1 p.2
      let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
      let plane := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z₀) V p
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      (∀ B k, IsFiniteMeasure (row (U B) k).variation) →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(row V k).variation) < ⊤) →
      (∀ᶠ B in l, ∀ k, mass B (row (U B) k) ≤ cap ∧ mass B (row V k) ≤ cap) →
      (∀ k, Tendsto (fun B => mass B (row (U B) k - row V k)) l (𝓝 0)) →
      Tendsto (fun B : Side =>
        letI := hT B
        let ν := finiteWindowGroupedOrdinaryCutAt
          (selectedTorusGeometryAtRatio D (z B.val) j B.val) (U B) p
        let a : ℂ := (Real.sqrt ((c/2)^3 * Δ) : ℂ)⁻¹
        nativeKineticTestTwo c B.val
          (nativeSuccessorPairedJetWord c B.val (T B) a K.colors (K.directions dirs) ν)) l
        (𝓝 ((Δ : ℂ) * (Complex.I * nativePositionContactAmplitude
          (K.trim dirs (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP
          K.colors 1 plane (nativePositionKineticLabel true 1)))) := by
  classical
  obtain ⟨κ₁, hκ₁, hCut⟩ :=
    selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  obtain ⟨κ₂, hκ₂, hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j z z₀ hz hzLim κ hκ hCap r p U V cap hcap
    D c Δ R Side l T hT mass row K dirs plane hg hU hV hBounds hDiff
  let keep : Fin 0 → Σ k : Fin (r+1), Fin 0 := Fin.elim0
  have hPos (k : Fin (r+1)) : 0 < (p.1 k).1.val := (p.1 k).1.property.2
  have hd (k : Fin (r+1)) (a : Fin (p.1 k).1.val) : (dirs k a).length ≤ 2 := by
    exact selectedPlaneDirections_length_le_two _
  have hPlaneMass : (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂plane.variation) < ⊤ :=
    hPlane i g j z₀ hg hz.le κ hκ.le (hCap.trans (min_le_right _ _))
      K 0 dirs hd (fun k => ⟨.inl ⟨0, hPos k⟩⟩) keep (row V)
      (fun _ => 1) ((r+1 : ℂ)⁻¹) hV
  letI (k : Fin (r+1)) : IsFiniteMeasure (row V k).variation := ⟨by
    let : Nonempty (Slots (p.1 k).1.val 0) := ⟨.inl ⟨0, hPos k⟩⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)).trans_lt (hV k)⟩
  letI : IsFiniteMeasure plane.variation := ⟨by
    let : Nonempty (Slots K.degree 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)).trans_lt hPlaneMass⟩
  let torus (B : Side) :=
    letI := hT B
    finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D (z B.val) j B.val) (U B) p
  letI (B : Side) : IsFiniteMeasure (torus B).variation := by
    letI := hT B
    letI (k : Fin (r+1)) : IsFiniteMeasure (row (U B) k).variation := hU B k
    let G := selectedTorusGeometryAtRatio D (z B.val) j B.val
    let β (k : Fin (r+1)) := Prod.fst ∘ (p.1 k).2
    let χ (k : Fin K.pairs) := (β (K.pick (.inl k)).1 (K.pick (.inl k)).2).1
    let ψ (k : Fin K.pairs) := (β (K.pick (.inr (.inl k))).1 (K.pick (.inr (.inl k))).2).1
    change IsFiniteMeasure (K.coefficient G 0 dirs keep (row (U B)) (fun _ => 1) ((r+1 : ℂ)⁻¹)).variation
    rw [nativePositionSubsetCoefficient_eq_scaledHistorySum]
    exact nativeWindow_finsetSum_finiteVariation _ _ fun H => by
      letI := (auxiliaryPlacedHistory_integral_atRatio D B.val B.property (z B.val) j
        K.occurrences K.pick H 0 χ ψ dirs keep (.inl ⟨0,K.degree_pos⟩)
        (row (U B)) 1 (fun _ => 0) measurable_const 0 (fun _ => by simp)).1
      infer_instance
  have hAB : Tendsto (fun B => mass B (torus B - plane)) l (𝓝 0) :=
    hCut i j z z₀ hz hzLim κ hκ.le (hCap.trans (min_le_left _ _)) K
      0 dirs hd hPos keep ((r+1 : ℂ)⁻¹) (fun B => row (U B)) (row V) cap hcap hV hBounds hDiff
  simpa only [torus, Complex.ofReal_inv] using
    (K.trim dirs (nativePositionSourceDegree_le 0)).rawKinetic_tendsto_planeContact_of_weightedVariation
      D j κ hκ K.degree_pos K.degree_even K.colors torus plane hPlaneMass hAB

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

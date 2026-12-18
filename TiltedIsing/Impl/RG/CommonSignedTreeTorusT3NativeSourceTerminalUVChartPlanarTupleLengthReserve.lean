-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
import Mathlib.Tactic

/-! # Sum the extra planar length reserve over each allocated tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- At one original planar tuple, sum the length-weighted smooth rows
at all emitted degrees with the absorbed patch Gram price. -/
theorem physicalFieldBarePlanarSmoothChart_tupleLengthMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart S.family S.member O)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    {r n : ℕ} (e : Fin (n+1) → CoefficientRgEdge) (owner : Fin (n+1) → Fin (r+1))
    (p : VacuumPlanarTuple T e owner) {κ ρ s R δ σ τ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hR : 0 ≤ R) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s)
      (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ R) →
    let c := κ * Real.sqrt 2 + τ
    let t := 2 * R * ρ * Real.sqrt s
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    let selected x := (firstIntegrationSpatialWeight (c * Real.sqrt s) x : ℂ) * fast x
    let P := p.val.1
    let size P := ENNReal.ofReal (Real.exp (σ * P.edges.card))
    let reserve P := ENNReal.ofReal (Real.exp (c^2*s/(2*δ)) * Real.exp (δ * P.edges.card))
    let act P := (size P * reserve P) * ENNReal.ofReal (Real.exp (2 * (t * Real.exp 1) * P.edges.card)) *
      ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let H := {h : UVPlaneFastTupleHistory P // 2 ≤ h.degree}
    let src (i : Fin (n+1)) : Q[T] := torusFirstStepModeCoordinates (vacuumLiftedSourceEdge T e p.val.2 i).1
    let chart (h : H) := physicalFieldBarePlanarSmoothChart D β ξ K.weights G S O e owner p h.val
      (Nat.sub_add_cancel h.property) src κ ρ s hρ hs
    let mass (h : H) := ENNReal.ofReal (Real.exp (τ * Real.sqrt (s * h.val.length))) *
      ENNReal.ofReal (s^2 * ‖chart h‖)
    (∏ v, size (P v)) * ENNReal.ofReal (a^(n+1)) * (∑' h : H, mass h) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act (vacuumPlanarAbsorbedLine selected) P /
        ((r+1).factorial : ℝ≥0∞) / ((n+1).factorial : ℝ≥0∞) := by
  intro g hg c t fast selected P size reserve act H src chart mass
  let marks := vacuumLiftedSourceEdge T e p.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ K.weights (P v)
    (sourceAllocatedDirections owner marks v)
  let fac := ((r+1).factorial : ℝ≥0∞)⁻¹ * ((n+1).factorial : ℝ≥0∞)⁻¹
  let A := ENNReal.ofReal (∏ v, ‖amp v‖)
  let W₀ := ∏ v, reserve (P v)
  have ht : 0 ≤ t := by unfold t; positivity
  have hrow (h : H) : mass h ≤ (fac * A * W₀) * h.val.mass fast selected t := by
    have hm₀ := physicalFieldBarePlanarSmoothChart_lengthMass_le_of_receiving D β ξ K.weights G S O
      hO e owner p h.val (Nat.sub_add_cancel h.property) hκ hρ hs hR hτ hδ hg
    change mass h ≤ ((n+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞)⁻¹ * A *
      (W₀ * h.val.mass fast selected t) at hm₀
    exact hm₀.trans_eq (by unfold fac; ac_rfl)
  have hsum : (∑' h : H, mass h) ≤
      (fac * A * W₀) * ∑' h : UVPlaneFastTupleHistory P, h.mass fast selected t := by
    refine (ENNReal.tsum_le_tsum hrow).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _) bot_le
  have hAct := physicalFieldBarePlanar_absorbedAllocatedMass_le_of_patchGram Q S.family S.member O 0 K
    hK u W B hGram L M m a hm ha ha₁ hdet hlocal hmass e owner p ht selected (fun p => size p * reserve p)
  refine (mul_le_mul_of_nonneg_left hsum bot_le).trans ?_
  calc
    _ = ((∏ v, size (P v) * reserve (P v)) * ENNReal.ofReal (a^(n+1) * ∏ v, ‖amp v‖) *
        (∑' h : UVPlaneFastTupleHistory P, h.mass fast selected t)) * fac := by
      rw [Finset.prod_mul_distrib, ENNReal.ofReal_mul (pow_nonneg ha.le _)]
      unfold W₀ A
      ac_rfl
    _ ≤ firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act
        (vacuumPlanarAbsorbedLine selected) P * fac := by
      exact mul_le_mul_of_nonneg_right hAct bot_le
    _ = _ := by simp only [fac, div_eq_mul_inv, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

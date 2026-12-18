-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOrdinaryDegreeBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCompensatedEnvelope
public import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import Mathlib.Tactic

/-! # The outer degree payment at the scale of the selected chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

/-- Move the spatial and degree weights to scale one. The jet powers decrease
at the original scale, and the engineering normalization contributes `s⁻²`. -/
theorem vacuumPlanar_normAt_le_unitScale {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {κ ρ s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hρ : 0 ≤ ρ) :
    K.normAt κ ρ s ≤ ENNReal.ofReal ((s ^ 2)⁻¹) *
      K.normAt (κ * Real.sqrt s) (ρ * Real.sqrt s) 1 := by
  have hsector (n : ℕ) (a : Fin (n+1) → JetLeg) :
      K.sectorNorm κ s n a ≤ K.sectorNorm (κ * Real.sqrt s) 1 n a := by
    rw [K.sectorNorm_eq_at κ s n a 0, K.sectorNorm_eq_at (κ * Real.sqrt s) 1 n a 0]
    apply ENNReal.tsum_le_tsum
    intro z
    apply ENNReal.ofReal_le_ofReal
    have hw : jetPositionWeight κ s z.val = jetPositionWeight (κ * Real.sqrt s) 1 z.val := by
      simp only [jetPositionWeight, one_mul, Real.sqrt_mul hs.le, mul_assoc]
    rw [hw, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_nonneg _) (pow_le_one₀ hs.le hs₁)) (norm_nonneg _)
  have hweight (n : ℕ) :
      ρ ^ (n+2) * s ^ (((n+2 : ℕ) : ℝ)/2-2) =
        (s^2)⁻¹ * (ρ * Real.sqrt s) ^ (n+2) := by
    rw [Real.rpow_sub hs, Real.rpow_ofNat, mul_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast hs.le]
    rw [show ((n+2 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) * ((n+2 : ℕ) : ℝ) by ring]
    ring
  unfold JetKernel.normAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  simp only [Real.one_rpow, mul_one]
  have h := hweight n
  push_cast at h
  rw [h, ENNReal.ofReal_mul (by positivity), mul_assoc]
  unfold JetKernel.degreeNorm
  exact mul_le_mul_right (mul_le_mul_right
    (mul_le_mul_right (ENNReal.tsum_le_tsum (hsector (n+1))) _) _) _

/-- The fixed outer field weight suffices for a large dimensionless Gram
reserve at a small scale. Apply the original absolute output bound at
scale one and lower the actual scale by `vacuumPlanar_normAt_le_unitScale`. -/
theorem vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_scaledDegree
    [LinearOrder FieldOccurrence] {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {C : FirstStepFamilyConstants} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) (a c r : {u : ℝ // 0 < u}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (ε : ConditionalRGDegreeParameter) (s κ : {u : ℝ // 0 < u})
    (η ρ : ℝ) (hs : s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 ≤ ρ) (hρε : ρ * Real.sqrt s.val ≤ ε.val⁻¹)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y
          (fun _ => 1) c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ B) :
    ∃ hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y) a c ≠ ⊤,
      let W := vacuumPlanarOuterOrdinaryInteraction Q K L M sites y a c r p hp hE
      let cap := ENNReal.ofReal ((s.val ^ 2)⁻¹) *
        (ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4)) * B)
      W.toJetKernel.normAt κ.val ρ s.val ≤ cap ∧ W.toJetKernel.FiniteAt κ.val ρ s.val := by
  let κ' : {u : ℝ // 0 < u} := ⟨κ.val * Real.sqrt s.val, mul_pos κ.property
    (Real.sqrt_pos.mpr s.property)⟩
  obtain ⟨hE, hW, _⟩ := vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_anchored
    Q K L M sites y a c r p hp ε ⟨1, one_pos⟩ κ' η (ρ * Real.sqrt s.val)
    le_rfl hη (by simpa [κ', mul_assoc] using hmargin) hc (by positivity) hρε B hB hbound
  simp only [one_pow, inv_one, mul_one] at hW
  refine ⟨hE, ?_⟩
  let W := vacuumPlanarOuterOrdinaryInteraction Q K L M sites y a c r p hp hE
  have h := (vacuumPlanar_normAt_le_unitScale W.toJetKernel (κ := κ.val) s.property hs hρ).trans
    (mul_le_mul_right hW _)
  exact ⟨h, h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top))⟩

/-- Pay the chart's local compensation as a separate absolute cost, even
when it cancels an ordinary coefficient. -/
theorem vacuumPlanarCompensatedEnvelope_normAt_le_of_ordinaryBudget
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) (y : PhysicalChartParameter)
    {κ ρ s Y d : ℝ} (hs : 0 < s) (hy : ‖y‖ ≤ Y) (hU : U.normAt κ ρ s ≤ ENNReal.ofReal d)
    (hd : 0 ≤ d) :
    let J := JetKernel.localize p s (coefficientRgCompensatingJet y)
    (vacuumPlanarCompensatedEnvelope U J).normAt κ ρ s ≤
      ENNReal.ofReal (d + (6 * ρ^2 + ρ^4) * Y) := by
  intro J
  have hY : 0 ≤ Y := (norm_nonneg _).trans hy
  have hparts : ‖y.1‖ ≤ Y ∧ ‖y.2.1‖ ≤ Y ∧ ‖y.2.2‖ ≤ Y := by
    simpa only [Prod.norm_def, max_le_iff] using hy
  have hJ : J.normAt κ ρ s ≤ ENNReal.ofReal ((6 * ρ^2 + ρ^4) * Y) := by
    apply JetKernel.localize_normAt_le_of_coefficients_le _ κ ρ s hs _ Y hY
    · intro w
      fin_cases w <;> simpa [coefficientRgCompensatingJet] using hparts.1
    · intro w i
      fin_cases w <;> fin_cases i
      all_goals first
        | simpa [coefficientRgCompensatingJet] using hparts.2.1
        | simpa [coefficientRgCompensatingJet] using hparts.2.2
    · simpa [coefficientRgCompensatingJet] using hY
  rw [vacuumPlanarCompensatedEnvelope_normAt U J κ ρ s hs.le, ENNReal.ofReal_add hd (by positivity)]
  exact add_le_add hU hJ

end TiltedIsing.Impl.RG.Packet3


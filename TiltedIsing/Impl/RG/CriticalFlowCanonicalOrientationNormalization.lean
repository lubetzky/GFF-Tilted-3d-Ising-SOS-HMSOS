-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalOrientation
public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import Mathlib.Tactic

/-! # From native normalization to canonical orientation floors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Set Transfer

/-- A two-sided partition comparison gives an additive error for the finite
pressure in the liquid log gauge (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgFinitePressure_error_le_of_bulkNormalization
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (w : LiquidHoneycombWeights) {c C p : ℝ} {NP : ℕ} (hc : 0 < c) (hC : 0 < C)
    (hN : NP ≤ (T.scale : ℕ)) (hn : HmsosTunedBulkNormalizationAt hb hξ w NP c C p) :
    |hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ T hT)
        (coefficientRgLogLiquidCoordinates w) - (p - Real.log w.a)| ≤
      (|Real.log c| + |Real.log C|) / coefficientRgCanonicalVolume T := by
  let V := coefficientRgCanonicalVolume T
  let Z := coefficientRgCanonicalPartitionSum F hb hξ T hT w
  have hV : 0 < V := by
    dsimp only [V]
    rw [coefficientRgCanonicalVolume_eq_periodDet]
    exact_mod_cast rgPeriodBasisVolume_pos T.basis
  obtain ⟨hleft, hright⟩ := hn T hT hN
  change c * Real.exp (V * p) ≤ Z at hleft
  change Z ≤ C * Real.exp (V * p) at hright
  have hZ := (mul_pos hc (Real.exp_pos _)).trans_le hleft
  rw [← Real.exp_log hc, ← Real.exp_add, ← Real.exp_log hZ, Real.exp_le_exp] at hleft
  rw [← Real.exp_log hC, ← Real.exp_add, ← Real.exp_log hZ, Real.exp_le_exp] at hright
  rw [hmsosFiniteCanonicalPressure_eq_actual F hb hξ T hT w hne]
  have he : coefficientRgCanonicalLogPartitionAGauge F hb hξ T hT w / V -
      (p - Real.log w.a) = (Real.log Z - V * p) / V := by
    change (Real.log Z - V * Real.log w.a) / V - (p - Real.log w.a) = _
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hV]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
      by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩) hV.le

/-- The compact enlargement for the three orientation tests can be chosen
as a single compact liquid weight set before the normalization constants,
temperature, size and active parameter. This allows one zero-source pressure
provider on the enlarged set to supply the orientation floors needed for
the canonical limit (Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalOrientationLower_of_bulkNormalization
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKliq : K ⊆ freeSectorLogWeightLiquidDomain) :
    ∃ (W : CoefficientRgCompactLiquidWeightSet) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      (∀ w : LiquidHoneycombWeights, coefficientRgLogLiquidCoordinates w ∈ K → w ∈ W.weights) ∧
      ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
        {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (NP : ℕ)
        (c C : ℝ), 0 < c → 0 < C → ∀ p : W.weights → ℝ,
      (∀ w : W.weights, HmsosTunedBulkNormalizationAt hb hξ w.val NP c C (p w)) →
      (∀ w : W.weights, |(p w - Real.log w.val.a) -
        freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w.val)| ≤ ε) →
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori), NP ≤ (T.scale : ℕ) →
        (|Real.log c| + |Real.log C|) / ε ≤ coefficientRgCanonicalVolume T →
        ∀ (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (w : LiquidHoneycombWeights),
          coefficientRgLogLiquidCoordinates w ∈ K →
          ∀ i : Fin 3, δ ≤ coefficientRgCanonicalCylinderMass
            (coefficientRgCanonicalLaw F hb hξ T hT w hne) {blackVertex (0, 0)} (fun _ => i) := by
  obtain ⟨K', hK', hsub, hliq, e, δ, he, hδ, hfloor⟩ :=
    coefficientRgCanonicalOrientationLower_of_pressureApproximation K hK hKliq
  have hlog : freeSectorLogWeightLiquidDomain ⊆ coefficientRgLiquidLogDomain := by
    intro u hu
    change 0 < Real.exp u.1 ∧ 0 < Real.exp u.2 ∧
      (1 < Real.exp u.1 + Real.exp u.2 ∧
        Real.exp u.1 < 1 + Real.exp u.2 ∧ Real.exp u.2 < 1 + Real.exp u.1) at hu
    exact hu.2.2
  obtain ⟨W, hW⟩ := coefficientRgCompactLiquidWeightSet_of_logChart K' hK' (hliq.trans hlog)
  refine ⟨W, e/2, δ, half_pos he, hδ, fun w hw => (hW w).mpr (hsub hw), ?_⟩
  intro F β hb ξ hξ NP c C hc hC p hn hnear T hT hN hs hne w hw i
  apply hfloor hb hξ hT hne _ w hw i
  intro u hu
  obtain ⟨w', hw'⟩ := coefficientRg_exists_weights_of_mem_liquidLogDomain u (hlog (hliq hu))
  let q : W.weights := ⟨w', (hW w').mpr (hw' ▸ hu)⟩
  have hA := coefficientRgFinitePressure_error_le_of_bulkNormalization hb hξ hT hne w' hc hC hN (hn q)
  have hB := hnear q
  change |(p q - Real.log w'.a) -
    freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w')| ≤ e / 2 at hB
  rw [hw'] at hA hB
  have hV : 0 < coefficientRgCanonicalVolume T := by
    rw [coefficientRgCanonicalVolume_eq_periodDet]
    exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hsmall : (|Real.log c| + |Real.log C|) / coefficientRgCanonicalVolume T ≤ e / 2 :=
    (div_le_iff₀ hV).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ (half_pos he)).mp hs)
  calc
    |hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ T hT) u -
        freeSectorLogWeightPressure u| ≤
      |hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ T hT) u - (p q - Real.log w'.a)| +
        |(p q - Real.log w'.a) - freeSectorLogWeightPressure u| :=
      abs_sub_le _ _ _
    _ ≤ e / 2 + e / 2 := add_le_add (hA.trans hsmall) hB
    _ = e := add_halves e

end TiltedIsing.Impl.RG.Packet3

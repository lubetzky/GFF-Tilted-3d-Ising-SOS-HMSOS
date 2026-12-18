-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalOrientationNormalization
public import TiltedIsing.Impl.RG.CriticalFlowCofinalTori
import TiltedIsing.Impl.Transfer.WitnessLastModeFieldScale
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import Mathlib.Tactic

/-! # Canonical orientation floors along every cofinal sequence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Set Transfer

/-- The near-free normalization on the compact enlargement supplies a
common interior orientation floor on every large torus. In particular
the same floor works along any cofinal sequence used to construct the
stationary ergodic law (Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalCofinalOrientationLower_of_bulkNormalization
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKliq : K ⊆ freeSectorLogWeightLiquidDomain) :
    ∃ (W : CoefficientRgCompactLiquidWeightSet) (ε d : ℝ), 0 < ε ∧ 0 < d ∧
      (∀ w : LiquidHoneycombWeights, coefficientRgLogLiquidCoordinates w ∈ K → w ∈ W.weights) ∧
      ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
        {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (NP : ℕ)
        (c C : ℝ), 0 < c → 0 < C → ∀ p : W.weights → ℝ,
      (∀ w : W.weights, HmsosTunedBulkNormalizationAt hb hξ w.val NP c C (p w)) →
      (∀ w : W.weights, |(p w - Real.log w.val.a) -
        freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w.val)| ≤ ε) →
      ∃ N : ℕ, NP ≤ N ∧
        ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
        ∀ (w : LiquidHoneycombWeights), coefficientRgLogLiquidCoordinates w ∈ K →
        ∀ i : Fin 3, d ≤ coefficientRgCanonicalCylinderMass
          (coefficientRgCanonicalLaw F hb hξ T hT w (rgTorusPerfectEdgeMatching_nonempty T))
          {blackVertex (0, 0)} (fun _ => i) := by
  obtain ⟨W, ε, d, hε, hd, hw, hFloor⟩ :=
    coefficientRgCanonicalOrientationLower_of_bulkNormalization K hK hKliq
  refine ⟨W, ε, d, hε, hd, hw, ?_⟩
  intro F β hb ξ hξ NP c C hc hC p hn hnear
  let h := F.shapeConstant^2 / 2
  let A := (|Real.log c| + |Real.log C|) / ε
  have hh : 0 < h := by dsimp only [h]; positivity [F.shapeConstant_pos]
  obtain ⟨N, hN⟩ := exists_nat_ge (A * h)
  refine ⟨max NP N, le_max_left .., ?_⟩
  intro T hT ht w hmem i
  have hv : 0 < coefficientRgCanonicalVolume T := by
    rw [coefficientRgCanonicalVolume_eq_periodDet]
    exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hVol : (T.scale : ℝ)^2 / coefficientRgCanonicalVolume T ≤ h := by
    rw [coefficientRgCanonicalVolume_eq_periodDet]
    exact witnessLastMode_inverseVolume_le T F.shapeConstant (F.bounded_shape T hT)
  have hN' : (N : ℝ) ≤ (T.scale : ℝ) := by
    exact_mod_cast (le_max_right NP N).trans ht
  have ht₁ : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hAmount : A ≤ coefficientRgCanonicalVolume T := by
    apply le_of_mul_le_mul_right _ hh
    calc
      A * h ≤ (T.scale : ℝ) := hN.trans hN'
      _ ≤ (T.scale : ℝ)^2 := by
        rw [pow_two]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ (T.scale : ℝ) by positivity)
      _ ≤ coefficientRgCanonicalVolume T * h := by
        rw [mul_comm]
        exact (div_le_iff₀ hv).mp hVol
  exact hFloor hb hξ NP c C hc hC p hn hnear T hT ((le_max_left ..).trans ht)
    hAmount (rgTorusPerfectEdgeMatching_nonempty T) w hmem i

end TiltedIsing.Impl.RG.Packet3

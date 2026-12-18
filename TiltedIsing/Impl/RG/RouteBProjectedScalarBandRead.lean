-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedScalarUnsmearing
public import TiltedIsing.Impl.RG.RouteBProjectedBandProfileExistence
public import TiltedIsing.Impl.Height.HeightSpectralIdentity

/-! # Unsmearing a translation-invariant scalar on the source band -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height

private theorem routeBBandProfile_translate {r : ℝ} {A : Pt → ℂ}
    (hA : RouteBBandProfile r A) (t : Pt) :
    RouteBBandProfile r (fun z => A (z - t)) := by
  let E := Equiv.addRight t
  refine ⟨hA.1.comp_injective (Equiv.subRight t).injective, ?_⟩
  intro θ hθ
  let χ (x : Pt) := renormalizedLatticeCharacter θ (selectedPatchFourierCoord x)
  have hAdd (x y : Pt) : χ (x + y) = χ x * χ y := by
    simp only [χ, renormalizedLatticeCharacter]
    rw [← Complex.exp_add]
    congr 1
    simp only [selectedPatchFourierCoord, sourceMomentumDot, rgIntegerDisplacement,
      Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_add]
    push_cast
    ring
  change (∑' z, A (z - t) * χ z) = 0
  rw [← E.tsum_eq]
  simp only [E, Equiv.coe_addRight, add_sub_cancel_right, hAdd, ← mul_assoc, tsum_mul_right]
  exact mul_eq_zero_of_left (hA.2 θ hθ) _

/-- Cancellation for both independently band-limited anchors gives precisely
the signed Fourier sum of the pinned row, with the displacement convention
used by the height readout. -/
theorem packet8RouteB_pinnedScalar_hasSum_zero_of_bandSmear_nonzeroMean
    {r : ℝ} (hr : r ≤ Real.pi) (p : HeightTestPlane) (hp : ‖p‖ < r)
    (D : Pt → ℂ) (hD : Summable fun z => ‖D z‖)
    (hSmear : ∀ A B : Pt → ℂ, RouteBBandProfile r A → RouteBBandProfile r B →
      (∑' z, A z) ≠ 0 → (∑' z, B z) ≠ 0 →
      (∑' q : Pt × Pt, A q.1 * D (-q.2) * B (q.1 + q.2)) = 0) :
    HasSum (fun z => heightTestPhase p (-z) * D z) 0 := by
  let θ : ℝ × ℝ := (p 0, -p 1)
  have hθ : ‖θ‖ < r := by
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    refine ⟨lt_of_le_of_lt ?_ hp, lt_of_le_of_lt ?_ hp⟩
    all_goals
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le p _
  obtain ⟨A, hA, hNonzero⟩ := exists_routeBBandProfile_fourier_ne_zero hr
  let χ := heightTestPhase p
  have hPhase (u : Pt) : χ u = renormalizedLatticeCharacter θ (selectedPatchFourierCoord u) := by
    simp [χ, θ, heightTestPhase, heightTestAngle, renormalizedLatticeCharacter,
      selectedPatchFourierCoord, sourceMomentumDot, rgIntegerDisplacement]
  have hPhaseNeg (u : Pt) : χ (-u) = renormalizedLatticeCharacter (-θ) (selectedPatchFourierCoord u) := by
    simp [χ, θ, heightTestPhase, heightTestAngle, renormalizedLatticeCharacter,
      selectedPatchFourierCoord, sourceMomentumDot, rgIntegerDisplacement, mul_neg, neg_mul]
  have hPlus : (∑' u, A u * χ u) ≠ 0 := by simpa only [hPhase] using hNonzero θ hθ
  have hMinus : (∑' u, A u * χ (-u)) ≠ 0 := by
    simpa only [hPhaseNeg] using hNonzero (-θ) (by simpa only [norm_neg] using hθ)
  have hMean : (∑' z, A z) ≠ 0 := by
    have hR : 0 < r := (norm_nonneg θ).trans_lt hθ
    have hChar (z : Pt) : renormalizedLatticeCharacter 0 (selectedPatchFourierCoord z) = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    simpa only [hChar, mul_one] using hNonzero 0 (by simpa only [norm_zero] using hR)
  have hShiftMean (t : Pt) : (∑' z, A (z - t)) ≠ 0 := by
    change (∑' z, A ((Equiv.subRight t) z)) ≠ 0
    rwa [(Equiv.subRight t).tsum_eq A]
  have hZero (t : Pt) : (∑' q : Pt × Pt, A q.1 * D (-q.2) * A (q.1 + q.2 - t)) = 0 :=
    hSmear A _ hA (routeBBandProfile_translate hA t) hMean (hShiftMean t)
  have h := packet8RouteB_pinnedScalar_hasSum_zero_of_translatedSmear A A (fun v => D (-v)) χ
    hA.1 hA.1 (hD.comp_injective (Equiv.neg Pt).injective)
    (norm_heightTestPhase p) (heightTestPhase_add p) hPlus hMinus hZero
  apply (Equiv.neg Pt).hasSum_iff.mp
  change HasSum (fun z => heightTestPhase p (-(-z)) * D (-z)) 0
  simpa only [χ, neg_neg, mul_comm] using h

/-- In particular, cancellation for all band profiles supplies the signed
Fourier sum of the pinned row with the same displacement convention. -/
theorem packet8RouteB_pinnedScalar_hasSum_zero_of_bandSmear
    {r : ℝ} (hr : r ≤ Real.pi) (p : HeightTestPlane) (hp : ‖p‖ < r)
    (D : Pt → ℂ) (hD : Summable fun z => ‖D z‖)
    (hSmear : ∀ A B : Pt → ℂ, RouteBBandProfile r A → RouteBBandProfile r B →
      (∑' q : Pt × Pt, A q.1 * D (-q.2) * B (q.1 + q.2)) = 0) :
    HasSum (fun z => heightTestPhase p (-z) * D z) 0 :=
  packet8RouteB_pinnedScalar_hasSum_zero_of_bandSmear_nonzeroMean hr p hp D hD
    (fun A B hA hB _ _ => hSmear A B hA hB)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

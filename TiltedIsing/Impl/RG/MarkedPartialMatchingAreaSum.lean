-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialMatchingArea

/-! # Mass-to-area comparisons without a containing tiling

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The final support need only be a partial matching;
constituents and the small remainder require no common extension.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set
noncomputable section

/-- Constituent area is charged to tile mass in an arbitrary partial matching. -/
theorem partialMatching_family_areaSum {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (P : ι → Finset (PeriodicTile n Θ₁ Θ₂))
    (hU : PeriodicBlackAnchored U)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U))
    (a : ℝ) (ha : 0 ≤ a) (hs : (∑ j, ((P j).card : ℝ)) ≤ a * U.card) :
    (∑ j, flatTorusArea n Θ₁ Θ₂
      (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j)))) ≤
      ENNReal.ofReal (32 * a) * flatTorusArea n Θ₁ Θ₂
        (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ U)) := by
  have hcount : (∑ j, ((P j).card : ENNReal)) ≤ ENNReal.ofReal a * U.card := by
    have hc := ENNReal.ofReal_le_ofReal hs
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun j _ => Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul ha] using hc
  have hupper (j : ι) : flatTorusArea n Θ₁ Θ₂
      (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j))) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (P j).card) := by
    exact partialPattern_area_le (P j)
  have hlower := partialMatching_card_le_flatTorusArea n Θ₁ Θ₂ U hU hmatch
  have h32 : ENNReal.ofReal (32 : ℝ) * ENNReal.ofReal (1 / 16) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  calc
    _ ≤ ∑ j, ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (P j).card) :=
      Finset.sum_le_sum fun j _ => hupper j
    _ = ENNReal.ofReal (1 / Real.sqrt 3) * (2 * ∑ j, ((P j).card : ENNReal)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (ENNReal.ofReal a * U.card)) := by gcongr
    _ = ENNReal.ofReal (32 * a) *
        (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * U.card) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
      calc
        _ = ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal a * U.card * 2 := by ring
        _ = _ := by rw [← h32]; ring
    _ ≤ _ := mul_le_mul' le_rfl hlower

/-- A thin remainder has small relative area without any extension hypothesis. -/
theorem partialMatching_remainder_area (n Θ₁ Θ₂ : ℕ+)
    (W E : Finset (PeriodicTile n Θ₁ Θ₂))
    (hW : PeriodicBlackAnchored W)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ W))
    {δ : ℝ} (hδ : 0 ≤ δ) (hE : (E.card : ℝ) ≤ δ * W.card) :
    flatTorusArea n Θ₁ Θ₂ (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ E)) ≤
      ENNReal.ofReal (32 * δ) * flatTorusArea n Θ₁ Θ₂
        (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W)) := by
  have hcount : (E.card : ENNReal) ≤ ENNReal.ofReal δ * W.card := by
    simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hδ] using ENNReal.ofReal_le_ofReal hE
  have hupper := partialPattern_area_le E
  have hlower := partialMatching_card_le_flatTorusArea n Θ₁ Θ₂ W hW hmatch
  calc
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (ENNReal.ofReal δ * W.card)) :=
      hupper.trans (mul_le_mul' le_rfl (mul_le_mul' (le_refl (2 : ENNReal)) hcount))
    _ = ENNReal.ofReal (32 * δ) *
        (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * W.card) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
      have hh : ENNReal.ofReal (32 : ℝ) * ENNReal.ofReal (1 / 16) = 2 := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
        norm_num
      calc
        _ = (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal δ * W.card) * 2 := by ring
        _ = _ := by rw [← hh]; ring
    _ ≤ _ := mul_le_mul' le_rfl hlower

end
end TiltedIsing.Impl.RG


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorRootTuning
public import TiltedIsing.Impl.Lozenge.TorusParity

import TiltedIsing.Impl.Sector.FreeCentralSectorMatchingSigns
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity
import TiltedIsing.Impl.Transfer.FreeWeightsLiquid

/-! # Four parity terms for the free partition function -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
open scoped BigOperators Classical Matrix

noncomputable section

local instance freeSectorFourTermsMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The two binary twist indices encoded as unit circle values. -/
def freeSectorParityTwist (τ : TorusParityClass) : Circle × Circle :=
  (if τ.1 = 0 then 1 else -1, if τ.2 = 0 then 1 else -1)

private theorem parityTwist_inv (τ : TorusParityClass) :
    (freeSectorParityTwist τ)⁻¹ = freeSectorParityTwist τ := by
  rcases τ with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;>
    apply Prod.ext <;> apply Circle.coe_injective <;> norm_num [freeSectorParityTwist]

private theorem parityTwist_injective : Function.Injective freeSectorParityTwist := by
  rintro ⟨x, y⟩ ⟨u, v⟩ h
  have h₁ := congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h
  have h₂ := congrArg (fun z : Circle × Circle => (z.2 : ℂ)) h
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
    norm_num [freeSectorParityTwist] at *

private theorem negativeTwist_parity (T : RGTorusShape) :
    ∃ a : TorusParityClass, freeSectorParityTwist a = freeSectorNegativeTwist T := by
  let z : Circle × Circle := (-1, -1)
  have hz : z⁻¹ = z := parityTwist_inv (1, 1)
  have h : (freeSectorNegativeTwist T)⁻¹ = freeSectorNegativeTwist T := by
    change (freeSectorPeriodCharacter T z)⁻¹ = _
    rw [← freeSectorPeriodHom_apply, ← map_inv, hz, freeSectorPeriodHom_apply]
    rfl
  rcases freeSectorCircle_inv_eq_self_cases _ (congrArg Prod.fst h) with h₁ | h₁ <;>
    rcases freeSectorCircle_inv_eq_self_cases _ (congrArg Prod.snd h) with h₂ | h₂
  · exact ⟨(0, 0), Prod.ext h₁.symm h₂.symm⟩
  · exact ⟨(0, 1), Prod.ext h₁.symm h₂.symm⟩
  · exact ⟨(1, 0), Prod.ext h₁.symm h₂.symm⟩
  · exact ⟨(1, 1), Prod.ext h₁.symm h₂.symm⟩

private def windingParity (p : HexCoord) : TorusParityClass :=
  (torusIntegerParity p.1, torusIntegerParity p.2)

private theorem parityTwist_eval (τ : TorusParityClass) (p : HexCoord) :
    (freeSectorWindingCharacter (freeSectorParityTwist τ) p : ℂ) =
      (torusParityCharacter τ (windingParity p) : ℂ) := by
  rcases τ with ⟨x, y⟩
  rcases p with ⟨u, v⟩
  fin_cases x <;> fin_cases y <;>
    by_cases hu : Even u <;> by_cases hv : Even v <;>
    norm_num [freeSectorParityTwist, freeSectorWindingCharacter, windingParity,
      torusIntegerParity, torusParityCharacter, neg_one_zpow_eq_ite, hu, hv]

private def gridSign (a τ : TorusParityClass) : ℤ :=
  if τ = a then -1 else 1

private def expectedMatchingSign (a h : TorusParityClass) : ℤ :=
  if h = (0, 0) then 1 else -torusParityCharacter a h

private theorem expectedMatchingSign_unit (a h : TorusParityClass) :
    expectedMatchingSign a h = 1 ∨ expectedMatchingSign a h = -1 := by
  decide +revert

private theorem expectedMatchingSign_one_exception (a h : TorusParityClass) :
    ∃ u : TorusParityClass, ∀ τ : TorusParityClass,
      expectedMatchingSign a h * torusParityCharacter τ h * gridSign a τ =
        if τ = u then -1 else 1 := by
  decide +revert

private theorem sum_gridSign_mul_character (a h : TorusParityClass) :
    ∑ τ : TorusParityClass, gridSign a τ * torusParityCharacter τ h =
      2 * expectedMatchingSign a h := by
  decide +revert

private theorem sum_character_mul_character (h g : TorusParityClass) :
    ∑ τ : TorusParityClass, torusParityCharacter τ h * torusParityCharacter τ g =
      if h = g then 4 else 0 := by
  decide +revert

private def parityGridProduct (T : RGTorusShape) (w : Fin 3 → ℝ) (τ : TorusParityClass) : ℂ :=
  ∏ z ∈ freeSectorCharacterGrid T (freeSectorParityTwist τ),
    freeSectorWeightedGridSymbol (fun i => (w i : ℂ)) z

private def matchingSignReal {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) : ℝ :=
  (rgBerezinMatchingSign M).re

private theorem matchingSignReal_unit {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    matchingSignReal M = 1 ∨ matchingSignReal M = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (rgBerezinMatchingPermutation M)) with h | h
  · left; norm_num [matchingSignReal, rgBerezinMatchingSign, h]
  · right; norm_num [matchingSignReal, rgBerezinMatchingSign, h]

private theorem parityGridProduct_re_eq_sum (T : RGTorusShape) (w : Fin 3 → ℝ)
    (h0 : w 0 = 1) (τ : TorusParityClass) :
    (parityGridProduct T w τ).re =
      ∑ M : RGTorusPerfectEdgeMatching T,
        (torusParityCharacter τ (windingParity (freeSectorMatchingWinding M)) : ℝ) *
          (matchingSignReal M * ∏ e ∈ M.1, w e.2.rev) := by
  unfold parityGridProduct
  rw [freeSectorGridProduct_eq_signedMatchingSum _ _ (by exact_mod_cast h0), Complex.re_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [parityTwist_eval, ← Complex.ofReal_prod]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, mul_zero, sub_zero, matchingSignReal]
  ring

private theorem parityGridProduct_re_eq_sign (T : RGTorusShape) (w : Fin 3 → ℝ)
    (hb : 0 < w 1) (hc : 0 < w 2) (ha_lt : 1 < w 1 + w 2)
    (hb_lt : w 1 < 1 + w 2) (hc_lt : w 2 < 1 + w 1)
    (a : TorusParityClass) (ha : freeSectorParityTwist a = freeSectorNegativeTwist T)
    (τ : TorusParityClass) :
    (parityGridProduct T w τ).re = (gridSign a τ : ℝ) * ‖parityGridProduct T w τ‖ := by
  have hz := freeSectorParityGridProduct_eq_sign_mul_norm T _ (parityTwist_inv τ)
    hb hc ha_lt hb_lt hc_lt
  dsimp only at hz
  have heq : (freeSectorParityTwist τ = freeSectorNegativeTwist T) ↔ τ = a := by
    rw [← ha, parityTwist_injective.eq_iff]
  have hf : (freeSectorWeightedGridSymbol ![1, (w 1 : ℂ), (w 2 : ℂ)]) =
      (freeSectorWeightedGridSymbol fun i => (w i : ℂ)) := by
    funext z
    rfl
  rw [hf] at hz
  change parityGridProduct T w τ =
    (if freeSectorParityTwist τ = freeSectorNegativeTwist T then -1 else 1) *
        (‖parityGridProduct T w τ‖ : ℂ) at hz
  by_cases he : τ = a
  · rw [ite_eq_left (heq.mpr he), neg_one_mul] at hz
    simpa only [gridSign, ite_eq_left he, Int.cast_neg, Int.cast_one, neg_one_mul,
      Complex.neg_re, Complex.ofReal_re] using congrArg Complex.re hz
  · rw [ite_eq_right (fun h => he (heq.mp h)), one_mul] at hz
    simpa only [gridSign, ite_eq_right he, Int.cast_one, one_mul, Complex.ofReal_re] using
      congrArg Complex.re hz

/-- The normalized sine weights satisfy the strict liquid triangle inequalities. -/
theorem freeSectorWeights_triangle (ρ : OpenDensitySimplex) :
    1 < freeWeights ρ 1 + freeWeights ρ 2 ∧
    freeWeights ρ 1 < 1 + freeWeights ρ 2 ∧
    freeWeights ρ 2 < 1 + freeWeights ρ 1 := by
  let d := Transfer.densitySineWeight ρ 0
  have hd : 0 < d := Transfer.densitySineWeight_pos ρ 0
  have h := Transfer.densitySineWeight_triangle ρ
  change 1 < Transfer.densitySineWeight ρ 1 / d + Transfer.densitySineWeight ρ 2 / d ∧
    Transfer.densitySineWeight ρ 1 / d < 1 + Transfer.densitySineWeight ρ 2 / d ∧
    Transfer.densitySineWeight ρ 2 / d < 1 + Transfer.densitySineWeight ρ 1 / d
  rw [← add_div, lt_div_iff₀ hd, one_mul]
  refine ⟨h.1, ?_, ?_⟩
  · rw [one_add_div hd.ne', div_lt_div_iff_of_pos_right hd]
    exact h.2.1
  · rw [one_add_div hd.ne', div_lt_div_iff_of_pos_right hd]
    exact h.2.2

private theorem parityGridProduct_character_sum (T : RGTorusShape) (w : Fin 3 → ℝ)
    (h0 : w 0 = 1) (h : TorusParityClass) :
    (∑ τ : TorusParityClass, (torusParityCharacter τ h : ℝ) * (parityGridProduct T w τ).re) =
      4 * ∑ N ∈ Finset.univ.filter (fun N : RGTorusPerfectEdgeMatching T =>
        windingParity (freeSectorMatchingWinding N) = h),
        matchingSignReal N * ∏ e ∈ N.1, w e.2.rev := by
  simp_rw [parityGridProduct_re_eq_sum T w h0, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun N _ => ?_
  let g := windingParity (freeSectorMatchingWinding N)
  have hchar : (∑ τ : TorusParityClass, (torusParityCharacter τ h : ℝ) *
      (torusParityCharacter τ g : ℝ)) = if g = h then 4 else 0 := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (sum_character_mul_character h g)
    push_cast at hh
    simpa only [eq_comm] using hh
  change (∑ τ : TorusParityClass, (torusParityCharacter τ h : ℝ) *
      (torusParityCharacter τ g : ℝ)) * matchingSignReal N * (∏ e ∈ N.1, w e.2.rev) = _
  rw [hchar]
  split_ifs <;> simp [mul_assoc]

private theorem matchingSignReal_eq_expected
    (T : RGTorusShape)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (hcal : ∀ θ : Circle × Circle, θ⁻¹ = θ →
      ∃ ρ : OpenDensitySimplex, ∀ ξ : Circle × Circle,
        (∏ z ∈ freeSectorCharacterGrid T ξ, freeSectorGridSymbol ρ z) = 0 ↔ ξ = θ)
    (a : TorusParityClass) (ha : freeSectorParityTwist a = freeSectorNegativeTwist T)
    (M : RGTorusPerfectEdgeMatching T) :
    matchingSignReal M =
      (expectedMatchingSign a (windingParity (freeSectorMatchingWinding M)) : ℝ) := by
  let h := windingParity (freeSectorMatchingWinding M)
  let s : ℝ := expectedMatchingSign a h
  obtain ⟨u, hu⟩ := expectedMatchingSign_one_exception a h
  obtain ⟨ρ, hρ⟩ := hcal (freeSectorParityTwist u) (parityTwist_inv u)
  let w := freeWeights ρ
  let P := parityGridProduct T w
  have hroot (τ : TorusParityClass) : P τ = 0 ↔ τ = u := by
    change (∏ z ∈ freeSectorCharacterGrid T (freeSectorParityTwist τ), freeSectorGridSymbol ρ z) =
      0 ↔ τ = u
    rw [hρ, parityTwist_injective.eq_iff]
  obtain ⟨ha', hb', hc'⟩ := freeSectorWeights_triangle ρ
  have hP := parityGridProduct_re_eq_sign T w (Transfer.freeWeights_positive ρ 1)
    (Transfer.freeWeights_positive ρ 2) ha' hb' hc' a ha
  have hterm (τ : TorusParityClass) :
      s * (torusParityCharacter τ h : ℝ) * (P τ).re = ‖P τ‖ := by
    have he : s * (torusParityCharacter τ h : ℝ) * (gridSign a τ : ℝ) =
        if τ = u then -1 else 1 := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) (hu τ)
      push_cast at hh
      exact hh
    change s * (torusParityCharacter τ h : ℝ) * (parityGridProduct T w τ).re =
      ‖parityGridProduct T w τ‖
    rw [hP τ, ← mul_assoc, he]
    by_cases hτ : τ = u
    · have hz : parityGridProduct T w τ = 0 := (hroot τ).mpr hτ
      rw [hz, norm_zero, mul_zero]
    · simp [hτ]
  have hsum : 0 < ∑ τ : TorusParityClass, s * (torusParityCharacter τ h : ℝ) * (P τ).re := by
    simp_rw [hterm]
    obtain ⟨v, hv⟩ := exists_ne u
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨v, Finset.mem_univ _, norm_pos_iff.mpr (fun hz => hv ((hroot v).mp hz))⟩
  simp_rw [mul_assoc s, ← Finset.mul_sum] at hsum
  rw [parityGridProduct_character_sum T w rfl h] at hsum
  let A : Finset (RGTorusPerfectEdgeMatching T) :=
    Finset.univ.filter fun N => windingParity (freeSectorMatchingWinding N) = h
  have hsigned : (∑ N ∈ A, matchingSignReal N * ∏ e ∈ N.1, w e.2.rev) =
      matchingSignReal M * ∑ N ∈ A, ∏ e ∈ N.1, w e.2.rev := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun N hN => ?_
    have he := (Finset.mem_filter.mp hN).2
    have hp₁ := (torusIntegerParity_eq_iff _ _).mp (congrArg Prod.fst he)
    have hp₂ := (torusIntegerParity_eq_iff _ _).mp (congrArg Prod.snd he)
    have hsign := freeSectorMatchingSign_eq_of_evenWinding hi N M hp₁ hp₂
    exact congrArg (fun z : ℂ => z.re * ∏ e ∈ N.1, w e.2.rev) hsign
  change 0 < s * (4 * ∑ N ∈ A, matchingSignReal N * ∏ e ∈ N.1, w e.2.rev) at hsum
  rw [hsigned] at hsum
  have hnonneg : 0 ≤ ∑ N ∈ A, ∏ e ∈ N.1, w e.2.rev :=
    Finset.sum_nonneg fun N _ => (freeSectorMatchingWeight_pos ρ N).le
  have hs : s = 1 ∨ s = -1 := by
    rcases expectedMatchingSign_unit a h with hs | hs
    · left; simp [s, hs]
    · right; simp [s, hs]
  change matchingSignReal M = s
  rcases hs with hs | hs <;> rcases matchingSignReal_unit M with hM | hM <;>
    first | exact hM.trans hs.symm | rw [hs, hM] at hsum; linarith

/-- Statement — exact four-term assembly in the proof of Lemma 5.41 [`lem:free-central-sector`].
After the scale threshold for each shape bound, the assembly applies
to every (a=1) real liquid weight triple. The positive matching
partition is half the sum of the four determinant norms, with zero
terms allowed. The sign is constant on each winding parity by the
lifted matching-cycle argument. Isolating one zero twist at a time
then determines the sign of each occupied parity class. -/
theorem freeSectorPartition_eq_half_sum_gridNorm (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ w : Fin 3 → ℝ, w 0 = 1 → 0 < w 1 → 0 < w 2 →
        1 < w 1 + w 2 → w 1 < 1 + w 2 → w 2 < 1 + w 1 →
          (∑ M : RGTorusPerfectEdgeMatching T, ∏ e ∈ M.1, w e.2.rev) =
            (∑ τ : TorusParityClass, ‖∏ z ∈ freeSectorCharacterGrid T (freeSectorParityTwist τ),
              freeSectorWeightedGridSymbol (fun i => (w i : ℂ)) z‖) / 2 := by
  obtain ⟨N₁, hinj⟩ := freeSectorQuotientNeighbor_injective_of_shape H
  obtain ⟨N₂, hcal⟩ := freeSector_exists_density_with_unique_singular_twist H
  refine ⟨max N₁ N₂, ?_⟩
  intro T hN hT w h0 hb hc ha' hb' hc'
  obtain ⟨a, ha⟩ := negativeTwist_parity T
  have hsign := matchingSignReal_eq_expected T
    (hinj T ((le_max_left _ _).trans hN) hT) (hcal T ((le_max_right _ _).trans hN) hT) a ha
  have hre := parityGridProduct_re_eq_sign T w hb hc ha' hb' hc' a ha
  change _ = (∑ τ : TorusParityClass, ‖parityGridProduct T w τ‖) / 2
  have hsum :
      ∑ τ : TorusParityClass, ‖parityGridProduct T w τ‖ =
        2 * ∑ M : RGTorusPerfectEdgeMatching T, ∏ e ∈ M.1, w e.2.rev := by
    calc
      _ = ∑ τ : TorusParityClass, (gridSign a τ : ℝ) * (parityGridProduct T w τ).re := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hre τ]
        by_cases hτ : τ = a <;> norm_num [gridSign, hτ]
      _ = _ := by
        simp_rw [parityGridProduct_re_eq_sum T w h0, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
        refine Finset.sum_congr rfl fun M _ => ?_
        let h := windingParity (freeSectorMatchingWinding M)
        let s : ℝ := expectedMatchingSign a h
        have hchar : (∑ τ : TorusParityClass, (gridSign a τ : ℝ) *
            (torusParityCharacter τ h : ℝ)) = 2 * s := by
          have hh := congrArg (fun z : ℤ => (z : ℝ)) (sum_gridSign_mul_character a h)
          push_cast at hh
          exact hh
        change (∑ τ : TorusParityClass, (gridSign a τ : ℝ) *
            (torusParityCharacter τ h : ℝ)) * matchingSignReal M * (∏ e ∈ M.1, w e.2.rev) = _
        rw [hchar, hsign M]
        change (2 * s) * s * (∏ e ∈ M.1, w e.2.rev) = _
        have hs : s = 1 ∨ s = -1 := by
          rcases expectedMatchingSign_unit a h with hs | hs
          · left; simp [s, hs]
          · right; simp [s, hs]
        rcases hs with hs | hs <;> rw [hs] <;> ring
  rw [hsum]
  ring

end

end TiltedIsing.Impl.RG

end

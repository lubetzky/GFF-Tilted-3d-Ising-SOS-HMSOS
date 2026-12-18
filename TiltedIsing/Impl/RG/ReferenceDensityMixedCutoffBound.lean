-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityMixedBubble
import Mathlib.Tactic

/-!
# Uniform mixed lower-cutoff bubble bound

This module carries out the three-case shell-pair sum: separated shells
localize to the external-momentum transition window, adjacent shells split into a finite transition
window and a high-scale finite-difference tail, and the remaining low shells vanish by support
separation.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

private theorem referenceDensityIntIcc_card_le (a b : ℤ) (hab : a ≤ b) (n : ℕ)
    (hwidth : b + 1 - a ≤ (n : ℤ)) : (Finset.Icc a b).card ≤ n := by
  have hcard : ((Finset.Icc a b).card : ℤ) = b + 1 - a :=
    Int.card_Icc_of_le (a := a) b (by omega)
  omega

private theorem referenceDensityRealSum_le_card_mul {α : Type*} (S : Finset α)
    (f : α → ℝ) (B : ℝ) (hf : ∀ x ∈ S, f x ≤ B) :
    (∑ x ∈ S, f x) ≤ (S.card : ℝ) * B := by
  exact calc
    (∑ x ∈ S, f x) ≤ ∑ x ∈ S, B := by
      apply Finset.sum_le_sum
      intro x hx
      exact hf x hx
    _ = (S.card : ℝ) * B := by simp

private theorem referenceDensityDyadicInverse_sum_subset_le (S : Finset ℤ) (a b : ℤ)
    (hS : S ⊆ Finset.Icc a b) (hab : a ≤ b) :
    (∑ j ∈ S, (2 : ℝ) ^ (-j)) ≤ 2 * (2 : ℝ) ^ (-a) := by
  calc
    (∑ j ∈ S, (2 : ℝ) ^ (-j)) ≤
        ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hS
          intro j hj hnot
          exact zpow_nonneg (by norm_num) _
    _ ≤ 2 * (2 : ℝ) ^ (-a) := referenceDensityDyadicInverse_sum_Icc_le a b hab

private theorem referenceDensityShellPairScales_near (h h' : ℤ)
    (hnear : h - 2 ≤ h' ∧ h' ≤ h + 2) :
    h' ∈ Finset.Icc (h - 2) (h + 2) := Finset.mem_Icc.mpr hnear

private theorem referenceDensityIcc_near_card (h : ℤ) :
    (Finset.Icc (h - 2) (h + 2)).card ≤ 5 := by
  apply referenceDensityIntIcc_card_le
  · omega
  · omega

private theorem referenceDensityIcc_transition_card (t : ℤ) :
    (Finset.Icc (t - 1) (t + 2)).card ≤ 4 := by
  apply referenceDensityIntIcc_card_le
  · omega
  · omega

private theorem referenceDensityIcc_middle_card (t : ℤ) :
    (Finset.Icc (t - 3) (t + 4)).card ≤ 8 := by
  apply referenceDensityIntIcc_card_le
  · omega
  · omega

private abbrev referenceDensityNearPredicate (h h' : ℤ) : Prop :=
  h - 2 ≤ h' ∧ h' ≤ h + 2

private abbrev referenceDensityLowerSeparatedPredicate (h h' : ℤ) : Prop :=
  h' + 3 ≤ h

private abbrev referenceDensityUpperSeparatedPredicate (h h' : ℤ) : Prop :=
  h + 3 ≤ h'

private theorem referenceDensityPairSum_decomposition (S T : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    (∑ h ∈ S, ∑ h' ∈ T, f h h') =
      (∑ h ∈ S, ∑ h' ∈ T,
        if referenceDensityNearPredicate h h' then f h h' else 0) +
      (∑ h ∈ S, ∑ h' ∈ T,
        if referenceDensityLowerSeparatedPredicate h h' then f h h' else 0) +
      (∑ h ∈ S, ∑ h' ∈ T,
        if referenceDensityUpperSeparatedPredicate h h' then f h h' else 0) := by
  classical
  have hclass (h h' : ℤ) : f h h' =
      (if referenceDensityNearPredicate h h' then f h h' else 0) +
      (if referenceDensityLowerSeparatedPredicate h h' then f h h' else 0) +
      (if referenceDensityUpperSeparatedPredicate h h' then f h h' else 0) := by
    by_cases hn : referenceDensityNearPredicate h h'
    · have hl : ¬ referenceDensityLowerSeparatedPredicate h h' := by
        dsimp [referenceDensityNearPredicate, referenceDensityLowerSeparatedPredicate] at *
        omega
      have hu : ¬ referenceDensityUpperSeparatedPredicate h h' := by
        dsimp [referenceDensityNearPredicate, referenceDensityUpperSeparatedPredicate] at *
        omega
      simp [hn, hl, hu] <;> ring
    · by_cases hl : referenceDensityLowerSeparatedPredicate h h'
      · have hu : ¬ referenceDensityUpperSeparatedPredicate h h' := by
          dsimp [referenceDensityLowerSeparatedPredicate, referenceDensityUpperSeparatedPredicate] at *
          omega
        simp [hn, hl, hu] <;> ring
      · have hu : referenceDensityUpperSeparatedPredicate h h' := by
          dsimp [referenceDensityNearPredicate, referenceDensityLowerSeparatedPredicate,
            referenceDensityUpperSeparatedPredicate] at *
          omega
        simp [hn, hl, hu] <;> ring
  have hrow (h : ℤ) :
      (∑ h' ∈ T, f h h') =
        (∑ h' ∈ T, if referenceDensityNearPredicate h h' then f h h' else 0) +
        (∑ h' ∈ T, if referenceDensityLowerSeparatedPredicate h h' then f h h' else 0) +
        (∑ h' ∈ T, if referenceDensityUpperSeparatedPredicate h h' then f h h' else 0) := by
    calc
      (∑ h' ∈ T, f h h') =
          ∑ h' ∈ T,
            ((if referenceDensityNearPredicate h h' then f h h' else 0) +
              (if referenceDensityLowerSeparatedPredicate h h' then f h h' else 0) +
              (if referenceDensityUpperSeparatedPredicate h h' then f h h' else 0)) := by
        apply Finset.sum_congr rfl
        intro h' hh'
        exact hclass h h'
      _ = _ := by simp only [Finset.sum_add_distrib]
  calc
    (∑ h ∈ S, ∑ h' ∈ T, f h h') =
        ∑ h ∈ S,
          ((∑ h' ∈ T, if referenceDensityNearPredicate h h' then f h h' else 0) +
            (∑ h' ∈ T, if referenceDensityLowerSeparatedPredicate h h' then f h h' else 0) +
            (∑ h' ∈ T, if referenceDensityUpperSeparatedPredicate h h' then f h h' else 0)) := by
      apply Finset.sum_congr rfl
      intro h hh
      exact hrow h
    _ = _ := by simp only [Finset.sum_add_distrib]

/-- The mixed lower-cutoff bubble is uniformly bounded by the three-case shell argument of the source. The shell gap threshold is three: the source support separation does not
make separated pairs vanish at arbitrary external momentum; it localizes their larger scale to a
fixed transition window. -/
theorem referenceDensityMixedCutoffBubble_uniformBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (N : ℕ) (M M' : ℤ)
      (hMlo : referenceDensityTorusIRScaleIndex L - 1 ≤ M)
      (hMhi : M ≤ (N : ℤ))
      (hM'lo : referenceDensityTorusIRScaleIndex L - 1 ≤ M')
      (hM'hi : M' ≤ (N : ℤ)) (chirality : Bool) (p : ℤ × ℤ),
      p ≠ (0, 0) →
      ‖referenceDensityMixedCutoffBubble L (by linarith [hL]) N M M' chirality p‖ ≤ C := by
  classical
  obtain ⟨C₁, hC₁, hper⟩ := referenceDensityPerShellBubbleBound
  obtain ⟨C₂, hC₂, hhigh⟩ := referenceDensityFiniteShellPairBubble_norm_le_highScale_decay
  exact ⟨2 * C₁ + 40 * C₁ + 5 * C₂, ⟨by positivity,
    fun L hL N M M' hMlo hMhi hM'lo hM'hi chirality p hpne => by
      let hLpos : 0 < L := by linarith
      let t : ℤ := referenceDensityBubbleTransitionScale L p
      let q : ℝ := momentumNorm (referenceDensityPeriodicMomentum L p)
      let S : Finset ℤ := Finset.Icc (M + 1) (N : ℤ)
      let T : Finset ℤ := Finset.Icc (M' + 1) (N : ℤ)
      let pairNorm : ℤ → ℤ → ℝ := fun h h' =>
        ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖
      have hqpos : 0 < q := by
        have hmin := referenceDensityPeriodicMomentum_norm_ge_inv L hLpos hpne
        dsimp [q]
        have hmin' : 1 / L ≤ momentumNorm (referenceDensityPeriodicMomentum L p) := by
          simpa only [one_div] using hmin
        exact lt_of_lt_of_le (one_div_pos.mpr hLpos) hmin'
      have htbracket : (2 : ℝ) ^ t ≤ q ∧ q < (2 : ℝ) ^ (t + 1) := by
        simpa [t, q] using referenceDensityBubbleTransitionScale_brackets L p hqpos
      have hperPair (h h' : ℤ) (hh : h ∈ S) (hh' : h' ∈ T) :
          pairNorm h h' ≤ C₁ * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
        change h ∈ Finset.Icc (M + 1) (N : ℤ) at hh
        change h' ∈ Finset.Icc (M' + 1) (N : ℤ) at hh'
        have hhi : h ≤ (N : ℤ) := (Finset.mem_Icc.mp hh).2
        have hhi' : h' ≤ (N : ℤ) := (Finset.mem_Icc.mp hh').2
        dsimp [pairNorm, hLpos]
        exact hper L hL N h h' hhi hhi' chirality p
      have hweight_le_one (h h' : ℤ) :
          (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) ≤ 1 := by
        have hnat : 0 ≤ (Int.natAbs (h - h') : ℤ) := Int.natCast_nonneg _
        have hexp : -(Int.natAbs (h - h') : ℤ) ≤ 0 := by omega
        calc
          (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
          _ = 1 := by norm_num
      have hpair_le_C (h h' : ℤ) (hh : h ∈ S) (hh' : h' ∈ T) :
          pairNorm h h' ≤ C₁ := by
        calc
          pairNorm h h' ≤ C₁ * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) :=
            hperPair h h' hh hh'
          _ ≤ C₁ := by nlinarith [hC₁.le, hweight_le_one h h']
      have hnearnumber (h : ℤ) :
          (T.filter (fun h' => referenceDensityNearPredicate h h')).card ≤ 5 := by
        calc
          _ ≤ (Finset.Icc (h - 2) (h + 2)).card := Finset.card_le_card (by
            intro h' hh'
            exact referenceDensityShellPairScales_near h h' (Finset.mem_filter.mp hh').2)
          _ ≤ 5 := referenceDensityIcc_near_card h
      have hwindowNumber :
          (S.filter (fun h => h ∈ Finset.Icc (t - 1) (t + 2))).card ≤ 4 := by
        calc
          _ ≤ (Finset.Icc (t - 1) (t + 2)).card := Finset.card_le_card (by
            intro h hh
            exact (Finset.mem_filter.mp hh).2)
          _ ≤ 4 := referenceDensityIcc_transition_card t
      have hmiddleNumber :
          (S.filter (fun h => h ∈ Finset.Icc (t - 3) (t + 4))).card ≤ 8 := by
        calc
          _ ≤ (Finset.Icc (t - 3) (t + 4)).card := Finset.card_le_card (by
            intro h hh
            exact (Finset.mem_filter.mp hh).2)
          _ ≤ 8 := referenceDensityIcc_middle_card t
      have htopInverse :
          (∑ h ∈ S.filter (fun h => t + 5 ≤ h), (2 : ℝ) ^ (-h)) ≤
            2 * (2 : ℝ) ^ (-(t + 5)) := by
        by_cases htn : t + 5 ≤ (N : ℤ)
        · apply referenceDensityDyadicInverse_sum_subset_le
          · intro h hh
            rcases Finset.mem_filter.mp hh with ⟨hS, htop⟩
            have hmem : h ∈ Finset.Icc (M + 1) (N : ℤ) := by
              change h ∈ Finset.Icc (M + 1) (N : ℤ)
              exact hS
            exact Finset.mem_Icc.mpr ⟨htop, (Finset.mem_Icc.mp hmem).2⟩
          · exact htn
        · have hempty : S.filter (fun h => t + 5 ≤ h) = ∅ := by
            ext h
            constructor
            · intro hh
              rcases Finset.mem_filter.mp hh with ⟨hS, htop⟩
              have hmem : h ∈ Finset.Icc (M + 1) (N : ℤ) := by
                change h ∈ Finset.Icc (M + 1) (N : ℤ)
                exact hS
              have hupper := (Finset.mem_Icc.mp hmem).2
              omega
            · intro hh
              simp at hh
          rw [hempty]
          positivity
      have hnearPart :
          (∑ h ∈ S, ∑ h' ∈ T,
            if referenceDensityNearPredicate h h' then pairNorm h h' else 0) ≤
            40 * C₁ + 5 * C₂ := by
        calc
          (∑ h ∈ S, ∑ h' ∈ T,
            if referenceDensityNearPredicate h h' then pairNorm h h' else 0) ≤
              (∑ h ∈ S,
              ((if h ∈ Finset.Icc (t - 3) (t + 4) then 5 * C₁ else 0) +
              (if t + 5 ≤ h then 5 * C₂ * q * (2 : ℝ) ^ (-h) else 0))) := by
                apply Finset.sum_le_sum
                intro h hh
                change (∑ h' ∈ T,
                  if referenceDensityNearPredicate h h' then pairNorm h h' else 0) ≤ _
                rw [← Finset.sum_filter]
                by_cases hlow : h ≤ t - 4
                · have hzero (h' : ℤ) (hh' : h' ∈ T.filter
                      (fun h' => referenceDensityNearPredicate h h')) : pairNorm h h' = 0 := by
                    have hhnear := (Finset.mem_filter.mp hh').2
                    have hhsmall : h' ≤ t - 2 := by
                      rcases hhnear with ⟨_, hhi⟩
                      omega
                    have hsmall : h ≤ t - 2 := by omega
                    simpa [pairNorm, hLpos] using congrArg (fun z : ℂ => ‖z‖)
                      (referenceDensityFiniteShellPairBubble_zero_belowTransition
                        L hLpos N h h' chirality p hqpos hsmall hhsmall)
                  have hnotmid : h ∉ Finset.Icc (t - 3) (t + 4) := by
                    simp only [Finset.mem_Icc, not_and, not_le]
                    omega
                  have hnotTop : ¬ t + 5 ≤ h := by omega
                  have hsumzero :
                      (∑ h' ∈ T.filter
                        (fun h' => referenceDensityNearPredicate h h'), pairNorm h h') = 0 := by
                    apply Finset.sum_eq_zero
                    intro h' hh'
                    exact hzero h' hh'
                  simp [hsumzero, hnotTop]
                  split_ifs <;> positivity
                · by_cases htop : t + 5 ≤ h
                  · have hinner :
                        (∑ h' ∈ T.filter (fun h' => referenceDensityNearPredicate h h'),
                          pairNorm h h') ≤ 5 * C₂ * q * (2 : ℝ) ^ (-h) := by
                      have hqsmall : q ≤ (2 : ℝ) ^ (h - 4) := by
                        have hexp : t + 1 ≤ h - 4 := by omega
                        have hpow : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ (h - 4) :=
                          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
                        exact le_trans htbracket.2.le hpow
                      have hbase := referenceDensityRealSum_le_card_mul
                        (T.filter (fun h' => referenceDensityNearPredicate h h'))
                        (pairNorm h) (C₂ * q * (2 : ℝ) ^ (-h)) (by
                          intro h' hh'
                          have hnear := (Finset.mem_filter.mp hh').2
                          have hbound := hhigh L hL hLpos N h h' chirality p
                            hnear.1 hnear.2 hpne hqsmall
                          simpa [pairNorm, hLpos] using hbound)
                      have hcard :
                          ((T.filter (fun h' => referenceDensityNearPredicate h h')).card : ℝ) ≤ 5 := by
                        exact_mod_cast hnearnumber h
                      have hnonneg : 0 ≤ C₂ * q * (2 : ℝ) ^ (-h) := by positivity
                      calc
                        _ ≤ _ := hbase
                        _ ≤ 5 * C₂ * q * (2 : ℝ) ^ (-h) := by
                          nlinarith [hcard, hnonneg]
                    have hnotmid : h ∉ Finset.Icc (t - 3) (t + 4) := by
                      simp only [Finset.mem_Icc, not_and, not_le]
                      omega
                    simpa [htop, hnotmid] using hinner
                  · have hmidlo : t - 3 ≤ h := by omega
                    have hmidhi : h ≤ t + 4 := by omega
                    have hinner :
                        (∑ h' ∈ T.filter (fun h' => referenceDensityNearPredicate h h'),
                          pairNorm h h') ≤ 5 * C₁ := by
                      have hbase := referenceDensityRealSum_le_card_mul
                        (T.filter (fun h' => referenceDensityNearPredicate h h'))
                        (pairNorm h) C₁ (by
                          intro h' hh'
                          exact hpair_le_C h h' hh (Finset.mem_filter.mp hh').1)
                      have hcard :
                          ((T.filter (fun h' => referenceDensityNearPredicate h h')).card : ℝ) ≤ 5 := by
                        exact_mod_cast hnearnumber h
                      calc
                        _ ≤ _ := hbase
                        _ ≤ 5 * C₁ := mul_le_mul_of_nonneg_right hcard hC₁.le
                    have hmid : h ∈ Finset.Icc (t - 3) (t + 4) :=
                      Finset.mem_Icc.mpr ⟨hmidlo, hmidhi⟩
                    simpa [hmid, htop] using hinner
              
          _ ≤ 40 * C₁ + 5 * C₂ := by
            have hmidSum :
                (∑ h ∈ S, if h ∈ Finset.Icc (t - 3) (t + 4) then 5 * C₁ else 0) ≤
                  40 * C₁ := by
              rw [Finset.sum_ite]
              simp only [Finset.sum_const_zero, add_zero]
              calc
                (∑ h ∈ S.filter (fun h => h ∈ Finset.Icc (t - 3) (t + 4)), 5 * C₁) =
                    ((S.filter (fun h => h ∈ Finset.Icc (t - 3) (t + 4))).card : ℝ) *
                      (5 * C₁) := by simp
                _ ≤ 8 * (5 * C₁) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hmiddleNumber) (by positivity)
                _ = 40 * C₁ := by ring
            have htopSum :
                (∑ h ∈ S, if t + 5 ≤ h then 5 * C₂ * q * (2 : ℝ) ^ (-h) else 0) ≤
                  5 * C₂ := by
              rw [Finset.sum_ite]
              simp only [Finset.sum_const_zero, add_zero]
              rw [← Finset.mul_sum]
              have hpow :
                  (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (-(t + 5)) * 2 = (1 / 8 : ℝ) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                rw [show t + 1 + (-(t + 5)) = -4 by omega]
                norm_num
              have hqfactor : q * (2 : ℝ) ^ (-(t + 5)) * 2 ≤ 1 / 8 := by
                calc
                  q * (2 : ℝ) ^ (-(t + 5)) * 2 ≤
                      (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (-(t + 5)) * 2 := by
                        have hfirst : q * (2 : ℝ) ^ (-(t + 5)) ≤
                            (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (-(t + 5)) :=
                          mul_le_mul_of_nonneg_right htbracket.2.le (zpow_nonneg (by norm_num) _)
                        exact mul_le_mul_of_nonneg_right hfirst (by norm_num)
                  _ = 1 / 8 := hpow
              have hgeom := htopInverse
              have hgeom' := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 5 * C₂ * q)
              have htotalFactor : 5 * C₂ * q * (2 : ℝ) ^ (-(t + 5)) * 2 ≤ 5 * C₂ := by
                calc
                  _ = 5 * C₂ * (q * (2 : ℝ) ^ (-(t + 5)) * 2) := by ring
                  _ ≤ 5 * C₂ * (1 / 8) := mul_le_mul_of_nonneg_left hqfactor (by positivity)
                  _ ≤ 5 * C₂ := by nlinarith [hC₂]
              calc
                (5 * C₂ * q) * ∑ h ∈ S.filter (fun h => t + 5 ≤ h), (2 : ℝ) ^ (-h) ≤
                    5 * C₂ * q * (2 : ℝ) ^ (-(t + 5)) * 2 := by
                      nlinarith [hgeom']
                _ ≤ 5 * C₂ := htotalFactor
            rw [Finset.sum_add_distrib]
            exact add_le_add hmidSum htopSum
      have hseparatedLowPart :
          (∑ h ∈ S, ∑ h' ∈ T,
            if referenceDensityLowerSeparatedPredicate h h' then pairNorm h h' else 0) ≤ C₁ := by
        calc
          _ ≤ (∑ h ∈ S,
              if h ∈ Finset.Icc (t - 1) (t + 2) then C₁ / 4 else 0) := by
                apply Finset.sum_le_sum
                intro h hh
                rw [← Finset.sum_filter]
                by_cases hwindow : h ∈ Finset.Icc (t - 1) (t + 2)
                · let U := T.filter (fun h' => referenceDensityLowerSeparatedPredicate h h')
                  have hinner : (∑ h' ∈ U, pairNorm h h') ≤ C₁ / 4 := by
                    by_cases hnonempty : U.Nonempty
                    · let a := M' + 1
                      have hUsub : U ⊆ Finset.Icc a (h - 3) := by
                        intro h' hh'
                        rcases Finset.mem_filter.mp hh' with ⟨hT, hsep⟩
                        have hT' : h' ∈ Finset.Icc (M' + 1) (N : ℤ) := by
                          change h' ∈ Finset.Icc (M' + 1) (N : ℤ)
                          exact hT
                        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hT').1, by omega⟩
                      obtain ⟨x, hx⟩ := hnonempty
                      rcases Finset.mem_filter.mp hx with ⟨hT, hsep⟩
                      have hT' : x ∈ Finset.Icc (M' + 1) (N : ℤ) := by
                        change x ∈ Finset.Icc (M' + 1) (N : ℤ)
                        exact hT
                      have hab : a ≤ h - 3 := by
                        dsimp [a]
                        exact le_trans (Finset.mem_Icc.mp hT').1 (by omega)
                      have hgeom := referenceDensityDyadicSeparation_sum_subset_le U a (h - 3)
                        h hUsub hab (by omega)
                      have hsumBound :
                          (∑ h' ∈ U, pairNorm h h') ≤ C₁ *
                            ∑ h' ∈ U, (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
                        calc
                          _ ≤ ∑ h' ∈ U,
                              C₁ * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
                                apply Finset.sum_le_sum
                                intro h' hh'
                                exact hperPair h h' hh (Finset.mem_filter.mp hh').1
                          _ = _ := by rw [Finset.mul_sum]
                      nlinarith [hsumBound, hgeom, hC₁.le]
                    · have hempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
                      simp [U, hempty]
                      positivity
                  dsimp [U] at hinner
                  simpa [hwindow] using hinner
                · have hout : h ≤ t - 2 ∨ t + 3 ≤ h := by
                    have hnot : h ∉ Finset.Icc (t - 1) (t + 2) := hwindow
                    simp only [Finset.mem_Icc, not_and, not_le] at hnot
                    omega
                  have hzero (h' : ℤ)
                      (hh' : h' ∈ T.filter
                        (fun h' => referenceDensityLowerSeparatedPredicate h h')) :
                      pairNorm h h' = 0 := by
                    have hT := (Finset.mem_filter.mp hh').1
                    have hsep := (Finset.mem_filter.mp hh').2
                    rcases hout with hlo | hhi
                    · have hsmall : h' ≤ t - 2 := by omega
                      have hz := referenceDensityFiniteShellPairBubble_zero_belowTransition
                        L hLpos N h h' chirality p hqpos hlo hsmall
                      simpa [pairNorm, hLpos] using congrArg (fun z : ℂ => ‖z‖) hz
                    · have hqsmall : q ≤ (2 : ℝ) ^ (h - 2) := by
                        have hpow : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ (h - 2) :=
                          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
                        exact htbracket.2.le.trans hpow
                      have hz := referenceDensityFiniteShellPairBubble_zero_of_gap_smallMomentum
                        L hLpos N h h' chirality p hsep hqsmall
                      simpa [pairNorm, hLpos] using congrArg (fun z : ℂ => ‖z‖) hz
                  have hsumzero :
                      (∑ h' ∈ T.filter
                        (fun h' => referenceDensityLowerSeparatedPredicate h h'), pairNorm h h') = 0 := by
                    apply Finset.sum_eq_zero
                    intro h' hh'
                    exact hzero h' hh'
                  simp [hwindow, hsumzero]
          _ ≤ C₁ := by
            rw [Finset.sum_ite]
            simp only [Finset.sum_const_zero, add_zero]
            calc
              (∑ h ∈ S.filter (fun h => h ∈ Finset.Icc (t - 1) (t + 2)), C₁ / 4) =
                  ((S.filter (fun h => h ∈ Finset.Icc (t - 1) (t + 2))).card : ℝ) *
                    (C₁ / 4) := by simp
              _ ≤ 4 * (C₁ / 4) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hwindowNumber) (by positivity)
              _ = C₁ := by ring
      have hseparatedHighPart :
          (∑ h ∈ S, ∑ h' ∈ T,
            if referenceDensityUpperSeparatedPredicate h h' then pairNorm h h' else 0) ≤ C₁ := by
        rw [Finset.sum_comm]
        calc
          _ ≤ (∑ h' ∈ T,
              if h' ∈ Finset.Icc (t - 1) (t + 2) then C₁ / 4 else 0) := by
                apply Finset.sum_le_sum
                intro h' hh'
                rw [← Finset.sum_filter]
                by_cases hwindow : h' ∈ Finset.Icc (t - 1) (t + 2)
                · let U := S.filter (fun h => referenceDensityLowerSeparatedPredicate h' h)
                  have hinner : (∑ h ∈ U, pairNorm h h') ≤ C₁ / 4 := by
                    by_cases hnonempty : U.Nonempty
                    · let a := M + 1
                      have hUsub : U ⊆ Finset.Icc a (h' - 3) := by
                        intro h hhS
                        rcases Finset.mem_filter.mp hhS with ⟨hS, hsep⟩
                        have hS' : h ∈ Finset.Icc (M + 1) (N : ℤ) := by
                          change h ∈ Finset.Icc (M + 1) (N : ℤ)
                          exact hS
                        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hS').1, by omega⟩
                      obtain ⟨x, hx⟩ := hnonempty
                      rcases Finset.mem_filter.mp hx with ⟨hS, hsep⟩
                      have hS' : x ∈ Finset.Icc (M + 1) (N : ℤ) := by
                        change x ∈ Finset.Icc (M + 1) (N : ℤ)
                        exact hS
                      have hab : a ≤ h' - 3 := by
                        dsimp [a]
                        exact le_trans (Finset.mem_Icc.mp hS').1 (by omega)
                      have hgeom := referenceDensityDyadicSeparation_sum_subset_le U a (h' - 3)
                        h' hUsub hab (by omega)
                      have hsumBound :
                          (∑ h ∈ U, pairNorm h h') ≤ C₁ *
                            ∑ h ∈ U, (2 : ℝ) ^ (-(Int.natAbs (h' - h) : ℤ)) := by
                        calc
                          _ ≤ ∑ h ∈ U,
                              C₁ * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
                                apply Finset.sum_le_sum
                                intro h hhS
                                exact hperPair h h' (Finset.mem_filter.mp hhS).1 hh'
                          _ = C₁ *
                              ∑ h ∈ U, (2 : ℝ) ^ (-(Int.natAbs (h' - h) : ℤ)) := by
                                rw [Finset.mul_sum]
                                apply Finset.sum_congr rfl
                                intro h hhS
                                rw [show h - h' = -(h' - h) by omega, Int.natAbs_neg]
                      nlinarith [hsumBound, hgeom, hC₁.le]
                    · have hempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
                      simp [U, hempty]
                      nlinarith [hC₁]
                  dsimp [U] at hinner
                  simpa [hwindow] using hinner
                · have hout : h' ≤ t - 2 ∨ t + 3 ≤ h' := by
                    have hnot : h' ∉ Finset.Icc (t - 1) (t + 2) := hwindow
                    simp only [Finset.mem_Icc, not_and, not_le] at hnot
                    omega
                  have hzero (h : ℤ)
                      (hh : h ∈ S.filter
                        (fun h => referenceDensityLowerSeparatedPredicate h' h)) :
                      pairNorm h h' = 0 := by
                    have hS := (Finset.mem_filter.mp hh).1
                    have hsep := (Finset.mem_filter.mp hh).2
                    rcases hout with hlo | hhi
                    · have hsmall : h ≤ t - 2 := by omega
                      have hz := referenceDensityFiniteShellPairBubble_zero_belowTransition
                        L hLpos N h h' chirality p hqpos hsmall hlo
                      simpa [pairNorm, hLpos] using congrArg (fun z : ℂ => ‖z‖) hz
                    · have hqsmall : q ≤ (2 : ℝ) ^ (h' - 2) := by
                        have hpow : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ (h' - 2) :=
                          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
                        exact htbracket.2.le.trans hpow
                      have hz := referenceDensityFiniteShellPairBubble_zero_of_reverseGap_smallMomentum
                        L hLpos N h h' chirality p hsep hqsmall
                      simpa [pairNorm, hLpos] using congrArg (fun z : ℂ => ‖z‖) hz
                  have hsumzero :
                      (∑ h ∈ S.filter
                        (fun h => referenceDensityLowerSeparatedPredicate h' h), pairNorm h h') = 0 := by
                    apply Finset.sum_eq_zero
                    intro h hh
                    exact hzero h hh
                  simp [hwindow, hsumzero]
          _ ≤ C₁ := by
            rw [Finset.sum_ite]
            simp only [Finset.sum_const_zero, add_zero]
            calc
              (∑ h' ∈ T.filter (fun h => h ∈ Finset.Icc (t - 1) (t + 2)), C₁ / 4) =
                  ((T.filter (fun h => h ∈ Finset.Icc (t - 1) (t + 2))).card : ℝ) *
                    (C₁ / 4) := by simp
              _ ≤ 4 * (C₁ / 4) := by
                have hcard : (T.filter (fun h => h ∈ Finset.Icc (t - 1) (t + 2))).card ≤ 4 :=
                  Finset.card_le_card (by intro h hh; exact (Finset.mem_filter.mp hh).2) |>.trans
                    (referenceDensityIcc_transition_card t)
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
              _ = C₁ := by ring
      have htotal := referenceDensityMixedCutoffBubble_eq_sum_shellPairs L hLpos N M M' chirality p
      calc
        ‖referenceDensityMixedCutoffBubble L hLpos N M M' chirality p‖ ≤
            ∑ h ∈ S, ∑ h' ∈ T, pairNorm h h' := by
          rw [htotal]
          calc
            ‖∑ h ∈ S, ∑ h' ∈ T,
                referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
              ∑ h ∈ S, ‖∑ h' ∈ T,
                referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ := by
                  exact norm_sum_le _ _
            _ ≤ ∑ h ∈ S, ∑ h' ∈ T,
                ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ := by
                  apply Finset.sum_le_sum
                  intro h hh
                  exact norm_sum_le _ _
        _ ≤ 2 * C₁ + 40 * C₁ + 5 * C₂ := by
          rw [referenceDensityPairSum_decomposition S T pairNorm]
          nlinarith [hnearPart, hseparatedLowPart, hseparatedHighPart]
  ⟩⟩

/-! ### Mixed lower-cutoff bubble bound

```lean
theorem referenceDensityMixedCutoffBubble_uniformBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (N : ℕ) (M M' : ℤ)
      (hMlo : referenceDensityTorusIRScaleIndex L - 1 ≤ M)
      (hMhi : M ≤ (N : ℤ))
      (hM'lo : referenceDensityTorusIRScaleIndex L - 1 ≤ M')
      (hM'hi : M' ≤ (N : ℤ)) (chirality : Bool) (p : ℤ × ℤ),
      p ≠ (0, 0) →
      ‖referenceDensityMixedCutoffBubble L (by linarith [hL]) N M M' chirality p‖ ≤ C
```

- Torus and cutoffs: `hL`, `N`, `hMlo`, `hMhi`, `hM'lo`, and `hM'hi` are exactly the source
  restrictions on the torus size and the two lower cutoffs.
- Chirality and external momentum: `chirality` and nonzero `p` quantify universally.
- Conclusion: the mixed bubble is bounded by one absolute `C`, uniformly in both lower cutoffs
  and the UV cutoff.
 -/

end TiltedIsing.Impl.RG

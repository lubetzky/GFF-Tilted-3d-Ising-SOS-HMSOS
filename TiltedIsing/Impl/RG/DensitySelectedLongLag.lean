-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedFiniteBirthComparison
import TiltedIsing.Impl.Reference.SelectedLagPathBound
import Mathlib.Tactic

/-! # Long-lag part of the signed local birth comparison -/

public section

open Filter Finset Metric
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open GMT17Printed

private theorem longLag_le_twoPaths {j t : ℕ} (hlag : j ≤ 4 * (j - t)) :
    decay (3 / 4) ^ (j - t) ≤
      (∑ l ∈ range (j + 1), decay (1 / 4) ^ (j - l) * decay (1 / 8) ^ l) *
        decay (1 / 4) ^ (j - t) := by
  have hLast : decay (1 / 8) ^ j ≤
      ∑ l ∈ range (j + 1), decay (1 / 4) ^ (j - l) * decay (1 / 8) ^ l := by
    have h := single_le_sum
      (f := fun l => decay (1 / 4) ^ (j - l) * decay (1 / 8) ^ l)
      (fun l _ => mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _))
      (mem_range.mpr (Nat.lt_succ_self j))
    simpa only [Nat.sub_self, pow_zero, one_mul] using h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hLast (pow_nonneg (decay_pos _).le _))
  simp only [decay_pow]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hcast : (j : ℝ) ≤ 4 * ((j - t : ℕ) : ℝ) := by exact_mod_cast hlag
  linarith

/-- On the selected chart, the coarse three-quarter bounds already pay
both paths for the long-lag unit columns. The initial reference column
is removed before comparing the pure birth, including when it is born at zero. -/
theorem packet8_selectedPureBirthComparison_of_longLag
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ cap > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ r > 0, ∃ A > 0, ∀ i (g : ℝ), |g| < r →
        ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
          (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X) {B G d : ℝ},
          0 ≤ B → 0 ≤ G → 0 ≤ d → |g| ≤ G * d →
          (∀ j t, t ≤ j → ‖S.memory j t‖ ≤ B * d * decay (3 / 4) ^ (j - t)) →
          ∀ j t, t ≤ j → j ≤ 4 * (j - t) → ∀ (ω : Fin 2) (a : Fin 2 × Fin 2),
          let D := packet7C3SelectedChart P i
          let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
          let unit (u v : Fin 2) : ℂ := if (u, v) = a then 1 else 0
          let path := ∑ l ∈ range (j + 1), decay (1 / 4) ^ (j - l) * decay (1 / 8) ^ l
          ∀ᶠ L : ℝ in atTop,
            ‖S.memory j t unit ω ω -
              (if a = (ω, ω) then nativeBirthColumn D g w L j t else 0)‖ ≤
              (B + A * G) * d * path * decay (1 / 4) ^ (j - t) := by
  obtain ⟨capLag, hcapLag, hLag⟩ := selectedNativeFiniteLag_path_le_of_proposition10
    support hsupport hPrinted
  obtain ⟨capUV, hcapUV, hUV⟩ := selectedNativeInitialColumn_path_le_of_proposition10
    support hsupport hPrinted
  refine ⟨min capLag capUV, lt_min hcapLag hcapUV, ?_⟩
  intro W b s P hcap
  obtain ⟨rLag, ALag, hrLag, hALag, hRefLag⟩ := hLag P (hcap.trans (min_le_left ..))
  obtain ⟨rUV, AUV, hrUV, hAUV, hRefUV⟩ := hUV P (hcap.trans (min_le_right ..))
  refine ⟨min rLag rUV, lt_min hrLag hrUV, ALag + AUV, add_pos hALag hAUV, ?_⟩
  intro i g hg X _ _ S B G d hB hG hd hCoupling hMem j t ht hlag ω a D w unit path
  have hgC (r : ℝ) (hr : min rLag rUV ≤ r) : (g : ℂ) ∈ ball 0 r := by
    simpa [mem_ball_zero_iff] using hg.trans_le hr
  have hUnit : ‖unit‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun u => ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v => ?_
    by_cases h : (u, v) = a <;> simp [unit, h]
  have hPhysical : ‖S.memory j t unit ω ω‖ ≤ B * d * decay (3 / 4) ^ (j - t) := by
    calc
      _ ≤ ‖S.memory j t unit ω‖ := norm_le_pi_norm _ _
      _ ≤ ‖S.memory j t unit‖ := norm_le_pi_norm _ _
      _ ≤ ‖S.memory j t‖ * ‖unit‖ := (S.memory j t).le_opNorm _
      _ ≤ ‖S.memory j t‖ := mul_le_of_le_one_right (norm_nonneg _) hUnit
      _ ≤ _ := hMem j t ht
  have hRef := hRefLag i w g (hgC _ (min_le_left ..)) j (j - t) (Nat.sub_le ..)
  have hUV := hRefUV i w g (hgC _ (min_le_right ..)) j
  filter_upwards [hRef, hUV] with L hRefL hUVL
  have hLagOnly : ‖nativeBirthColumn D g w L j t‖ ≤
      (ALag + AUV) * |g| * decay (3 / 4) ^ (j - t) := by
    simp only [Nat.sub_sub_self ht, show j - t = j ↔ t = 0 by omega,
      Complex.norm_real, Real.norm_eq_abs] at hRefL hUVL
    by_cases he : t = 0
    · subst t
      simp only [if_true, Nat.sub_zero] at hRefL ⊢
      calc
        _ = ‖(nativeBirthColumn D g w L j 0 + nativeInitialColumn D g w L j) -
              nativeInitialColumn D g w L j‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
        _ ≤ ALag * |g| * decay (3 / 4) ^ j + AUV * |g| * decay (3 / 4) ^ j :=
          add_le_add hRefL hUVL
        _ = _ := by ring
    · rw [if_neg he, add_zero] at hRefL
      exact hRefL.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hAUV.le) (abs_nonneg _))
        (pow_nonneg (decay_pos _).le _))
  have hRate : 0 ≤ decay (3 / 4) ^ (j - t) := pow_nonneg (decay_pos _).le _
  have hRefBound : ‖(if a = (ω, ω) then nativeBirthColumn D g w L j t else 0)‖ ≤
      (ALag + AUV) * (G * d) * decay (3 / 4) ^ (j - t) := by
    split_ifs
    · exact hLagOnly.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCoupling (add_nonneg hALag.le hAUV.le)) hRate)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (add_nonneg hALag.le hAUV.le) (mul_nonneg hG hd)) hRate
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ B * d * decay (3 / 4) ^ (j - t) +
        (ALag + AUV) * (G * d) * decay (3 / 4) ^ (j - t) := add_le_add hPhysical hRefBound
    _ = (B + (ALag + AUV) * G) * d * decay (3 / 4) ^ (j - t) := by ring
    _ ≤ (B + (ALag + AUV) * G) * d * (path * decay (1 / 4) ^ (j - t)) :=
      mul_le_mul_of_nonneg_left (longLag_le_twoPaths hlag) (by positivity)
    _ = _ := by ring

/-- The signed contraction comparison only needs new marked estimates for
births with lag less than a quarter of the receiving depth. A common disc
supplies the long-lag columns and the independent initial-column price. -/
theorem packet8_markedContraction_le_of_shortLagComparison
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ cap > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ r > 0, ∃ A > 0, ∃ B > 0, ∀ i (g : ℝ), |g| < r →
        ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
          (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X)
          (Γ : ℕ → Fin 2 → Fin 2 → ℂ) (state₀ : X) (j : ℕ) (ω : Fin 2)
          {U M G K C d : ℝ}, 0 ≤ U → 0 ≤ M → 0 ≤ G → 0 ≤ C → 0 ≤ d →
          let D := packet7C3SelectedChart P i
          let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
          let unit (a : Fin 2 × Fin 2) (u v : Fin 2) : ℂ := if (u, v) = a then 1 else 0
          let path := ∑ l ∈ range (j + 1), decay (1 / 4) ^ (j - l) * decay (1 / 8) ^ l
          ‖S.forcing state₀ j ω ω‖ ≤ U * d * decay (3 / 4) ^ j →
          ‖Γ 0 ω ω‖ ≤ M → |g| ≤ G * d →
          (∀ n t, t ≤ n → ‖S.memory n t‖ ≤ C * d * decay (3 / 4) ^ (n - t)) →
          (∀ t ≤ j, 4 * (j - t) < j → ∀ a : Fin 2 × Fin 2, ∀ᶠ L : ℝ in atTop,
            ‖S.memory j t (unit a) ω ω -
              (if a = (ω, ω) then nativeBirthColumn D g w L j t else 0)‖ ≤
              K * d * path * decay (1 / 4) ^ (j - t)) →
          ‖S.forcing state₀ j ω ω +
              (∑ t ∈ range (j + 1), ∑ a : Fin 2 × Fin 2,
                S.memory j t (unit a) ω ω * Γ t a.1 a.2) -
              ∑ t ∈ range (j + 1), packet8ReferenceMemory D g ω j t * Γ t ω ω‖ ≤
            (U + B * G * M) * d * decay (1 / 4) ^ j + max K (C + A * G) * d * path *
              ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) *
                ∑ a : Fin 2 × Fin 2, ‖Γ t a.1 a.2‖ := by
  obtain ⟨capLong, hcapLong, hLong⟩ :=
    packet8_selectedPureBirthComparison_of_longLag support hsupport hPrinted
  obtain ⟨capAll, hcapAll, hAll⟩ :=
    packet8_markedContraction_le_of_selectedFiniteBirthComparison support hsupport hPrinted
  refine ⟨min capLong capAll, lt_min hcapLong hcapAll, ?_⟩
  intro W b s P hcap
  obtain ⟨rLong, hrLong, A, hA, hLong⟩ := hLong P (hcap.trans (min_le_left ..))
  obtain ⟨rAll, hrAll, B, hB, hAll⟩ := hAll P (hcap.trans (min_le_right ..))
  refine ⟨min rLong rAll, lt_min hrLong hrAll, A, hA, B, hB, ?_⟩
  intro i g hg X _ _ S Γ state₀ j ω U M G K C d hU hM hG hC hd D w unit path
    hForcing hSource hCoupling hMemory hShort
  refine hAll i g (hg.trans_le (min_le_right ..)) S Γ state₀ j ω
    hU hM hG hd hForcing hSource hCoupling (K := max K (C + A * G)) ?_
  intro t ht a
  have hPath : 0 ≤ path := sum_nonneg (fun l _ =>
    mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _))
  have hRate : 0 ≤ decay (1 / 4) ^ (j - t) := pow_nonneg (decay_pos _).le _
  have hMax {m : ℝ} (h : m ≤ max K (C + A * G)) :
      m * d * path * decay (1 / 4) ^ (j - t) ≤
        max K (C + A * G) * d * path * decay (1 / 4) ^ (j - t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hd) hPath) hRate
  by_cases h : j ≤ 4 * (j - t)
  · filter_upwards [hLong i g (hg.trans_le (min_le_left ..)) S hC hG hd
      hCoupling hMemory j t ht h ω a] with L hL
    exact hL.trans (hMax (le_max_right ..))
  · filter_upwards [hShort t ht (Nat.lt_of_not_ge h) a] with L hL
    exact hL.trans (hMax (le_max_left ..))

end TiltedIsing.Impl.RG.Weak51

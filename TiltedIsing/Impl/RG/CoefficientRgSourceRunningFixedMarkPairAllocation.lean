-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkAllocation
import Mathlib.Tactic

/-! # The single-child and new-merger parts of the allocation sum -/

public section

namespace TiltedIsing.Impl.RG

/-- At order two, one marked child contributes the earlier pair once for
each possible child position. Two marked children contribute two singleton
bounds and one additional pinning factor. The factorial of the source pair
pays for the two possible orders of the distinct child positions. -/
theorem sourceAllocation_twoSource_sum_le {k : ℕ} {u X Y θ R : ℝ}
    (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hθ : 0 ≤ θ) (hR : 0 ≤ R) :
    let marked (o : Fin 2 → Fin k) := Finset.univ.image o
    let weight (o : Fin 2 → Fin k) :=
      ((∏ i, ((Fintype.card {l : Fin 2 // o l = i}).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ))
    (∑ o, weight o * (if (marked o).card = 1 then X * u ^ (k - 1)
      else R * θ * Y ^ 2 * u ^ (k - 2))) ≤
        (k : ℝ) * (X * u ^ (k - 1)) + (k : ℝ) ^ 2 / 2 * (R * θ * Y ^ 2 * u ^ (k - 2)) := by
  classical
  intro marked weight
  let S := Finset.univ.filter (fun o : Fin 2 → Fin k => (marked o).card = 1)
  let T := Finset.univ.filter (fun o : Fin 2 → Fin k => (marked o).card ≠ 1)
  have hPart : S ∪ T = Finset.univ := by ext o; simp [S, T, em]
  have hDisjoint : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro o ho h'o
    exact (Finset.mem_filter.mp h'o).2 (Finset.mem_filter.mp ho).2
  rw [← hPart, Finset.sum_union hDisjoint]
  have hCarry :
      (∑ o ∈ S, weight o *
        (if (marked o).card = 1 then X * u ^ (k - 1) else R * θ * Y ^ 2 * u ^ (k - 2))) =
      (k : ℝ) * (X * u ^ (k - 1)) := by
    calc
      _ = ∑ o ∈ S, weight o * (X * u ^ (k - 1)) :=
        Finset.sum_congr rfl (fun o ho => by rw [if_pos (Finset.mem_filter.mp ho).2])
      _ = _ := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          sourceAllocation_fixedMark_cardOne_sum_eq (I := Fin k) (0 : Fin 2)
            (fun _ => X * u ^ (k - 1))
  rw [hCarry]
  apply add_le_add_right
  have hFresh₀ : 0 ≤ R * θ * Y ^ 2 * u ^ (k - 2) := by positivity
  have hWeight (o : Fin 2 → Fin k) (ho : o ∈ T) : weight o = 1 / 2 := by
    have hne : o 0 ≠ o 1 := by
      intro h
      have he : o = fun _ => o 1 := by
        funext i
        fin_cases i
        · exact h
        · rfl
      apply (Finset.mem_filter.mp ho).2
      unfold marked
      rw [he, Finset.image_const ⟨0, Finset.mem_univ _⟩ (o 1), Finset.card_singleton]
    have hInj : Function.Injective o := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne hij).elim
      · exact (hne hij.symm).elim
      · rfl
    have hc (i : Fin k) : Fintype.card {l : Fin 2 // o l = i} ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      exact ⟨fun a b => Subtype.ext (hInj (a.property.trans b.property.symm))⟩
    have hf (i : Fin k) : (Fintype.card {l : Fin 2 // o l = i}).factorial = 1 :=
      Nat.factorial_eq_one.mpr (hc i)
    simp [weight, hf]
  calc
    _ = ∑ _o ∈ T, (1 / 2 : ℝ) * (R * θ * Y ^ 2 * u ^ (k - 2)) := by
      apply Finset.sum_congr rfl
      intro o ho
      rw [hWeight o ho, if_neg (Finset.mem_filter.mp ho).2]
    _ ≤ ∑ _o : Fin 2 → Fin k, (1 / 2 : ℝ) * (R * θ * Y ^ 2 * u ^ (k - 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun _ _ _ => mul_nonneg (by norm_num) hFresh₀)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

end TiltedIsing.Impl.RG

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellLiftedDatum

/-! # Extend a positive source word's pins to its finite support -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

private theorem pinned_dist_le {ι : Type*} [Fintype ι] (z : ι → ℤ × ℤ) (i j : ι) :
    dist (rgIntegerDisplacement (z i)) (rgIntegerDisplacement (z j)) ≤ planarTupleDiameter z := by
  rw [planarTupleDiameter_eq_diam]
  exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
    (Set.mem_range_self _) (Set.mem_range_self _)

/-- Adding all support pins to a positive source word costs at most the
support diameter. The field tuple can be anywhere in the plane. -/
theorem planarTupleDiameter_pinExtension_le
    {m M n : ℕ} (e : Fin m → ℤ × ℤ) (f : Fin M → ℤ × ℤ)
    (hm : 0 < m) (he : Set.range e ⊆ Set.range f) (x : Fin n → ℤ × ℤ) :
    planarTupleDiameter (Sum.elim f x) ≤
      planarTupleDiameter (Sum.elim e x) + planarTupleDiameter f := by
  let u : Fin m := ⟨0, hm⟩
  obtain ⟨v, hv⟩ := he (Set.mem_range_self u)
  have hcross (i : Fin M) (j : Fin n) :
      dist (rgIntegerDisplacement (f i)) (rgIntegerDisplacement (x j)) ≤
        planarTupleDiameter (Sum.elim e x) + planarTupleDiameter f := by
    have ht : dist (rgIntegerDisplacement (f v)) (rgIntegerDisplacement (x j)) ≤
        planarTupleDiameter (Sum.elim e x) := by
      rw [hv]
      exact pinned_dist_le (Sum.elim e x) (Sum.inl u) (Sum.inr j)
    calc
      _ ≤ dist (rgIntegerDisplacement (f i)) (rgIntegerDisplacement (f v)) +
          dist (rgIntegerDisplacement (f v)) (rgIntegerDisplacement (x j)) :=
        dist_triangle _ _ _
      _ ≤ planarTupleDiameter f + planarTupleDiameter (Sum.elim e x) :=
        add_le_add (pinned_dist_le f i v) ht
      _ = _ := add_comm _ _
  rw [planarTupleDiameter_eq_diam (Sum.elim f x)]
  apply Metric.diam_le_of_forall_dist_le (add_nonneg (planarTupleDiameter_nonneg _)
    (planarTupleDiameter_nonneg f))
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rcases i with i | i <;> rcases j with j | j
  · exact (pinned_dist_le f i j).trans (le_add_of_nonneg_left (planarTupleDiameter_nonneg _))
  · exact hcross i j
  · rw [dist_comm]
    exact hcross j i
  · exact (pinned_dist_le (Sum.elim e x) (Sum.inr i) (Sum.inr j)).trans
      (le_add_of_nonneg_right (planarTupleDiameter_nonneg f))

/-- The stretch-exponential price of reading a positive word at all
support pins is independent of its order, positions and field degree. -/
theorem planarSourcedWeight_pinExtension_le
    {m M n : ℕ} (e : Fin m → ℤ × ℤ) (f : Fin M → ℤ × ℤ)
    (hm : 0 < m) (he : Set.range e ⊆ Set.range f) (x : Fin n → ℤ × ℤ)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim f x))) ≤
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter f)) *
        Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x))) := by
  let a := s * planarTupleDiameter f
  let b := s * planarTupleDiameter (Sum.elim e x)
  have ha : 0 ≤ a := mul_nonneg hs (planarTupleDiameter_nonneg _)
  have hb : 0 ≤ b := mul_nonneg hs (planarTupleDiameter_nonneg _)
  have hroot : Real.sqrt (b + a) ≤ Real.sqrt a + Real.sqrt b := by
    apply (Real.sqrt_le_iff).2
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  exact (Real.sqrt_le_sqrt (by
    dsimp only [a, b]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (planarTupleDiameter_pinExtension_le e f hm he x) hs)).trans hroot

end TiltedIsing.Impl.RG

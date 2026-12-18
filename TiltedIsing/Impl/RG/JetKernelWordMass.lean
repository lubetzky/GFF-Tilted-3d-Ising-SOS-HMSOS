-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-!
# Summing prescribed derivative words without label multiplicities
 Prescribing the output derivative word leaves
exactly one term for each flavor word, including repeated flavors.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Split a jet word into its flavor and derivative words. -/
@[expose] def jetWordSplitEquiv (n : ℕ) :
    (Fin n → JetLeg) ≃ (Fin n → Fin 4) × (Fin n → JetMultiIndex) where
  toFun a := (fun i => (a i).1, fun i => (a i).2)
  invFun a := fun i => (a.1 i, a.2 i)
  left_inv a := by funext i; rfl
  right_inv a := rfl

/-- A prescribed derivative word contributes one flavor sum, without
the cardinality of the derivative label set as an extra factor. -/
theorem jetWord_sum_prescribed_derivatives {M : Type*} [AddCommMonoid M]
    (n : ℕ) (m : Fin n → JetMultiIndex) (F : (Fin n → Fin 4) → M) :
    (∑ a : Fin n → JetLeg,
      if (∀ i, (a i).2 = m i) then F (fun i => (a i).1) else 0) =
      ∑ α : Fin n → Fin 4, F α := by
  rw [← (jetWordSplitEquiv n).symm.sum_comp
    (fun a : Fin n → JetLeg =>
      if (∀ i, (a i).2 = m i) then F (fun i => (a i).1) else 0)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  change (∑ b : Fin n → JetMultiIndex, if (∀ i, b i = m i) then F α else 0) = F α
  simp only [← funext_iff]
  simp

/-- A finite sum of prescribed output derivative words contributes
only its explicit branch sum; no extra derivative-label multiplicity
appears when all flavor and position variables are summed. -/
theorem jetWord_prescribed_mass_le {J X : Type*} [Fintype J]
    (n : ℕ) (m : J → Fin n → JetMultiIndex)
    (F : (Fin n → Fin 4) → J → X → ℂ) (w : X → ENNReal) :
    (∑ a : Fin n → JetLeg, ∑' x : X, w x *
      ‖∑ j : J, if (∀ i, (a i).2 = m j i) then F (fun i => (a i).1) j x else 0‖ₑ) ≤
      ∑ j : J, ∑ α : Fin n → Fin 4, ∑' x : X, w x * ‖F α j x‖ₑ := by
  calc
    _ ≤ ∑ a : Fin n → JetLeg, ∑' x : X, ∑ j : J,
        if (∀ i, (a i).2 = m j i) then w x * ‖F (fun i => (a i).1) j x‖ₑ else 0 := by
      apply Finset.sum_le_sum
      intro a _
      apply ENNReal.tsum_le_tsum
      intro x
      have hh := mul_le_mul_right (enorm_sum_le Finset.univ
        (fun j : J => if (∀ i, (a i).2 = m j i) then
          F (fun i => (a i).1) j x else 0)) (w x)
      simpa only [Finset.mul_sum, apply_ite enorm, enorm_zero, mul_ite, mul_zero] using hh
    _ = ∑ j : J, ∑ a : Fin n → JetLeg, ∑' x : X,
        if (∀ i, (a i).2 = m j i) then w x * ‖F (fun i => (a i).1) j x‖ₑ else 0 := by
      calc
        _ = ∑ a : Fin n → JetLeg, ∑ j : J, ∑' x : X,
            if (∀ i, (a i).2 = m j i) then w x * ‖F (fun i => (a i).1) j x‖ₑ else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          simpa only [tsum_fintype] using (ENNReal.tsum_comm
            (f := fun x j => if (∀ i, (a i).2 = m j i) then
              w x * ‖F (fun i => (a i).1) j x‖ₑ else 0))
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hh := jetWord_sum_prescribed_derivatives n (m j)
        (fun α => ∑' x : X, w x * ‖F α j x‖ₑ)
      convert hh using 1
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp_all

/-- In two coordinates there are at most three multi-indices of any
fixed allowed order, proved by injection into the first coordinate. -/
theorem jetMultiIndex_order_card_le_three (r : ℕ) :
    (Finset.univ.filter (fun m : JetMultiIndex => m.order = r)).card ≤ 3 := by
  have hh := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun m : JetMultiIndex => m.order = r))
    (t := Finset.range 3) (fun m : JetMultiIndex => m.val 0)
    (by
      intro m hm
      change m.val 0 ∈ Finset.range 3
      rw [Finset.mem_range]
      have hp := m.property
      simp only [Fin.sum_univ_two] at hp
      omega)
    (by
      intro a ha b hb he
      change a.val 0 = b.val 0 at he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      simp only [JetMultiIndex.order, Fin.sum_univ_two] at ha' hb'
      apply Subtype.ext
      funext i
      fin_cases i
      · exact he
      · change a.val 1 = b.val 1
        omega)
  simpa only [Finset.card_range] using hh

/-- The sum of the Taylor-order factorials in a fixed derivative
branch is at most six. This is the quadratic finite-word factor; it does not count the derivative label set as independent
choices on every output leg. -/
theorem jetMultiIndex_order_factorial_sum_le_six (r : ℕ) :
    (∑ m : JetMultiIndex, if m.order = r then (Nat.factorial m.order : ℝ) else 0) ≤ 6 := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _m ∈ Finset.univ.filter (fun m : JetMultiIndex => m.order = r), (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro m _
      have hp : m.order ≤ 2 := m.property
      have he : m.order = 0 ∨ m.order = 1 ∨ m.order = 2 := by omega
      rcases he with he | he | he <;> norm_num [he]
    _ = ((Finset.univ.filter (fun m : JetMultiIndex => m.order = r)).card : ℝ) * 2 := by
      simp
    _ ≤ _ := by
      have hh : ((Finset.univ.filter (fun m : JetMultiIndex => m.order = r)).card : ℝ) ≤ 3 :=
        by exact_mod_cast jetMultiIndex_order_card_le_three r
      linarith

end TiltedIsing.Impl.RG

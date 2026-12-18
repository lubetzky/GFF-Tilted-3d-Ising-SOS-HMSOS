-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContactMass
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # Mass assembly for the centred marked torus shell -/

public section

open scoped ENNReal BigOperators

open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The six canonical two-colour contacts delimit the cost of the
local part of a marked shell. -/
theorem nativeMarkedContact_tsum_mass_le_of_strict
    (mass : NativePositionLocalLabel 1 → ℝ≥0∞) (B : ℝ≥0∞)
    (hzero : ∀ β, ¬ nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1) →
      mass β = 0)
    (hBound : ∀ β, nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1) →
      mass β ≤ B) :
    ∑' β, mass β ≤ 6 * B := by
  let strict : (Fin 2 → Bool × Bool) → Prop :=
    fun β => nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1)
  letI : DecidablePred strict := fun β => Nat.decLt _ _
  have hcard : (Finset.univ.filter strict).card = 6 := by decide
  let e : (Fin 2 → Bool × Bool) ≃ NativePositionLocalLabel 1 := Equiv.refl _
  rw [← e.tsum_eq mass, tsum_fintype, ← Finset.sum_filter_add_sum_filter_not _ strict]
  have hz : ∑ β ∈ Finset.univ.filter (fun β => ¬ strict β), mass (e β) = 0 :=
    Finset.sum_eq_zero fun β hβ => hzero β (Finset.mem_filter.mp hβ).2
  rw [hz, add_zero]
  refine (Finset.sum_le_sum (s := Finset.univ.filter strict)
    (fun β hβ => hBound (e β) (Finset.mem_filter.mp hβ).2)).trans_eq ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- The complete marked mass is at most the irrelevant mass plus the
cost of the six canonical contacts. -/
theorem nativePositionShellLabel_tsum_le_of_contactMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (mass : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 → ℝ≥0∞)
    (η : ℝ) (M : ℝ≥0∞)
    (hnon : (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}, mass l.val) ≤ M)
    (hzero : ∀ β : NativePositionLocalLabel 1,
      ¬ nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1) →
      mass (.contact β) = 0)
    (hBound : ∀ β : NativePositionLocalLabel 1,
      nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1) →
      mass (.contact β) ≤ ENNReal.ofReal (2 * η) * M) :
    ∑' l, mass l ≤ (1 + ENNReal.ofReal (12 * η)) * M := by
  classical
  let pred (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
    ∀ d : NativePositionLocalLabel 1, l ≠ .contact d
  let e : {l // ¬ pred l} ≃ NativePositionLocalLabel 1 :=
    { toFun := fun l => Classical.choose (not_forall.mp l.property)
      invFun := fun β => ⟨.contact β, fun h => h β rfl⟩
      left_inv := fun l => Subtype.ext (not_ne_iff.mp
        (Classical.choose_spec (not_forall.mp l.property))).symm
      right_inv := fun β => NativePositionShellLabel.contact.inj (not_ne_iff.mp
        (Classical.choose_spec (not_forall.mp
          (show ¬ pred (.contact β) from fun h => h β rfl)))) |>.symm }
  have he : (∑' l : {l // ¬ pred l}, mass l.val) = ∑' β : NativePositionLocalLabel 1, mass (.contact β) :=
    e.symm.tsum_eq (fun l => mass l.val) |>.symm
  rw [← (Equiv.sumCompl pred).tsum_eq mass, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  rw [he]
  calc
    _ ≤ M + 6 * (ENNReal.ofReal (2 * η) * M) :=
      add_le_add hnon (nativeMarkedContact_tsum_mass_le_of_strict _ _ hzero hBound)
    _ = _ := by
      rw [add_mul, one_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 6,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 3
      ring

/-- Removing all local rows leaves exactly the carried and Wick rows. -/
theorem nativePositionShellLabel_tsum_noncontact
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (m : Fin 2)
    (mass : NativePositionShellLabel labels (C := C) m → ℝ≥0∞) :
    (∑' l : {l : NativePositionShellLabel labels (C := C) m // ∀ b : C m, l ≠ .contact b},
      mass l.val) =
    (∑' i : I m, ∑' b, mass (.carry i b)) +
      (∑' r : ℕ, ∑' p : NativePositionShellTuple I m r,
        ∑' l : NativePositionWickBranch labels m p, mass (.wick r p l.1.val l.1.property l.2)) := by
  classical
  let noncontact : Set (NativePositionShellLabel labels (C := C) m) :=
    {l | ∀ b : C m, l ≠ .contact b}
  change (∑' l : noncontact, mass l.val) = _
  rw [tsum_subtype, nativePositionShellLabel_tsum]
  have hc (i : I m) (b : (nativePositionCarryTrim labels i).Branch) :
      noncontact.indicator mass (.carry i b) = mass (.carry i b) :=
    Set.indicator_of_mem (by simp [noncontact]) _
  have hw (r : ℕ) (p : NativePositionShellTuple I m r) (l : NativePositionWickBranch labels m p) :
      noncontact.indicator mass (.wick r p l.1.val l.1.property l.2) =
        mass (.wick r p l.1.val l.1.property l.2) :=
    Set.indicator_of_mem (by simp [noncontact]) _
  have hl (b : C m) : noncontact.indicator mass (.contact b) = 0 := by
    apply Set.indicator_of_notMem
    intro h
    change ∀ d : C m, NativePositionShellLabel.contact (labels := labels) b ≠ .contact d at h
    exact h b rfl
  simp only [hc, hw, hl, tsum_zero, add_zero]

/-- With corner fraction at most one thousandth and each of the unary and
rooted connected contributions at most three hundredths, the marked
small-divisor step fits the source path reserve. -/
theorem nativeColumnRate_le_decay {η u b : ℝ}
    (hη : η ≤ 1/1000) (hu : u ≤ 3/100) (hb : b ≤ 3/100)
    (hbase : 0 ≤ 51/100 + u + b) :
    (1 + 12 * η) * (51/100 + u + b) ≤ decay (3/4) := by
  calc
    _ ≤ (1 + 12 * (1/1000)) * (51/100 + u + b) :=
      mul_le_mul_of_nonneg_right (by linarith) hbase
    _ ≤ 51/100 + 2/25 := by linarith
    _ ≤ _ := smallDisc_carry_add_margin_le_decay

/-- The verified carry and Wick budgets yield the prescribed contraction
on the complete centred shell when its corner fraction and activities
fit the small-disc reserves. -/
theorem nativeColumnMass_le_decay_of_rowBudgets
    {out noncontact E M : ℝ≥0∞} {η u c e : ℝ}
    (hη₀ : 0 ≤ η) (hη : η ≤ 1/1000) (hu₀ : 0 ≤ u) (hu : u ≤ 3/100)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hE : E ≤ ENNReal.ofReal e) (hconn : c*e ≤ 3/100)
    (hrows : noncontact ≤ ((51/100 : ℝ≥0∞) + ENNReal.ofReal u + ENNReal.ofReal c * E) * M)
    (hcontact : out ≤ (1 + ENNReal.ofReal (12*η)) * noncontact) :
    out ≤ ENNReal.ofReal (decay (3/4)) * M := by
  have h51 : ENNReal.ofReal (51/100 : ℝ) = (51/100 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100)]
    norm_num
  have hf : 0 ≤ (51/100 : ℝ) + u + c*e := by positivity
  calc
    out ≤ (1 + ENNReal.ofReal (12*η)) *
        (((51/100 : ℝ≥0∞) + ENNReal.ofReal u + ENNReal.ofReal c * ENNReal.ofReal e) * M) :=
      hcontact.trans (mul_le_mul' le_rfl (hrows.trans (by gcongr)))
    _ = ENNReal.ofReal ((1 + 12*η) * (51/100 + u + c*e)) * M := by
      rw [← ENNReal.ofReal_mul hc, ← h51, ← ENNReal.ofReal_add (by norm_num) hu₀,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc he), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by norm_num) (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := mul_le_mul'
      (ENNReal.ofReal_le_ofReal (nativeColumnRate_le_decay hη hu hconn hf)) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1

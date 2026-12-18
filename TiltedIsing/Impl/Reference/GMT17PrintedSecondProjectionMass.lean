-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPinnedMass
import Mathlib.Tactic

/-! # Support mass of resolved child fields at the second parent

Each resolved child is a finite ordered word with a coefficient at its
original translation anchor. The output support may differ from the
support before projection and may contain repeated fields.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- Translate the positions in an ordered child word while keeping its colors. -/
def translateResolvedWord {n : ℕ} (u : Fin n → Leg) (x : Position) :
    Fin n → Leg := fun i => ((u i).1 + x, (u i).2)

private theorem translatedResolvedWord_moment {n : ℕ} (u : Fin n → Leg) (x : Position) :
    planeTopSupportMoment (Finset.univ.image (translateResolvedWord u x)) =
      planeTopSupportMoment (Finset.univ.image u) := by
  let e : ℝ × ℝ → ℝ × ℝ := fun y => y + realPosition x
  have he : Isometry e := isometry_add_right _
  unfold planeTopSupportMoment
  congr 1
  conv_rhs => rw [← he.diam_image]
  congr 1
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_image]
  apply congrArg (fun f : Fin n → ℝ × ℝ => f '' Set.univ)
  funext i
  ext <;> simp [e, translateResolvedWord, realPosition, Int.cast_add]

private theorem translatedResolvedWord_pins_le {n : ℕ} (u : Fin n → Leg) (g : Leg) :
    (∑' x : Position, if g ∈ Finset.univ.image (translateResolvedWord u x) then
      (1 : ℝ≥0∞) else 0) ≤ (n : ℝ≥0∞) := by
  let f (x : Position) (i : Fin n) : ℝ≥0∞ :=
    if x = g.1 - (u i).1 then 1 else 0
  calc
    _ ≤ ∑' x, ∑ i, f x i := by
      apply ENNReal.tsum_le_tsum
      intro x
      split_ifs with hx
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        have he : x = g.1 - (u i).1 := by
          have h := congrArg Prod.fst hi
          change (u i).1 + x = g.1 at h
          rw [add_comm] at h
          exact eq_sub_of_add_eq h
        exact (show f x i = 1 by simp only [f, he, ite_true]) ▸
          Finset.single_le_sum (f := f x) (fun _ _ => zero_le) (Finset.mem_univ i)
      · exact zero_le
    _ = n := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      have ht (i : Fin n) : (∑' x, f x i) = 1 := by
        rw [tsum_eq_single (g.1 - (u i).1)]
        · simp [f]
        · intro x hx
          simp [f, hx]
      simp [ht]

/-- Positive coefficient envelope formed by collecting all resolved child
words and their translations at the same ordered point word. -/
noncomputable def secondResolvedChildMass
    (I : ℕ → Type) (u : ∀ d, I d → Fin (2 * (d + 1)) → Leg)
    (A : ∀ d, I d → ℝ≥0∞) (d : ℕ) (w : Fin (2 * (d + 1)) → Leg) : ℝ≥0∞ :=
  ∑' q : I d × Position, if translateResolvedWord (u d q.1) q.2 = w then A d q.1 else 0

/-- Pinning an actual resolved field spends at most one translation for
each slot of the word. The bound retains all child terms and applies
when quadratic or quartic preparation moves the original fields. -/
theorem secondResolvedChildMass_pinned_le
    (I : ℕ → Type) (u : ∀ d, I d → Fin (2 * (d + 1)) → Leg)
    (A : ∀ d, I d → ℝ≥0∞) (b : ℝ) (hb : 0 ≤ b) (p : ℕ) (g : Leg) :
    (∑' S : {S : Finset Leg // g ∈ S},
      planeMomentSupportActivity
        (fun d w => ((secondResolvedChildMass I u A d w).toReal : ℂ)) b p S.val) ≤
      ∑' d : ℕ, ∑' a : I d, ENNReal.ofReal
        ((2 * b) ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.image (u d a)) ^ p) *
          A d a := by
  let V (d : ℕ) := Fin (2 * (d + 1)) → Leg
  let Q : PlaneKernel := fun d w => ((secondResolvedChildMass I u A d w).toReal : ℂ)
  let W (d : ℕ) (w : V d) := ENNReal.ofReal
    (b ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.image w) ^ p)
  let P (d : ℕ) (w : V d) := if g ∈ Finset.univ.image w then W d w else 0
  have hQ (d : ℕ) (w : V d) : ‖Q d w‖ₑ ≤ secondResolvedChildMass I u A d w := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hsupport := firstTreeSupportActivity_rooted_sum planeTopBareVertexSupport
    (planeWordMomentActivity Q b p) (fun _ => 1) g
  unfold planeMomentSupportActivity
  simp only [mul_one] at hsupport
  rw [hsupport, ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro d
  have hF (w : V d) :
      (if g ∈ planeTopBareVertexSupport ⟨d, w⟩ then planeWordMomentActivity Q b p ⟨d, w⟩ else 0)
      = P d w * ‖Q d w‖ₑ := by
    change (if g ∈ Finset.univ.image w then W d w * ‖Q d w‖ₑ else 0) = _
    by_cases hg : g ∈ Finset.univ.image w <;>
      simp only [P, hg, ite_true, ite_false, zero_mul]
  simp only [hF]
  calc
    _ ≤ ∑' w, P d w * secondResolvedChildMass I u A d w :=
      ENNReal.tsum_le_tsum (fun w => mul_le_mul' le_rfl (hQ d w))
    _ = ∑' a : I d, ∑' x : Position, P d (translateResolvedWord (u d a) x) * A d a := by
      simp only [secondResolvedChildMass, ENNReal.tsum_mul_left.symm]
      rw [ENNReal.tsum_comm, ENNReal.tsum_prod']
      refine tsum_congr fun a => tsum_congr fun x => ?_
      let w := translateResolvedWord (u d a) x
      change (∑' v : V d, P d v * (if w = v then A d a else 0)) = _
      rw [tsum_eq_single w]
      · simp [w]
      · intro v hv
        simp [hv.symm]
    _ ≤ ∑' a : I d, ENNReal.ofReal
        ((2 * b) ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.image (u d a)) ^ p) *
          A d a := by
      apply ENNReal.tsum_le_tsum
      intro a
      let n := 2 * (d + 1)
      let T := planeTopSupportMoment (Finset.univ.image (u d a)) ^ p
      let J (x : Position) := if g ∈ Finset.univ.image (translateResolvedWord (u d a) x)
        then (1 : ℝ≥0∞) else 0
      have he (x : Position) :
          P d (translateResolvedWord (u d a) x) = J x * ENNReal.ofReal (b ^ n * T) := by
        unfold P J W
        rw [translatedResolvedWord_moment]
        split_ifs <;> simp [n, T]
      simp only [he, mul_assoc, ENNReal.tsum_mul_right]
      rw [← mul_assoc]
      apply mul_le_mul' _ le_rfl
      refine (mul_le_mul' (translatedResolvedWord_pins_le (u d a) g) le_rfl).trans ?_
      change (n : ℝ≥0∞) * ENNReal.ofReal (b ^ n * T) ≤ ENNReal.ofReal ((2 * b) ^ n * T)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by unfold T planeTopSupportMoment; positivity)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

end TiltedIsing.Impl.Reference.GMT17Printed

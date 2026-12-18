-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosVolumeTranslation
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Volume strips for unrestricted SOS heights
The common-strip argument uses no monotonicity.
The auxiliary integer-action lemma below records the multiplicity explicitly.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- A half-open volume strip for an integer-valued charge. -/
abbrev ChargeWindow {α : Type*} (V : α → ℤ) (L : ℤ) :=
  {x : α // 0 ≤ V x ∧ V x < L}

/-- Multiplying a charge window by `m` gives exactly `m` representatives of
its integer-action orbits (the volume-strip count). -/
def chargeWindowEquiv {α : Type*} (V : α → ℤ) (a : ℤ → α → α)
    (d : ℤ) (hd : 0 < d) (m : ℕ)
    (hV : ∀ k x, V (a k x) = V x + d*k)
    (ha : ∀ k l x, a k (a l x) = a (k+l) x)
    (h0 : ∀ x, a 0 x = x) :
    ChargeWindow V (d*(m : ℤ)) ≃ ChargeWindow V d × Fin m where
  toFun x :=
    (⟨a (-(V x.1 / d)) x.1, by
      rw [hV]
      have hr := Int.emod_nonneg (V x.1) hd.ne'
      have hl := Int.emod_lt_of_pos (V x.1) hd
      have he := Int.emod_add_mul_ediv (V x.1) d
      constructor <;> nlinarith⟩,
    ⟨(V x.1 / d).toNat, by
      have hq : 0 ≤ V x.1 / d := Int.ediv_nonneg x.2.1 hd.le
      have hl : V x.1 / d < (m : ℤ) := (Int.ediv_lt_iff_lt_mul hd).2 (by
        simpa [mul_comm] using x.2.2)
      omega⟩)
  invFun p := ⟨a (p.2.val : ℤ) p.1.1, by
    rw [hV]
    have hi : 0 ≤ (p.2.val : ℤ) ∧ (p.2.val : ℤ)+1 ≤ (m : ℤ) := by
      constructor
      · exact_mod_cast Nat.zero_le p.2.val
      · exact_mod_cast Nat.succ_le_of_lt p.2.isLt
    constructor
    · exact add_nonneg p.1.2.1 (mul_nonneg hd.le hi.1)
    · nlinarith [mul_le_mul_of_nonneg_left hi.2 hd.le, p.1.2.2]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    have hq := Int.toNat_of_nonneg (Int.ediv_nonneg x.2.1 hd.le)
    rw [hq, ha, add_neg_cancel, h0]
  right_inv p := by
    have hq : V (a (p.2.val : ℤ) p.1.1) / d = (p.2.val : ℤ) := by
      rw [hV, Int.add_mul_ediv_left _ _ hd.ne']
      rw [Int.ediv_eq_zero_of_lt p.1.2.1 p.1.2.2]
      omega
    apply Prod.ext
    · apply Subtype.ext
      change a (-(V (a (p.2.val : ℤ) p.1.1) / d)) (a (p.2.val : ℤ) p.1.1) = _
      rw [hq, ha, neg_add_cancel, h0]
    · apply Fin.ext
      change (V (a (p.2.val : ℤ) p.1.1) / d).toNat = _
      rw [hq, Int.toNat_natCast]

/-- Nonnegative invariant weights on a multiple strip are summable exactly
when their weights on the fundamental strip are; the sum has multiplicity `m`.
This is the common-strip proof ingredient. -/
theorem chargeWindow_sum {α : Type*} (V : α → ℤ) (a : ℤ → α → α)
    (d : ℤ) (hd : 0 < d) (m : ℕ)
    (hV : ∀ k x, V (a k x) = V x + d*k)
    (ha : ∀ k l x, a k (a l x) = a (k+l) x)
    (h0 : ∀ x, a 0 x = x)
    (w : α → ℝ) (hw : ∀ k x, w (a k x) = w x)
    (hpos : ∀ x, 0 ≤ w x)
    (hs : Summable (fun x : ChargeWindow V d => w x.1)) :
    Summable (fun x : ChargeWindow V (d*(m : ℤ)) => w x.1) ∧
    (∑' x : ChargeWindow V (d*(m : ℤ)), w x.1) =
      (m : ℝ) * ∑' x : ChargeWindow V d, w x.1 := by
  let e := chargeWindowEquiv V a d hd m hV ha h0
  have hp : Summable (fun p : ChargeWindow V d × Fin m => w p.1.1) := by
    apply (summable_prod_of_nonneg (f := fun p : ChargeWindow V d × Fin m => w p.1.1)
      (fun p => hpos p.1.1)).2
    refine ⟨fun x => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hs.mul_left (m : ℝ)
  have he (x : ChargeWindow V (d*(m : ℤ))) : w (e x).1.1 = w x.1 := hw _ _
  refine ⟨(hp.comp_injective e.injective).congr he, ?_⟩
  calc
    (∑' x : ChargeWindow V (d*(m : ℤ)), w x.1) =
        ∑' x : ChargeWindow V (d*(m : ℤ)), w (e x).1.1 := tsum_congr (fun x => (he x).symm)
    _ = ∑' p : ChargeWindow V d × Fin m, w p.1.1 := e.tsum_eq (fun p : ChargeWindow V d × Fin m => w p.1.1)
    _ = ∑' x : ChargeWindow V d, ∑' i : Fin m, w x.1 := hp.tsum_prod
    _ = ∑' x : ChargeWindow V d, (m : ℝ) * w x.1 := by
      apply tsum_congr
      intro x
      rw [tsum_fintype]
      simp
    _ = (m : ℝ) * ∑' x : ChargeWindow V d, w x.1 := tsum_mul_left

/-- Absolutely summable invariant weights on a multiple strip are summable exactly
when their weights on the fundamental strip are; the sum has multiplicity `m`.
This is the common-strip proof ingredient. -/
theorem chargeWindow_signedSum {α : Type*} (V : α → ℤ) (a : ℤ → α → α)
    (d : ℤ) (hd : 0 < d) (m : ℕ)
    (hV : ∀ k x, V (a k x) = V x + d*k)
    (ha : ∀ k l x, a k (a l x) = a (k+l) x)
    (h0 : ∀ x, a 0 x = x)
    (w : α → ℝ) (hw : ∀ k x, w (a k x) = w x)
    (hs : Summable (fun x : ChargeWindow V d => w x.1)) :
    Summable (fun x : ChargeWindow V (d*(m : ℤ)) => w x.1) ∧
    (∑' x : ChargeWindow V (d*(m : ℤ)), w x.1) =
      (m : ℝ) * ∑' x : ChargeWindow V d, w x.1 := by
  let e := chargeWindowEquiv V a d hd m hV ha h0
  have hp : Summable (fun p : ChargeWindow V d × Fin m => w p.1.1) := by
    apply summable_norm_iff.mp
    apply (summable_prod_of_nonneg
      (f := fun p : ChargeWindow V d × Fin m => ‖w p.1.1‖) (fun p => norm_nonneg _)).2
    refine ⟨fun x => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hs.norm.mul_left (m : ℝ)
  have he (x : ChargeWindow V (d*(m : ℤ))) : w (e x).1.1 = w x.1 := hw _ _
  refine ⟨(hp.comp_injective e.injective).congr he, ?_⟩
  calc
    (∑' x : ChargeWindow V (d*(m : ℤ)), w x.1) =
        ∑' x : ChargeWindow V (d*(m : ℤ)), w (e x).1.1 := tsum_congr (fun x => (he x).symm)
    _ = ∑' p : ChargeWindow V d × Fin m, w p.1.1 := e.tsum_eq (fun p : ChargeWindow V d × Fin m => w p.1.1)
    _ = ∑' x : ChargeWindow V d, ∑' i : Fin m, w x.1 := hp.tsum_prod
    _ = ∑' x : ChargeWindow V d, (m : ℝ) * w x.1 := by
      apply tsum_congr
      intro x
      rw [tsum_fintype]
      simp
    _ = (m : ℝ) * ∑' x : ChargeWindow V d, w x.1 := tsum_mul_left

/-- Comparison of two charge-window normalizations of an invariant observable,
used for the common-strip sampling argument. -/
theorem chargeWindow_compare {α : Type*} (V : α → ℤ) (a b : ℤ → α → α)
    (d e : ℕ) (hd : (0 : ℤ) < d) (he : (0 : ℤ) < e)
    (hVa : ∀ k x, V (a k x) = V x + (d : ℤ)*k)
    (hVb : ∀ k x, V (b k x) = V x + (e : ℤ)*k)
    (ha : ∀ k l x, a k (a l x) = a (k+l) x)
    (hb : ∀ k l x, b k (b l x) = b (k+l) x)
    (h0a : ∀ x, a 0 x = x) (h0b : ∀ x, b 0 x = x)
    (w : α → ℝ) (hwa : ∀ k x, w (a k x) = w x)
    (hwb : ∀ k x, w (b k x) = w x)
    (hsa : Summable (fun x : ChargeWindow V (d : ℤ) => w x.1))
    (hsb : Summable (fun x : ChargeWindow V (e : ℤ) => w x.1)) :
    (∑' x : ChargeWindow V (d : ℤ), w x.1) =
      ((d : ℝ)/(e : ℝ)) * ∑' x : ChargeWindow V (e : ℤ), w x.1 := by
  have h1 := (chargeWindow_signedSum V a d hd e hVa ha h0a w hwa hsa).2
  have h2 := (chargeWindow_signedSum V b e he d hVb hb h0b w hwb hsb).2
  have h3 := congrArg (fun L : ℤ => ∑' x : ChargeWindow V L, w x.1)
    (mul_comm (d : ℤ) (e : ℤ))
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hh : (e : ℝ)*(∑' x : ChargeWindow V (d : ℤ), w x.1) =
      (d : ℝ)*(∑' x : ChargeWindow V (e : ℤ), w x.1) := h1.symm.trans (h3.trans h2)
  apply mul_left_cancel₀ heR
  rw [hh]
  field_simp

/-- A nonnegative weight summable on one fundamental strip is summable on
the other fundamental strip. -/
theorem chargeWindow_summable_other {α : Type*} (V : α → ℤ) (a : ℤ → α → α)
    (d e : ℕ) (hd : (0 : ℤ) < d) (he : (0 : ℤ) < e)
    (hV : ∀ k x, V (a k x) = V x + (d : ℤ)*k)
    (ha : ∀ k l x, a k (a l x) = a (k+l) x) (h0 : ∀ x, a 0 x = x)
    (w : α → ℝ) (hw : ∀ k x, w (a k x) = w x) (hpos : ∀ x, 0 ≤ w x)
    (hs : Summable (fun x : ChargeWindow V (d : ℤ) => w x.1)) :
    Summable (fun x : ChargeWindow V (e : ℤ) => w x.1) := by
  have hbig := (chargeWindow_sum V a d hd e hV ha h0 w hw hpos hs).1
  let inc : ChargeWindow V (e : ℤ) → ChargeWindow V ((d : ℤ)*(e : ℤ)) :=
    fun x => ⟨x.1,x.2.1,by
      have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by omega) he.le
      nlinarith [x.2.2]⟩
  have hi : Function.Injective inc := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun x : ChargeWindow V ((d : ℤ)*(e : ℤ)) => x.1) h
  exact hbig.comp_injective hi

end
end TiltedIsing.Impl.Transfer

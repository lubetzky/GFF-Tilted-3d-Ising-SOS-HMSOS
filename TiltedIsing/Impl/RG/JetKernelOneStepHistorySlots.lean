-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
import Mathlib.Tactic

/-!
# Recovering distinct original slots from deletion histories
 The recursive row/column deletion carrier
is faithfully encoded by its two lists of original occurrence slots.
This is the first map in the incident-field assignment comparison.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The black and white original-slot lists determine the complete
ordered deletion history, including every intermediate row/column index. -/
theorem jetKernelOneStep_history_slots_injective {q r : ℕ} :
    Function.Injective (fun h : ContractionHistory q r =>
      (contractionHistoryBlack h, contractionHistoryWhite h)) := by
  induction r generalizing q with
  | zero =>
    intro h h' _
    exact @Subsingleton.elim Unit _ h h'
  | succ r ih =>
    cases q with
    | zero => intro h; exact h.elim
    | succ q =>
      rintro ⟨i, j, h⟩ ⟨i', j', h'⟩ he
      have hb := congrArg Prod.fst he
      have hw := congrArg Prod.snd he
      simp only [contractionHistoryBlack, List.cons.injEq] at hb
      simp only [contractionHistoryWhite, List.cons.injEq] at hw
      obtain ⟨rfl, hb⟩ := hb
      obtain ⟨rfl, hw⟩ := hw
      have hbb : contractionHistoryBlack h = contractionHistoryBlack h' :=
        (List.map_injective_iff.mpr Fin.succAbove_right_injective) hb
      have hww : contractionHistoryWhite h = contractionHistoryWhite h' :=
        (List.map_injective_iff.mpr Fin.succAbove_right_injective) hw
      have hh := ih (Prod.ext hbb hww)
      subst h'
      rfl

/-- The covariance product is evaluated on original slots in exactly
the order of the tree-edge list. No sign, absolute value or determinant
expansion is hidden in this identity. -/
theorem jetKernelOneStep_history_covariance_slots {R : Type*} [CommRing R]
    {q r : ℕ} (C : Matrix (Fin q) (Fin q) R) (h : ContractionHistory q r) :
    contractionCovarianceProduct C h =
      (List.zipWith (fun i j => C i j)
        (contractionHistoryBlack h) (contractionHistoryWhite h)).prod := by
  induction r generalizing q with
  | zero => simp [contractionCovarianceProduct, contractionHistoryBlack, contractionHistoryWhite]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionCovarianceProduct, contractionHistoryBlack, contractionHistoryWhite,
        List.zipWith_cons_cons, List.prod_cons, ih]
      congr 1
      rw [List.zipWith_map]
      rfl

/-- Endpoint compatibility is exactly equality of the original-slot
endpoint list with the prescribed forest-edge endpoint list. Thus the
history encoding keeps the actual tree incidence, not only its degree. -/
theorem jetKernelOneStep_history_compatible_slots
    {V : Type*} [Fintype V] [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (h : ContractionHistory q es.length) :
    ContractionHistoryCompatible es b w h ↔
      List.zipWith (fun i j => s(b i, w j))
        (contractionHistoryBlack h) (contractionHistoryWhite h) =
        es.map (fun e => s(e.1.1, e.1.2)) := by
  induction es generalizing q with
  | nil => simp [ContractionHistoryCompatible, contractionHistoryBlack, contractionHistoryWhite]
  | cons e es ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [ContractionHistoryCompatible, contractionHistoryBlack, contractionHistoryWhite,
        List.zipWith_cons_cons, List.map_cons, List.cons.injEq, ih]
      rw [List.zipWith_map]
      rfl

/-- Each black original-slot list is an injection, so repeated physical
labels or positions never identify contracted occurrences. -/
@[expose] def jetKernelOneStepHistoryBlackEmbedding {q r : ℕ}
    (h : ContractionHistory q r) : Fin r ↪ Fin q where
  toFun i := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i)
  inj' := (contractionHistoryBlack_nodup h).injective_get.comp (Fin.cast_injective _)

/-- The white injection is independent of the black injection. -/
@[expose] def jetKernelOneStepHistoryWhiteEmbedding {q r : ℕ}
    (h : ContractionHistory q r) : Fin r ↪ Fin q where
  toFun i := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i)
  inj' := (contractionHistoryWhite_nodup h).injective_get.comp (Fin.cast_injective _)

end TiltedIsing.Impl.RG

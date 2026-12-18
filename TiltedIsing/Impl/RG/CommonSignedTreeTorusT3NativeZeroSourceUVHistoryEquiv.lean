-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVSignedReindex
import Mathlib.Tactic

/-! # Relabeling the original ordered ultraviolet contraction histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem history_eq_of_slots {q r : ℕ} {h h' : ContractionHistory q r}
    (hb : contractionHistoryBlack h = contractionHistoryBlack h')
    (hw : contractionHistoryWhite h = contractionHistoryWhite h') : h = h' := by
  induction r generalizing q with
  | zero => exact (Subsingleton.elim (α := Unit) h h')
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      rcases h' with ⟨i', j', h'⟩
      simp only [contractionHistoryBlack, contractionHistoryWhite, List.cons.injEq] at hb hw
      obtain ⟨rfl, hb⟩ := hb
      obtain ⟨rfl, hw⟩ := hw
      have hb' := List.map_injective_iff.mpr Fin.succAbove_right_injective hb
      have hw' := List.map_injective_iff.mpr Fin.succAbove_right_injective hw
      rw [ih hb' hw']

private theorem history_exists_slots {q r : ℕ} (b w : Equiv.Perm (Fin q))
    (h : ContractionHistory q r) :
    ∃ h' : ContractionHistory q r,
      contractionHistoryBlack h' = (contractionHistoryBlack h).map b ∧
      contractionHistoryWhite h' = (contractionHistoryWhite h).map w := by
  obtain ⟨h', hb, hw, _⟩ := physicalT3_nativeUVHistory_reindex_sign b w h
  exact ⟨h', hb, hw⟩

/-- The two full colour permutations act bijectively on original
contraction histories in the given forest order. Each image history is
determined by its ordered selected black and white slots. -/
noncomputable def physicalT3NativeUVHistoryEquiv {q r : ℕ}
    (b w : Equiv.Perm (Fin q)) : ContractionHistory q r ≃ ContractionHistory q r where
  toFun h := (history_exists_slots b w h).choose
  invFun h := (history_exists_slots b.symm w.symm h).choose
  left_inv h := by
    apply history_eq_of_slots
    · rw [(history_exists_slots b.symm w.symm _).choose_spec.1,
        (history_exists_slots b w h).choose_spec.1, List.map_map]
      simp
    · rw [(history_exists_slots b.symm w.symm _).choose_spec.2,
        (history_exists_slots b w h).choose_spec.2, List.map_map]
      simp
  right_inv h := by
    apply history_eq_of_slots
    · rw [(history_exists_slots b w _).choose_spec.1,
        (history_exists_slots b.symm w.symm h).choose_spec.1, List.map_map]
      simp
    · rw [(history_exists_slots b w _).choose_spec.2,
        (history_exists_slots b.symm w.symm h).choose_spec.2, List.map_map]
      simp

theorem physicalT3_nativeUVHistoryEquiv_black {q r : ℕ}
    (b w : Equiv.Perm (Fin q)) (h : ContractionHistory q r) :
    contractionHistoryBlack (physicalT3NativeUVHistoryEquiv b w h) =
      (contractionHistoryBlack h).map b :=
  (history_exists_slots b w h).choose_spec.1

theorem physicalT3_nativeUVHistoryEquiv_white {q r : ℕ}
    (b w : Equiv.Perm (Fin q)) (h : ContractionHistory q r) :
    contractionHistoryWhite (physicalT3NativeUVHistoryEquiv b w h) =
      (contractionHistoryWhite h).map w :=
  (history_exists_slots b w h).choose_spec.2

/-- The bijective history relabeling preserves forest compatibility
and transports the signed contraction, with the two full colour signs. -/
theorem physicalT3_nativeUVHistoryEquiv_signed
    {q : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V))
    (b w : Equiv.Perm (Fin q)) (vb vw : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length) :
    let h' := physicalT3NativeUVHistoryEquiv b w h
    (ContractionHistoryCompatible S.toList (vb ∘ b) (vw ∘ w) h ↔
      ContractionHistoryCompatible S.toList vb vw h') ∧
    ((contractionHistorySign h : ℂ) * contractionCovarianceProduct (C.submatrix b w) h) *
      outerResidualIntegral S (vb ∘ b) (vw ∘ w) h (C.submatrix b w) =
    ((Equiv.Perm.sign b : ℂ) * (Equiv.Perm.sign w : ℂ)) *
      (((contractionHistorySign h' : ℂ) * contractionCovarianceProduct C h') *
        outerResidualIntegral S vb vw h' C) := by
  obtain ⟨h', hb, hw, he⟩ := physicalT3_nativeUVHistory_signed_reindex S b w vb vw C h
  rw [show physicalT3NativeUVHistoryEquiv b w h = h' from history_eq_of_slots
    ((physicalT3_nativeUVHistoryEquiv_black b w h).trans hb.symm)
    ((physicalT3_nativeUVHistoryEquiv_white b w h).trans hw.symm)]
  exact he

/-- When the two complete insertions match, their Wick signs absorb the
two colour signs of the cofactor transport on each individual row.
The tree, the homogeneous scalar and all endpoint amplitudes are shared. -/
theorem physicalT3_nativeUVHistoryEquiv_BBF
    {q Q : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V))
    (b w : Fin q ≃ Fin Q) (vb vw : Fin Q → V) (C : Matrix (Fin Q) (Fin Q) ℂ)
    (sign sign' : ℂ) {n : ℕ} (amp : Fin n → ℂ)
    (hSign : let h : q = Q := by simpa only [Fintype.card_fin] using Fintype.card_congr b
      sign * ((Equiv.Perm.sign (b.trans (finCongr h.symm)) : ℂ) *
        (Equiv.Perm.sign (w.trans (finCongr h.symm)) : ℂ)) = sign') :
    ∃ e : ContractionHistory q S.toList.length ≃ ContractionHistory Q S.toList.length,
      ∀ h,
        contractionHistoryBlack (e h) = (contractionHistoryBlack h).map b ∧
        contractionHistoryWhite (e h) = (contractionHistoryWhite h).map w ∧
        (ContractionHistoryCompatible S.toList (vb ∘ b) (vw ∘ w) h ↔
          ContractionHistoryCompatible S.toList vb vw (e h)) ∧
        outerBBFProduct S (vb ∘ b) (vw ∘ w) h
            (sign * (contractionHistorySign h : ℂ)) amp (C.submatrix b w) =
          outerBBFProduct S vb vw (e h)
            (sign' * (contractionHistorySign (e h) : ℂ)) amp C := by
  have h : q = Q := by simpa only [Fintype.card_fin] using Fintype.card_congr b
  subst Q
  dsimp only at hSign
  simp only [finCongr_refl, Equiv.trans_refl] at hSign
  refine ⟨physicalT3NativeUVHistoryEquiv b w, fun h =>
    ⟨physicalT3_nativeUVHistoryEquiv_black b w h,
      physicalT3_nativeUVHistoryEquiv_white b w h, ?_⟩⟩
  have he := physicalT3_nativeUVHistoryEquiv_signed S b w vb vw C h
  refine ⟨he.1, ?_⟩
  unfold outerBBFProduct
  calc
    _ = sign * (∏ j, amp j) *
        (((contractionHistorySign h : ℂ) * contractionCovarianceProduct (C.submatrix b w) h) *
          outerResidualIntegral S (vb ∘ b) (vw ∘ w) h (C.submatrix b w)) := by ring
    _ = _ := by
      rw [he.2, ← hSign]
      ring

end TiltedIsing.Impl.RG.Packet3

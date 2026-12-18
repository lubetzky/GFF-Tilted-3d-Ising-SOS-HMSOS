-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryPhaseSum
import Mathlib.Tactic

/-! # The residual marked displacement in the physical rooted BBF sum -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Updating one black slot updates just the selected parent row using that
slot, whenever such a row exists. If the slot is residual, no selected row
changes (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryCovarianceProduct_moveBlack_eq_parentProduct
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (black : Option (Fin q)) (source : ℤ × ℤ) (s : ℝ) :
    let b j := jetKernelOneStepParentBlackSlot a h root j
    let w j := jetKernelOneStepParentWhiteSlot a h root j
    let C : Matrix (Fin q) (Fin q) ℂ := fun u v =>
      g.value (sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black source u)
        (z (sourceWhiteBlock q n v))
    (s ^ 2) ^ r * ‖contractionCovarianceProduct C h.2.val‖ =
      ∏ j, s ^ 2 * ‖g.value ((z (b j)).1,
        if black = some (jetKernelOneStepHistoryBlackEmbedding h.2.val
          (jetKernelOneStepParentLineIndex h.1.val h.1.property root j))
        then source else (z (b j)).2) (z (w j))‖ := by
  intro b w C
  cases black with
  | none =>
    simpa [C, sourceShellHistoryMoveSite, b, w] using
      sourceShellHistoryCovarianceProduct_eq_parentProduct g a h root z s
  | some k =>
    let u := sourceBlackBlock q n k
    let z' := Function.update z u ((z u).1, source)
    have hwhite (v : Fin q) : z' (sourceWhiteBlock q n v) = z (sourceWhiteBlock q n v) := by
      have hn : sourceWhiteBlock q n v ≠ u := by
        intro he
        have hv := congrArg Fin.val he
        change q + v.val = k.val at hv
        omega
      exact Function.update_of_ne hn _ _
    have hblack (v : Fin q) :
        z' (sourceBlackBlock q n v) =
          sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) (some k) source v := by
      by_cases hv : v = k
      · subst v
        simp [z', u, sourceShellHistoryMoveSite]
      · have hn : sourceBlackBlock q n v ≠ u := fun he =>
          hv ((sourceBlackBlock q n).injective he)
        rw [show z' (sourceBlackBlock q n v) = z (sourceBlackBlock q n v) from
          Function.update_of_ne hn _ _]
        simp [sourceShellHistoryMoveSite, hv]
    have hp := sourceShellHistoryCovarianceProduct_eq_parentProduct g a h root z' s
    dsimp only at hp
    rw [show C = (fun u v => g.value (z' (sourceBlackBlock q n u))
      (z' (sourceWhiteBlock q n v))) from by ext u v; simp only [C, hblack, hwhite]]
    refine hp.trans (Finset.prod_congr rfl fun j _ => ?_)
    let k' := jetKernelOneStepHistoryBlackEmbedding h.2.val
      (jetKernelOneStepParentLineIndex h.1.val h.1.property root j)
    have hb : b j = sourceBlackBlock q n k' := rfl
    have hw : w j = sourceWhiteBlock q n (jetKernelOneStepHistoryWhiteEmbedding h.2.val
        (jetKernelOneStepParentLineIndex h.1.val h.1.property root j)) := rfl
    change s ^ 2 * ‖g.value (z' (b j)) (z' (w j))‖ = _
    rw [hb, hw, hblack, hwhite]
    by_cases he : k = k'
    · subst k
      simp [k', sourceShellHistoryMoveSite]
    · simp [k', sourceShellHistoryMoveSite, he, Ne.symm he]

/-- The residual Gram displacement is paid by the first moment of the
marked child. The selected product may already include the black move;
that move translates at most one row of the original tree
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGResidualHistory_spatialSum_of_moment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (slot : Fin (a.words root).length) (source : ℤ × ℤ) (black : Option (Fin q))
    {R : ℝ} (hR : 0 ≤ R)
    (hblack : ∀ k, black = some k → a.owner (sourceBlackBlock q n k) = root) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    ∀ (K : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
      let charge (y : Y root) := R * ‖jetShellSite source - jetShellSite (y.val slot).2‖
      let A (i : Fin (r + 1)) (y : Y i) :=
        if hi : i = root then
          (K i y * jetPositionWeight κ s (Fin.cons source (fun j => (y.val j).2))) *
            charge (hi ▸ y)
        else K i y * jetPositionWeight κ s (fun j => (y.val j).2)
      (∀ i y, 0 ≤ K i y) →
      (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
      let F (yx : ((i : Fin (r + 1)) → Y i) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let C : Matrix (Fin q) (Fin q) ℂ := fun u v =>
          g.value (sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black source u)
            (z (sourceWhiteBlock q n v))
        (R * ‖jetShellSite source - jetShellSite (z ((a.words root).get slot)).2‖) *
          (jetPositionWeight κ s (Fin.cons source (fun j => (z (sourceRetainedBlock q n j)).2)) *
            ((s ^ 2) ^ r * ‖contractionCovarianceProduct C h.2.val‖)) *
          ∏ i, K i (yx.1 i)
      Summable F ∧ (∑' yx, F yx) ≤ (∏ i, N i) *
        ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s) := by
  classical
  intro Y X K N charge A hK hA F
  let e (j : {i : Fin (r + 1) // i ≠ root}) :=
    jetKernelOneStepHistoryBlackEmbedding h.2.val
      (jetKernelOneStepParentLineIndex h.1.val h.1.property root j)
  have he : Function.Injective e :=
    (jetKernelOneStepHistoryBlackEmbedding h.2.val).injective.comp
      (jetKernelOneStepParentLineIndex h.1.val h.1.property root).injective
  let moved (k : Fin q) := if hex : ∃ j, e j = k then some hex.choose else none
  let selected := black.bind moved
  have hselected (j : {i : Fin (r + 1) // i ≠ root}) :
      selected = some j ↔ black = some (e j) := by
    cases black with
    | none => simp [selected]
    | some k =>
      change moved k = some j ↔ some k = some (e j)
      unfold moved
      split
      · rename_i hex
        constructor
        · intro hh
          have hj := Option.some.inj hh
          rw [Option.some.injEq, ← hj]
          exact hex.choose_spec.symm
        · intro hh
          apply congrArg some
          apply he
          exact hex.choose_spec.trans (Option.some.inj hh)
      · rename_i hn
        simp only [reduceCtorEq, Option.some.injEq, false_iff]
        exact fun hh => hn ⟨j, hh.symm⟩
  have hroot (j : {i : Fin (r + 1) // i ≠ root}) (hj : selected = some j) :
      a.owner (jetKernelOneStepParentBlackSlot a h root j) = root :=
    hblack (e j) ((hselected j).mp hj)
  have hcharge (y : Y root) : 0 ≤ charge y := mul_nonneg hR (norm_nonneg _)
  have hout := sourceRGOrdinaryHistory_spatialSum_of_charge S a h root pivot
    selected source hroot K N charge hK hcharge hA
  have hF : F = fun yx : ((i : Fin (r + 1)) → Y i) × X =>
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm yx).val
      let b i := jetKernelOneStepParentBlackSlot a h root i
      let w i := jetKernelOneStepParentWhiteSlot a h root i
      let l i := ((z (b i)).1, if selected = some i then source else (z (b i)).2)
      charge (yx.1 root) * (jetPositionWeight κ s
        (Fin.cons source (fun j => (z (sourceRetainedBlock q n j)).2)) *
        ∏ i, s ^ 2 * ‖g.value (l i) (z (w i))‖) * ∏ i, K i (yx.1 i) := by
    funext yx
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm yx).val
    have hslot : (z ((a.words root).get slot)).2 = ((yx.1 root).val slot).2 := by
      have hz := congrArg Prod.snd
        (jetKernelOneStepSpatialEquiv_symm_word a root pivot yx.1 yx.2 root slot)
      simpa only [z, yx.2.property, add_zero] using hz
    dsimp only [F]
    rw [sourceShellHistoryCovarianceProduct_moveBlack_eq_parentProduct g a h root z black source s,
      hslot]
    simp only [charge, hselected, e]
    rfl
  rw [hF]
  exact hout

end TiltedIsing.Impl.RG

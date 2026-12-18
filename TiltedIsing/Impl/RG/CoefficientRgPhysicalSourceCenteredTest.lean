-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedPhase
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryMarkedSlots
import Mathlib.Tactic

/-! # Centering the actual full occurrence word in a Fourier test -/

public section

namespace TiltedIsing.Impl.RG

/-- Restricting a moved occurrence to a block moves exactly its
index in that block, if it has one (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceShellHistoryMoveSite_comp_block {q N : ℕ}
    (z : Fin N → JetLeg × (ℤ × ℤ)) (e : Fin q ↪ Fin N) (i : Fin N)
    (u : ℤ × ℤ) :
    sourceShellHistoryMoveSite z (some i) u ∘ e =
      sourceShellHistoryMoveSite (z ∘ e) (sourceRGOccurrenceInBlock e i) u := by
  classical
  funext j
  cases he : sourceRGOccurrenceInBlock e i with
  | none =>
    have hj : e j ≠ i := by
      intro hj
      have hj' := (sourceRGOccurrenceInBlock_eq_some_iff e i j).mpr hj
      rw [he] at hj'
      cases hj'
    simp [sourceShellHistoryMoveSite, Function.comp_apply, Function.update_of_ne hj]
  | some k =>
    have hki := (sourceRGOccurrenceInBlock_eq_some_iff e i k).mp he
    by_cases hj : j = k
    · subst j
      simp [sourceShellHistoryMoveSite, Function.comp_apply, hki]
    · have hej : e j ≠ i := fun hj' => hj (e.injective (hj'.trans hki.symm))
      simp [sourceShellHistoryMoveSite, Function.comp_apply,
        Function.update_of_ne hj, Function.update_of_ne hej]

/-- The Fourier test of the complete Wick datum minus its value at the
two centered sites is exactly the centered cumulant times the test at
the centered sites. The two marks have opposite signs and cannot lie
in the wrong contracted block (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredVertexCumulant_test_difference
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (hi : (z i).1.1.val % 2 = 0) (hl : (z l).1.1.val % 2 ≠ 0)
    (hbi : ∀ j, sourceWhiteBlock q n j ≠ i) (hwi : ∀ j, sourceBlackBlock q n j ≠ l)
    (u : ℤ × ℤ) (k : Fin n → ℂ) :
    let zc := sourceShellHistoryMoveSite (sourceShellHistoryMoveSite z (some i) u) (some l) u
    let T (w : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I * (sourceRGRetainedTestAngle (w ∘ sourceRetainedBlock q n) k : ℂ))
    let V (w : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a
        (fun f j => g.value (w (sourceBlackBlock q n f)) (w (sourceWhiteBlock q n j)))
    T z * V z - T zc * V zc = T zc * sourceRGCenteredVertexCumulant g a z i l u k := by
  intro zc T V
  have hnone (e : Fin q ↪ Fin (q + q + n)) (j : Fin (q + q + n))
      (h : ∀ f, e f ≠ j) : sourceRGOccurrenceInBlock e j = none := by
    unfold sourceRGOccurrenceInBlock
    exact dite_eq_right (fun ⟨f, hf⟩ => h f hf)
  have hb :
      zc ∘ sourceBlackBlock q n =
        sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n)
          (sourceRGOccurrenceInBlock (sourceBlackBlock q n) i) u := by
    unfold zc
    rw [sourceShellHistoryMoveSite_comp_block, hnone _ _ hwi]
    exact sourceShellHistoryMoveSite_comp_block z (sourceBlackBlock q n) i u
  have hw :
      zc ∘ sourceWhiteBlock q n =
        sourceShellHistoryMoveSite (z ∘ sourceWhiteBlock q n)
          (sourceRGOccurrenceInBlock (sourceWhiteBlock q n) l) u := by
    unfold zc
    rw [sourceShellHistoryMoveSite_comp_block, sourceShellHistoryMoveSite_comp_block,
      hnone _ _ hbi]
    rfl
  have hret :
      zc ∘ sourceRetainedBlock q n =
        sourceShellHistoryMoveSite
          (sourceShellHistoryMoveSite (z ∘ sourceRetainedBlock q n)
            (sourceRGOccurrenceInBlock (sourceRetainedBlock q n) i) u)
          (sourceRGOccurrenceInBlock (sourceRetainedBlock q n) l) u := by
    unfold zc
    rw [sourceShellHistoryMoveSite_comp_block, sourceShellHistoryMoveSite_comp_block]
  let P := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z i l u k : ℂ))
  have hangle := sourceRGRetainedTestAngle_centered z i l hi hl u k
  have hT : T z = T zc * P := by
    change Complex.exp (Complex.I * (sourceRGRetainedTestAngle (z ∘ sourceRetainedBlock q n) k : ℂ))
      = _
    dsimp only at hangle
    rw [hangle, ← hret, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hV : sourceRGCenteredVertexCumulant g a z i l u k = P * V z - V zc := by
    change P * V z - renormalizedVertexCumulant a (fun f j =>
      g.value (sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n)
        (sourceRGOccurrenceInBlock (sourceBlackBlock q n) i) u f)
        (sourceShellHistoryMoveSite (z ∘ sourceWhiteBlock q n)
          (sourceRGOccurrenceInBlock (sourceWhiteBlock q n) l) u j)) = _
    rw [← hb, ← hw]
    rfl
  rw [hV, hT]
  ring

/-- Moving the two marked sites does not modify an ordinary child's complete
word, since an occurrence has only one owner (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredMarkedWord_ordinarySlot
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (z : Fin N → JetLeg × (ℤ × ℤ)) (root v : Fin r) (hv : v ≠ root)
    (i l : Fin (a.words root).length) (j : Fin (a.words v).length) (u : ℤ × ℤ) :
    let x := (a.words v).get j
    sourceShellHistoryMoveSite
      (sourceShellHistoryMoveSite z (some ((a.words root).get i)) u)
      (some ((a.words root).get l)) u x = z x := by
  classical
  intro x
  have hx : a.owner x = v := a.support v x (List.get_mem _ _)
  have hne (m : Fin (a.words root).length) : x ≠ (a.words root).get m := by
    intro h
    have hm : a.owner ((a.words root).get m) = root := a.support root _ (List.get_mem _ _)
    exact hv (hx.symm.trans ((congrArg a.owner h).trans hm))
  simp only [sourceShellHistoryMoveSite, Option.elim_some,
    Function.update_of_ne (hne l), Function.update_of_ne (hne i)]

/-- The color mask supplies the block exclusions for the centered Fourier
test of the actual canonical marked datum (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.centeredCumulant_test_difference
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (root : Fin r)
    (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ))
    (hm : d.mask root (fun j => (z ((d.family.words root).get j)).1))
    (i l : Fin (d.family.words root).length) (u : ℤ × ℤ) (k : Fin d.external → ℂ) :
    let a := d.family
    let ib := (a.words root).get i
    let iw := (a.words root).get l
    (z ib).1.1.val % 2 = 0 → (z iw).1.1.val % 2 ≠ 0 →
    let zc := sourceShellHistoryMoveSite (sourceShellHistoryMoveSite z (some ib) u) (some iw) u
    let T (w : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I *
        (sourceRGRetainedTestAngle (w ∘ sourceRetainedBlock d.pairs d.external) k : ℂ))
    let V (w : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a (fun f j => g.value
        (w (sourceBlackBlock d.pairs d.external f)) (w (sourceWhiteBlock d.pairs d.external j)))
    T z * V z - T zc * V zc = T zc *
      sourceRGCenteredVertexCumulant (q := d.pairs) (n := d.external) g a z ib iw u k := by
  intro a ib iw hi hl
  obtain ⟨hbi, hwi⟩ := d.markedSlots_exclude_oppositeBlocks root _ hm i l hi hl
  exact sourceRGCenteredVertexCumulant_test_difference
    (q := d.pairs) (n := d.external) g a z ib iw hi hl hbi hwi u k

end TiltedIsing.Impl.RG

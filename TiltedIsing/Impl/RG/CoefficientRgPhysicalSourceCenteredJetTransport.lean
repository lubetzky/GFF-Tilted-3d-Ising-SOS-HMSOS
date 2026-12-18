-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredGramBudget
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetTransport
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear
import Mathlib.Tactic

/-! # Jet rescaling through the centered BBF subtraction -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

private theorem selected_mul_residual_row_column {q r : ℕ}
    (h : ContractionHistory q r) (C : Matrix (Fin q) (Fin q) ℂ)
    (u v : Fin q → ℂ) :
    let C' : Matrix (Fin q) (Fin q) ℂ := fun i j => u i * v j * C i j
    contractionCovarianceProduct C' h *
        ((∏ i, u (contractionResidualBlack h i)) *
          ∏ j, v (contractionResidualWhite h j)) =
      ((∏ i, u i) * ∏ j, v j) * contractionCovarianceProduct C h := by
  induction r generalizing q with
  | zero =>
    simp [contractionCovarianceProduct, contractionResidualBlack, contractionResidualWhite]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      obtain ⟨i, j, h⟩ := h
      let subC := C.submatrix i.succAbove j.succAbove
      let subU := u ∘ i.succAbove
      let subV := v ∘ j.succAbove
      let subC' : Matrix (Fin q) (Fin q) ℂ := fun a b => subU a * subV b * subC a b
      let e := finCongr (Nat.succ_sub_succ_eq_sub q r)
      change (u i * v j * C i j * contractionCovarianceProduct subC' h) *
        ((∏ a, subU (contractionResidualBlack h (e a))) *
          ∏ b, subV (contractionResidualWhite h (e b))) = _
      rw [e.prod_comp (fun a => subU (contractionResidualBlack h a)),
        e.prod_comp (fun b => subV (contractionResidualWhite h b))]
      rw [Fin.prod_univ_succAbove u i, Fin.prod_univ_succAbove v j]
      change _ = ((u i * ∏ a, subU a) * (v j * ∏ b, subV b)) *
        (C i j * contractionCovarianceProduct subC h)
      calc
        _ = (u i * v j * C i j) * (contractionCovarianceProduct subC' h *
            ((∏ a, subU (contractionResidualBlack h a)) *
              ∏ b, subV (contractionResidualWhite h b))) := by ring
        _ = _ := by rw [ih h subC subU subV]; ring

/-- Row and column weights transport through a single integrated BBF
history. Each contracted occurrence contributes its weight exactly once,
either on a selected line or in the residual determinant
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryValue_row_column
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (C : Matrix (Fin q) (Fin q) ℂ)
    (u v : Fin q → ℂ) :
    sourceShellHistoryValue S b w h (fun i j => u i * v j * C i j) =
      ((∏ i, u i) * ∏ j, v j) * sourceShellHistoryValue S b w h C := by
  let R := (∏ i, u (contractionResidualBlack h i)) *
    ∏ j, v (contractionResidualWhite h j)
  have hdet (t : S → ℝ) :
      (wickResidualMatrix S b w (fun i j => u i * v j * C i j) t h).det =
        R * (wickResidualMatrix S b w C t h).det := by
    let M := wickResidualMatrix S b w C t h
    let U := u ∘ contractionResidualBlack h
    let V' := v ∘ contractionResidualWhite h
    have hm : wickResidualMatrix S b w (fun i j => u i * v j * C i j) t h =
        fun i j => U i * (V' j * M i j) := by
      ext i j
      simp only [U, V', M, Function.comp_apply, wickResidualMatrix]
      ring
    rw [hm]
    have h₁ := Matrix.det_mul_column U (fun i j => V' j * M i j)
    have h₂ := Matrix.det_mul_row V' M
    exact (h₁.trans (congrArg (fun z : ℂ => (∏ i, U i) * z) h₂)).trans (by
      change (∏ i, U i) * ((∏ j, V' j) * M.det) = R * M.det
      exact (mul_assoc _ _ _).symm)
  unfold sourceShellHistoryValue
  simp_rw [hdet]
  rw [integral_const_mul, ← mul_assoc, selected_mul_residual_row_column]
  ring

/-- Rescaling jets commutes with centering the two marked sites in a
physical history. The same factor multiplies both terms of the subtraction
because the moves change only positions (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryCentered_rescaleJets
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (s : ℝ)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (bi wi : Option (Fin q))
    (x : ℤ × ℤ) (phase : ℂ) :
    let a' := sourceShellHistoryMoveSite a bi x
    let d' := sourceShellHistoryMoveSite d wi x
    let g' := sourceRGRescaledPairing g s
    let F (P : JetKernelOneStepPairingData p) (A D : Fin q → JetLeg × (ℤ × ℤ)) :=
      sourceShellHistoryValue S b w h (fun i j => P.value (A i) (D j))
    phase * F g' a d - F g' a' d' =
      ((∏ i, ((s : ℂ) ^ (a i).1.2.order)⁻¹) * ∏ j, ((s : ℂ) ^ (d j).1.2.order)⁻¹) *
        (phase * F g a d - F g a' d') := by
  intro a' d' g' F
  have hF (A D : Fin q → JetLeg × (ℤ × ℤ)) :
      F g' A D =
        ((∏ i, ((s : ℂ) ^ (A i).1.2.order)⁻¹) *
          ∏ j, ((s : ℂ) ^ (D j).1.2.order)⁻¹) * F g A D :=
    sourceShellHistoryValue_row_column S b w h (fun i j => g.value (A i) (D j)) _ _
  rw [hF a d, hF a' d']
  have ha (i : Fin q) : (a' i).1 = (a i).1 := sourceShellHistoryMoveSite_fst a bi x i
  have hd (i : Fin q) : (d' i).1 = (d i).1 := sourceShellHistoryMoveSite_fst d wi x i
  simp_rw [ha, hd]
  ring


/-- With the rescaled pairing, the jet weights on all contracted child
occurrences cancel exactly. The remaining factor is the jet weight on the
retained output word. The identity holds also when a child coefficient
vanishes, and applies before any spatial summation (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRGCenteredHistory_withChildJetWeight
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {s : ℝ} (hs : 0 < s) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (K : Fin r → ℝ)
    (bi wi : Option (Fin q)) (x : ℤ × ℤ) (phase : ℂ) :
    let b := z ∘ sourceBlackBlock q n
    let w := z ∘ sourceWhiteBlock q n
    let b' := sourceShellHistoryMoveSite b bi x
    let w' := sourceShellHistoryMoveSite w wi x
    let F (g₀ : JetKernelOneStepPairingData p) (B W : Fin q → JetLeg × (ℤ × ℤ)) :=
      sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val
        (fun i j => g₀.value (B i) (W j))
    let g' := sourceRGRescaledPairing g s
    let jet i := s ^ jetWordOrder (fun j => (z ((a.words i).get j)).1)
    let retained := s ^ jetWordOrder (fun j => (z (sourceRetainedBlock q n j)).1)
    ‖phase * F g' b w - F g' b' w'‖ * (∏ i, jet i * K i) =
      retained * ‖phase * F g b w - F g b' w'‖ * (∏ i, K i) := by
  intro b w b' w' F g' jet retained
  let f (j : Fin (q + q + n)) := s ^ (z j).1.2.order
  let B := ∏ i : Fin q, f (sourceBlackBlock q n i)
  let W := ∏ i : Fin q, f (sourceWhiteBlock q n i)
  have hsplit : (∏ i, jet i) = (B * W) * retained := by
    simp only [jet, retained, jetWordOrder, ← Finset.prod_pow_eq_pow_sum]
    rw [show (∏ i, ∏ j : Fin (a.words i).length, s ^ (z ((a.words i).get j)).1.2.order) =
      ∏ j, f j from jetKernelOneStep_prod_occurrences a f]
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    rfl
  have htrans := sourceShellHistoryCentered_rescaleJets g s h.1.val a.blackVertex
    a.whiteVertex h.2.val b w bi wi x phase
  change phase * F g' b w - F g' b' w' =
    ((∏ i, ((s : ℂ) ^ (b i).1.2.order)⁻¹) *
      ∏ i, ((s : ℂ) ^ (w i).1.2.order)⁻¹) *
      (phase * F g b w - F g b' w') at htrans
  rw [htrans, Finset.prod_mul_distrib, hsplit]
  simp only [norm_mul, norm_prod, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, Finset.prod_inv_distrib]
  change (B⁻¹ * W⁻¹ * ‖phase * F g b w - F g b' w'‖) *
      ((B * W * retained) * ∏ i, K i) = _
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hs.ne')
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hs.ne')
  field_simp

end TiltedIsing.Impl.RG

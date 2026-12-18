-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedLineReflection
public import TiltedIsing.External.Defs.GMT17PrintedTreeWordsSymbol
import all TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # Reflection at the ordered Fourier readout of printed words -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- In the inverse Fourier convention the horizontal conjugate
reflection sends a relative momentum to `-reflectY k`. -/
theorem printedHorizontalField_symbol (c : Fin 4) (k : Momentum) (F : PlaneField) :
    fieldSymbol c (-reflectY k) (printedHorizontalField F) =
      horizontalFieldSign c * star (fieldSymbol c k F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp only [map_add, star_add, hF, hG, mul_add]
  | single a u =>
    have h : Finsupp.single a u = u • planeFieldAt a := by simp [planeFieldAt]
    rw [h, map_smulₛₗ, printedHorizontalField_at a.1 a.2]
    simp only [map_smul, smul_eq_mul, starRingEnd_apply, star_mul, fieldSymbol,
      planeFieldAt, Finsupp.linearCombination_single, one_mul, neg_neg]
    by_cases ha : a.2 = c
    · simp only [ha, ite_true, positionCharacter_reflectY, positionCharacter_star, neg_neg]
      rw [show reflectY (reflectY k) = k by simp [reflectY]]
      ring
    · simp [ha]

/-- The reflected ordered word has one horizontal field sign per
external column and keeps the signed determinant. -/
theorem printedHorizontalWord_symbol {n : ℕ} (F : Fin n → PlaneField)
    (c : Fin n → Fin 4) (k : Fin n → Momentum) :
    wordSymbol (printedHorizontalField ∘ F) c (fun t => -reflectY (k t)) =
      (∏ t, horizontalFieldSign (c t)) * star (wordSymbol F c k) := by
  let A : Matrix (Fin n) (Fin n) ℂ := .of fun i t => fieldSymbol (c t) (k t) (F i)
  have hA : (Matrix.of fun i t => fieldSymbol (c t) (-reflectY (k t)) (printedHorizontalField (F i))) =
      Matrix.of (fun i t => horizontalFieldSign (c t) * A.map (starRingEnd ℂ) i t) := by
    ext i t
    exact printedHorizontalField_symbol (c t) (k t) (F i)
  change (Matrix.of fun i t => fieldSymbol (c t) (-reflectY (k t)) (printedHorizontalField (F i))).det =
    (∏ t, horizontalFieldSign (c t)) * star A.det
  rw [hA, Matrix.det_mul_row]
  change (∏ t, horizontalFieldSign (c t)) * ((starRingEnd ℂ).mapMatrix A).det = _
  rw [← (starRingEnd ℂ).map_det, starRingEnd_apply]

/-- Reflection of a finite signed word family commutes with reading
the outgoing symbol in a specified external degree. -/
theorem printedHorizontalTreeWords_symbol (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    TreeWords.symbol (P.map printedHorizontalWord) d c (fun t => -reflectY (k t)) =
      (∏ t, horizontalFieldSign (c t)) * star (P.symbol d c k) := by
  classical
  induction P with
  | nil => simp [TreeWords.symbol]
  | cons M P ih =>
    simp only [TreeWords.symbol, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      simp only [printedHorizontalWord, dite_true, printedHorizontalWord_symbol, star_add, star_mul]
      ring
    · simp [printedHorizontalWord, hm]

/-- The ordered quartic has horizontal sign (+1). -/
theorem printedHorizontalTreeWords_quartic (P : TreeWords) (k : Fin 4 → Momentum) :
    TreeWords.symbol (P.map printedHorizontalWord) 1 id (fun t => -reflectY (k t)) =
      star (P.symbol 1 id k) := by
  rw [printedHorizontalTreeWords_symbol]
  change (∏ t : Fin 4, horizontalFieldSign t) * star (P.symbol 1 id k) = _
  have h : (∏ t : Fin 4, horizontalFieldSign t) = 1 := by
    norm_num [Fin.prod_univ_four, horizontalFieldSign]
  rw [h, one_mul]

/-- The diagonal quadratic test has horizontal sign (+1). -/
theorem printedHorizontalTreeWords_diagonal (P : TreeWords) (c : Fin 4) (k : Fin 2 → Momentum) :
    TreeWords.symbol (P.map printedHorizontalWord) 0 (fun _ => c) (fun t => -reflectY (k t)) =
      star (P.symbol 0 (fun _ => c) k) := by
  rw [printedHorizontalTreeWords_symbol, Fin.prod_univ_two, ← pow_two,
    horizontalFieldSign_sq, one_mul]

end TiltedIsing.Impl.Reference.GMT17Printed

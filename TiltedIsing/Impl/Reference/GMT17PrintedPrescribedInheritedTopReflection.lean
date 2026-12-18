-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTopPlacementReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTranslatedTopChild
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingChild
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # Reflection after summing a prepared top child's translations -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem horizontalField_translate (x : Position) (V : PlaneField) :
    printedHorizontalField (printedFieldTranslate x V) =
      printedFieldTranslate (reflectY x) (printedHorizontalField V) := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V W hV hW => simp only [map_add, hV, hW]
  | single a c =>
    rw [show Finsupp.single a c = c • planeFieldAt a by simp [planeFieldAt]]
    rcases a with ⟨y, γ⟩
    simp only [map_smul, map_smulₛₗ, starRingEnd_apply, printedFieldTranslate_at,
      printedHorizontalField_at, star_mul, fermiPhase_star, fermiPhase_reflectY, reflectY_add,
      smul_smul]
    congr 1
    ring

private theorem printedFieldTranslate_add (x y : Position) (V : PlaneField) :
    printedFieldTranslate x (printedFieldTranslate y V) = printedFieldTranslate (y + x) V := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V W hV hW => simp only [map_add, hV, hW]
  | single a c =>
    rw [show Finsupp.single a c = c • planeFieldAt a by simp [planeFieldAt]]
    simp only [map_smul, printedFieldTranslate_at, fermiPhase_add, smul_smul, add_assoc]
    congr 1
    ring

private noncomputable def integratedPreparedAlternatingTest (m : ℕ) (F : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin (2 * (m + 1)))),
      F (u ∘ σ) = ((σ.sign : ℤ) : ℂ) * F u)
    (hS : ∀ u, Summable (translatedChildTerm F u))
    (hMixed : m = 0 → ∀ u, (u 0).2 ≠ (u 1).2 → HasSum (translatedChildTerm F u) 0) :
    PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ where
  toMultilinearMap := secondTranslatedRemainderMultilinear m F
  map_eq_zero_of_eq' := by
    intro V a b hab hne
    have hswap : V ∘ Equiv.swap a b = V := by
      funext k
      by_cases ha : k = a
      · subst k
        simpa using hab.symm
      by_cases hb : k = b
      · subst k
        simpa using hab
      exact congrArg V (Equiv.swap_apply_of_ne_of_ne ha hb)
    have h := secondTranslatedRemainderMultilinear_permute_of_slices m F hF
      (fun u j => hS (secondRemainderTermWord m u j)) hMixed V (Equiv.swap a b)
    rw [hswap, Equiv.Perm.sign_swap hne] at h
    push_cast at h
    linear_combination h / 2

/-- At a fixed internal top placement, translate the inherited child
through the receiving test before changing the retained order.
The reflected child and the child at the reflected internal placement
have the same summed signed response after their actual preparation.
The required summability is only that of the translated point slices. -/
theorem printedPreparedTopWords_horizontal_translated_hasSum_of_slices
    (a w z : ℝ) {s d : ℕ} (E : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, E⟩)
    (F : (Fin (2 * (d + 1)) → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin (2 * (d + 1)))),
      F (u ∘ σ) = ((σ.sign : ℤ) : ℂ) * F u)
    (hS : ∀ u, Summable (translatedChildTerm F u))
    (hMixed : d = 0 → ∀ u, (u 0).2 ≠ (u 1).2 → HasSum (translatedChildTerm F u) 0) :
    let P (p' : ShellTree.Positions 0 ⟨s, E⟩) (x : Position) :=
      ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩ x p'
    let R := secondChildTranslationMultilinear d F 0
    ∃ L : ℂ,
      HasSum (fun x : Position => TreeWords.response
        (((P p x).map printedHorizontalWord).flatMap (prepareWord z)) d R) L ∧
      HasSum (fun x : Position => TreeWords.response
        ((P (printedHorizontalTopPlacement E p) x).flatMap (prepareWord z)) d R) L := by
  intro P R
  let δ := (E 0).horizontalShift
  let p' : ShellTree.Positions 0 ⟨s, E⟩ := printedHorizontalTopPlacement E p
  let A := integratedPreparedAlternatingTest d F hF hS hMixed
  let X : TreeWords := (P p 0).map printedHorizontalWord
  let Y := P p' δ
  have hXY : X.response d A.toMultilinearMap = Y.response d A.toMultilinearMap := by
    simpa only [P, X, Y, δ, p', show reflectY (0 : Position) = 0 from rfl, zero_add] using
      printedTopWords_horizontal_response a w E p 0 A
  let L := rescaleEven z d * Y.response d A.toMultilinearMap
  have hX := preparedTranslatedWords_response_hasSum_of_slices z d X F hS
  have hY := preparedTranslatedWords_response_hasSum_of_slices z d Y F hS
  change HasSum _ (rescaleEven z d * X.response d A.toMultilinearMap) at hX
  rw [hXY] at hX
  let e : Position ≃ Position := (show Function.Involutive (reflectY : Position → Position) from
    fun x => by simp [reflectY]).toPerm _
  have hReflected (x : Position) :
      (P p (e x)).map printedHorizontalWord = X.map (translatePrintedWord x) := by
    rw [show P p (e x) = (P p 0).map (translatePrintedWord (e x)) from
      topChild_words_translate a w E (e x) p]
    simp only [X, List.map_map]
    congr 1
    funext M
    obtain ⟨m, M⟩ := M
    simp only [Function.comp_apply, printedHorizontalWord, translatePrintedWord]
    have hf : (printedHorizontalField ∘ fun i => printedFieldTranslate (e x) (M.field i)) =
        (fun i => printedFieldTranslate x (printedHorizontalField (M.field i))) := by
      funext i
      change printedHorizontalField (printedFieldTranslate (e x) (M.field i)) = _
      have he : reflectY (e x) = x := by simp [e, reflectY]
      rw [horizontalField_translate, he]
    exact congrArg (fun field => (⟨m, ⟨star M.weight, field⟩⟩ : WeightedWord)) hf
  let shift : Position ≃ Position := Equiv.addLeft δ
  have hShifted (x : Position) : P p' (shift x) = Y.map (translatePrintedWord x) := by
    rw [show P p' (shift x) = (P p' 0).map (translatePrintedWord (shift x)) from
      topChild_words_translate a w E (shift x) p']
    rw [show Y = (P p' 0).map (translatePrintedWord δ) from topChild_words_translate a w E δ p']
    simp only [List.map_map]
    congr 1
    funext M
    obtain ⟨m, M⟩ := M
    simp only [Function.comp_apply, translatePrintedWord]
    congr 3
    funext i
    exact (printedFieldTranslate_add x δ (M.field i)).symm
  refine ⟨L, e.hasSum_iff.mp ?_, shift.hasSum_iff.mp ?_⟩
  · apply hX.congr_fun
    intro x
    change TreeWords.response (((P p (e x)).map printedHorizontalWord).flatMap (prepareWord z)) d R = _
    rw [hReflected]
  · apply hY.congr_fun
    intro x
    change TreeWords.response ((P p' (shift x)).flatMap (prepareWord z)) d R = _
    rw [hShifted]

/-- The translation reflection for an inherited top child applies to
the actual signed second-shell branching test with any other point
fields fixed. The guarded line supplies summability, and mixed-color
quadratic words cancel before the retained order is changed. -/
theorem printedPreparedTopWords_horizontal_secondBranch_hasSum
    (a w z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    {s n d : ℕ} {degree : Fin (n + 2) → ℕ}
    (r : Fin (n + 2)) (v : PlaneSlot degree → Leg) (q : Probe 2 (2 * (d + 1)))
    (E : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, E⟩) :
    let P (p' : ShellTree.Positions 0 ⟨s, E⟩) (x : Position) :=
      ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, E⟩ x p'
    let R := secondChildTranslationMultilinear (degree r) (secondParentPointChildTest z r v q) 0
    ∃ L : ℂ,
      HasSum (fun x : Position => TreeWords.response
        (((P p x).map printedHorizontalWord).flatMap (prepareWord z)) (degree r) R) L ∧
      HasSum (fun x : Position => TreeWords.response
        ((P (printedHorizontalTopPlacement E p) x).flatMap (prepareWord z)) (degree r) R) L :=
  printedPreparedTopWords_horizontal_translated_hasSum_of_slices a w z E p _
    (secondParentPointChildTest_permute z hz r v q)
    (secondParentPointChildTest_translated_summable z hD hZ r v q)
    (fun hr u hu => secondParentPointChildTest_mixed_hasSum_zero z hD hZ hz r hr v q u hu)

end TiltedIsing.Impl.Reference.GMT17Printed

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTestReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTopPlacementReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeTranslation
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticSeries
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedContractionReflection
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # Reflection of the bare shell and the fresh printed boundaries -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ComplexConjugate

private theorem fieldSymbol_translate (c : Fin 4) (k : Momentum) (x : Position) (F : PlaneField) :
    fieldSymbol c k (printedFieldTranslate x F) =
      (fermiPhase c x * positionCharacter (-k) x) * fieldSymbol c k F := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp only [map_add, hF, hG, mul_add]
  | single u w =>
    rw [show Finsupp.single u w = w • planeFieldAt u by simp [planeFieldAt]]
    obtain ⟨y, γ⟩ := u
    simp only [map_smul, printedFieldTranslate_at, smul_eq_mul, fieldSymbol_at]
    by_cases hc : γ = c
    · simp only [hc, ite_true, positionCharacter_add]
      ring
    · simp [hc]

private theorem wordSymbol_torus_translate {n : ℕ} (c : Fin (n + 1) → Fin 4)
    (p : FreeMomenta n) (x : Position) (F : Fin (n + 1) → PlaneField) :
    wordSymbol (printedFieldTranslate x ∘ F) c (torusConservingMomenta c p) =
      wordSymbol F c (torusConservingMomenta c p) := by
  let k := torusConservingMomenta c p
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    .of fun i u => fieldSymbol (c u) (k u) (F i)
  have hM : (Matrix.of fun i u => fieldSymbol (c u) (k u) (printedFieldTranslate x (F i))) =
      Matrix.of (fun i u => (fermiPhase (c u) x * positionCharacter (-k u) x) * M i u) := by
    ext i u
    exact fieldSymbol_translate _ _ _ _
  change (Matrix.of fun i u => fieldSymbol (c u) (k u) (printedFieldTranslate x (F i))).det = M.det
  rw [hM, Matrix.det_mul_row, torusConserving_translationFactor, one_mul]

private theorem treeWords_torusSymbol_translate (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (u : FreeMomenta (2 * d + 1)) (y : Position) :
    TreeWords.symbol (P.map (translatePrintedWord y)) d c (torusConservingMomenta c u) =
      P.symbol d c (torusConservingMomenta c u) := by
  classical
  induction P with
  | nil => rfl
  | cons M P ih =>
    let k := torusConservingMomenta c u
    let T (N : WeightedWord) := if h : N.1 = d then N.2.weight * wordSymbol (h ▸ N.2.field) c k else 0
    change T (translatePrintedWord y M) + TreeWords.symbol (P.map (translatePrintedWord y)) d c k =
      T M + TreeWords.symbol P d c k
    rw [ih]
    congr 1
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      simp only [T, translatePrintedWord, dite_true]
      exact congrArg (M.weight * ·) (wordSymbol_torus_translate c u y M.field)
    · simp only [T, translatePrintedWord, dite_eq_right hm]

/-- Equality on ordered multilinear responses supplies equality of the
torus-tested words in each outgoing degree. -/
theorem TreeWords.ResponseEq.torusPairing_eq {P Q : TreeWords} (h : P.ResponseEq Q)
    {j d : ℕ} (q : Probe j (2 * (d + 1))) :
    torusPairing q (P.symbol d q.color) = torusPairing q (Q.symbol d q.color) :=
  congrArg (torusPairing q) (funext fun k =>
    (show P.response d (wordSymbolMap q.color k).toMultilinearMap =
      Q.response d (wordSymbolMap q.color k).toMultilinearMap from h d _))

/-- Removing the common anchor from a placed tree preserves its tested
value even after the inherited point remainders are expanded. -/
theorem printedPlacedTree_torusPairing_translate (a : ℝ) (j d : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (p : τ.Positions j) (x y : Position) (q : Probe (j + 1) (2 * (d + 1))) :
    torusPairing q ((τ.words a j s (x + y) p).symbol d q.color) =
      torusPairing q ((τ.words a j s x p).symbol d q.color) := by
  rw [(printedTreeWords_translateFrom_response a j s τ p x y).torusPairing_eq q]
  unfold torusPairing
  congr 1
  apply congrArg _
  funext u
  exact congrArg (fun v => v * ∏ i, (q.packet i).density (torusConservingMomenta q.color u i))
    (treeWords_torusSymbol_translate _ d q.color u y)

private theorem printedTopPlacement_horizontalTest (a w : ℝ) (d : ℕ) {s : ℕ}
    (E : Fin (s + 1) → BareEndpoint) (q : Probe 1 (2 * (d + 1)))
    (p : ChildPositions (fun _ : Fin (s + 1) => Unit)) :
    placedTreeTest a 0 (fun _ => (w, 0)) d ⟨s, E⟩ (printedHorizontalProbe q)
        (printedHorizontalTopPlacement E p) =
      (∏ i, horizontalFieldSign (q.color i)) * star
        (placedTreeTest a 0 (fun _ => (w, 0)) d ⟨s, E⟩ q p) := by
  let hist : ShellHistory 0 := fun _ => (w, 0)
  let τ : ShellTree 0 := ⟨s, E⟩
  let U (x : Position) := τ.words a 0 hist x (printedHorizontalTopPlacement E p)
  let V := τ.words a 0 hist 0 p
  let δ := (E 0).horizontalShift
  let q' := printedHorizontalProbe q
  have h₀ : torusPairing q' ((U δ).symbol d q.color) = torusPairing q' ((U 0).symbol d q.color) := by
    simpa only [zero_add, U, q', printedHorizontalProbe_color] using
      printedPlacedTree_torusPairing_translate a 0 d hist τ (printedHorizontalTopPlacement E p) 0 δ q'
  have h₁ : (U δ).symbol d q.color = TreeWords.symbol (V.map printedHorizontalWord) d q.color := by
    funext k
    have h := printedTopWords_horizontal_response a w E p 0 (wordSymbolMap q.color k)
    change TreeWords.response (U δ) d (wordSymbolMap q.color k).toMultilinearMap =
      TreeWords.response (V.map printedHorizontalWord) d (wordSymbolMap q.color k).toMultilinearMap
    simpa only [show reflectY (0 : Position) = 0 from rfl, zero_add] using h.symm
  change torusPairing q' ((U 0).symbol d q'.color) =
    (∏ i, horizontalFieldSign (q.color i)) * star (torusPairing q (V.symbol d q.color))
  rw [show q'.color = q.color from printedHorizontalProbe_color q]
  exact h₀.symm.trans ((congrArg (torusPairing q') h₁).trans
    (printedHorizontalTreeWords_torusPairing q V))

/-- The complete reflected top tree uses the same printed placement
family. Momentum conservation removes the contour-dependent shift. -/
theorem printedTopTree_horizontal (a w : ℝ) (d : ℕ) {s : ℕ} (E : Fin (s + 1) → BareEndpoint)
    (q : Probe 1 (2 * (d + 1)))
    (hS : Summable (placedTreeTest a 0 (fun _ => (w, 0)) d ⟨s, E⟩ q)) :
    Functional.treeValue a 0 (fun _ => (w, 0)) d ⟨s, E⟩ (printedHorizontalProbe q) =
      (∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a 0 (fun _ => (w, 0)) d ⟨s, E⟩ q) := by
  let I := ChildPositions (fun _ : Fin (s + 1) => Unit)
  let hist : ShellHistory 0 := fun _ => (w, 0)
  let f : I → ℂ := placedTreeTest a 0 hist d ⟨s, E⟩ q
  let g : I → ℂ := placedTreeTest a 0 hist d ⟨s, E⟩ (printedHorizontalProbe q)
  let c := ∏ i, horizontalFieldSign (q.color i)
  let e : Equiv.Perm I := printedHorizontalTopPlacement E
  have H : HasSum (g ∘ e) (c * star (∑' p, f p)) :=
    ((show Summable f from hS).hasSum.star.mul_left c).congr_fun
      (printedTopPlacement_horizontalTest a w d E q)
  change (∑' p, g p) = c * star (∑' p, f p)
  exact (e.hasSum_iff.mp H).tsum_eq

/-- The singleton positive-shell carry has the symmetry of the
prescribed real local quartic on the printed slow packets. -/
theorem printedTrivialTree_horizontal (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (q : Probe (j + 2) 4) :
    Functional.treeValue a (j + 1) s 1 (.inl ⟨rfl⟩) (printedHorizontalProbe q) =
      (∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s 1 (.inl ⟨rfl⟩) q) :=
  printedHorizontal_localQuartic q (s (Fin.last _)).1

end TiltedIsing.Impl.Reference.GMT17Printed

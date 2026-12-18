-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPlacementMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTreeBoundaryReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveTree
import Mathlib.Tactic

/-! # Joint placement fibres with an arbitrary receiving child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Keep the anchor and the remaining child positions fixed while
making the selected child's translation a free summation index. -/
@[expose] def splitRelativeTranslation {n : ℕ} (anchor r : Fin (n + 2)) (h : anchor ≠ r) :
    {y : Fin (n + 2) → Position // y anchor = 0} ≃
      {y : Fin (n + 2) → Position // y anchor = 0 ∧ y r = 0} × Position where
  toFun y := ⟨⟨Function.update y.val r 0,
    by simp only [Function.update_of_ne h, y.property],
    Function.update_self r 0 y.val⟩, y.val r⟩
  invFun p := ⟨Function.update p.1.val r p.2,
    by simp only [Function.update_of_ne h, p.1.property.1]⟩
  left_inv y := by
    apply Subtype.ext
    change Function.update (Function.update y.val r 0) r (y.val r) = y.val
    rw [Function.update_idem]
    exact Function.update_eq_self r y.val
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change Function.update (Function.update p.1.val r p.2) r 0 = p.1.val
      rw [Function.update_idem]
      exact (congrArg (Function.update p.1.val r) p.1.property.2.symm).trans
        (Function.update_eq_self r p.1.val)
    · exact Function.update_self r p.2 p.1.val

private theorem branch_recAnchor_test {n J d : ℕ} {P : Fin (n + 2) → Type}
    (z : ℝ) (F : ∀ i, Position → P i → TreeWords)
    (hF : ∀ i x y v, (F i (x + y) v).ResponseEq ((F i x v).map (translatePrintedWord y)))
    (q : Probe (J + 1) (2 * (d + 1))) (r : Fin (n + 2))
    (y : {y : Fin (n + 2) → Position // y r = 0}) (p : ∀ i, P i) :
    torusPairing q ((placedChildren J z 0 ((childPositionsEquivAt P r).symm (y, p)) F).symbol d q.color) =
      torusPairing q ((contractChildren J z (fun i => F i (y.val i) (p i))).symbol d q.color) := by
  let e := (childPositionsEquiv P).symm
  let t (i : Fin (n + 1)) := y.val i.succ - y.val 0
  have hindex : (childPositionsEquivAt P r).symm (y, p) = e (t, p) := rfl
  rw [hindex, placedChildren_eq_contract_at_translations]
  have ht : (Fin.cons 0 (fun k => 0 + t k) : Fin (n + 2) → Position) =
      fun i => y.val i + (-y.val 0) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp [t, sub_eq_add_neg]
  rw [ht]
  let W (i : Fin (n + 2)) := F i (y.val i) (p i)
  have hW := printedContractChildren_response_congr J z (fun i => hF i (y.val i) (-y.val 0) (p i))
  refine (hW.torusPairing_eq q).trans ?_
  refine ((printedContractChildren_translate_response J z W (-y.val 0)).torusPairing_eq q).trans ?_
  unfold torusPairing
  congr 1
  apply congrArg _
  funext u
  exact congrArg (fun v => v * ∏ i, (q.packet i).density (torusConservingMomenta q.color u i))
    (treeWords_torusSymbol_translate _ d q.color u (-y.val 0))

/-- The joint sum can fix any complementary child at the origin, and
then sum the chosen child's translation on each fibre. The internal
placements remain in the original printed tree at this step. -/
theorem printedPreparedBranch_hasSum_of_translationFibres {n J d : ℕ}
    {P : Fin (n + 2) → Type} [Countable (ChildPositions P)] (w : ∀ i, P i → ℝ) (N : Fin (n + 2) → ℕ)
    (z : ℝ) (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (q : Probe (J + 1) (2 * (d + 1))) (anchor r : Fin (n + 2)) (h : anchor ≠ r)
    (F G : ∀ i, Position → P i → TreeWords) (perm : Equiv.Perm (∀ i, P i))
    (hF : ∀ i, PlacedWordControl (w i) (F i) (N i))
    (hG : ∀ i, PlacedWordControl (w i) (G i) (N i))
    (hFw : ∀ i x y v, (F i (x + y) v).ResponseEq ((F i x v).map (translatePrintedWord y)))
    (hGw : ∀ i x y v, (G i (x + y) v).ResponseEq ((G i x v).map (translatePrintedWord y)))
    (hw : Summable (fun p : ChildPositions P => ((childPlacementWeight w p) ^ 4)⁻¹))
    (hfibres : ∀ (y : {y : Fin (n + 2) → Position // y anchor = 0 ∧ y r = 0}) (p : ∀ i, P i),
      ∃ v : ℂ,
        HasSum (fun x : Position => torusPairing q
          ((contractChildren J z (fun i => F i (Function.update y.val r x i) (p i))).symbol d q.color)) v ∧
        HasSum (fun x : Position => torusPairing q
          ((contractChildren J z (fun i => G i (Function.update y.val r x i) (perm p i))).symbol d q.color)) v) :
    ∃ v : ℂ,
      HasSum (fun p : ChildPositions P => torusPairing q ((placedChildren J z 0 p F).symbol d q.color)) v ∧
      HasSum (fun p : ChildPositions P => torusPairing q ((placedChildren J z 0 p G).symbol d q.color)) v := by
  let Y := {y : Fin (n + 2) → Position // y anchor = 0 ∧ y r = 0}
  let I := (Y × (∀ i, P i)) × Position
  let e (R : Equiv.Perm (∀ i, P i)) : ChildPositions P ≃ I := (childPositionsEquivAt P anchor).trans
    (((splitRelativeTranslation anchor r h).prodCongr R.symm).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl Y).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm)))
  let test (H : ∀ i, Position → P i → TreeWords) (p : ChildPositions P) :=
    torusPairing q ((placedChildren J z 0 p H).symbol d q.color)
  let slice (H : ∀ i, Position → P i → TreeWords) (R : Equiv.Perm (∀ i, P i)) (v : I) :=
    torusPairing q ((contractChildren J z
      (fun i => H i (Function.update v.1.1.val r v.2 i) (R v.1.2 i))).symbol d q.color)
  have ht (H : ∀ i, Position → P i → TreeWords) (R : Equiv.Perm (∀ i, P i))
      (hH : ∀ i x y v, (H i (x + y) v).ResponseEq ((H i x v).map (translatePrintedWord y)))
      (v : I) : test H ((e R).symm v) = slice H R v :=
    branch_recAnchor_test z H hH q anchor _ _
  have hsum (H : ∀ i, Position → P i → TreeWords) (R : Equiv.Perm (∀ i, P i))
      (hH : ∀ i, PlacedWordControl (w i) (H i) (N i))
      (hHt : ∀ i x y v, (H i (x + y) v).ResponseEq ((H i x v).map (translatePrintedWord y))) :
      HasSum (test H) (∑' v : I, slice H R v) := by
    have hs := (printedPreparedBranch_summable_of_placedControl w H N hD hZ hH hw q).of_norm
    have hs' : Summable (slice H R) := ((e R).symm.summable_iff.mpr hs).congr (ht H R hHt)
    exact (e R).symm.hasSum_iff.mp (hs'.hasSum.congr_fun fun v => ht H R hHt v)
  let e₀ : Equiv.Perm (∀ i, P i) := Equiv.refl _
  have hFs := hsum F e₀ hF hFw
  have hGs := hsum G perm hG hGw
  have hEq : (∑' v : I, slice F e₀ v) = ∑' v : I, slice G perm v := by
    have hF' : Summable (slice F e₀) := ((e e₀).symm.summable_iff.mpr hFs.summable).congr (ht F e₀ hFw)
    have hG' : Summable (slice G perm) := ((e perm).symm.summable_iff.mpr hGs.summable).congr (ht G perm hGw)
    rw [hF'.tsum_prod, hG'.tsum_prod]
    refine tsum_congr fun v => ?_
    obtain ⟨c, h₁, h₂⟩ := hfibres v.1 v.2
    exact h₁.tsum_eq.trans h₂.tsum_eq.symm
  exact ⟨_, hFs, hEq.symm ▸ hGs⟩

end TiltedIsing.Impl.Reference.GMT17Printed

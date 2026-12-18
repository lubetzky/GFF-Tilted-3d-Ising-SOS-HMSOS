-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchConservingFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPlacementFibres
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTreeBoundaryReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveTree
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPreparedSymbols
import Mathlib.Tactic

/-! # Changing the fixed anchor in the conserving placement sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem responseEq_symbol {P Q : TreeWords} (h : P.ResponseEq Q)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    P.symbol d c k = Q.symbol d c k :=
  h d (wordSymbolMap c k).toMultilinearMap

private theorem branch_recAnchor_symbol {n J d : ℕ} {P : Fin (n + 2) → Type}
    (z : ℝ) (F : ∀ i, Position → P i → TreeWords)
    (hF : ∀ i x y v, (F i (x + y) v).ResponseEq ((F i x v).map (translatePrintedWord y)))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : FreeMomenta (2 * d + 1)) (r : Fin (n + 2))
    (y : {y : Fin (n + 2) → Position // y r = 0}) (p : ∀ i, P i) :
    (placedChildren J z 0 ((childPositionsEquivAt P r).symm (y, p)) F).symbol d c
      (torusConservingMomenta c k) =
    (contractChildren J z (fun i => F i (y.val i) (p i))).symbol d c (torusConservingMomenta c k) := by
  let e := (childPositionsEquiv P).symm
  let t (i : Fin (n + 1)) := y.val i.succ - y.val 0
  have hindex : (childPositionsEquivAt P r).symm (y, p) = e (t, p) := rfl
  rw [hindex, placedChildren_eq_contract_at_translations]
  have ht : (Fin.cons 0 (fun i => 0 + t i) : Fin (n + 2) → Position) =
      fun i => y.val i + (-y.val 0) := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp
    · simp [t, sub_eq_add_neg]
  rw [ht]
  let W (i : Fin (n + 2)) := F i (y.val i) (p i)
  have hW := printedContractChildren_response_congr J z (fun i => hF i (y.val i) (-y.val 0) (p i))
  exact (responseEq_symbol hW d c _).trans
    ((responseEq_symbol (printedContractChildren_translate_response J z W (-y.val 0)) d c _).trans
      (treeWords_torusSymbol_translate _ d c k (-y.val 0)))

/-- Two summable placement families have equal probe tests when their
symbols agree after summing placements on the active conserving tuples. -/
theorem printedTorusPairing_hasSum_of_conservingEquality {ι : Type} [Countable ι]
    {J d : ℕ} (F G : ι → TreeWords) (q : Probe J (2 * (d + 1)))
    (hF : Summable fun p => (F p).symbolMass d) (hG : Summable fun p => (G p).symbolMass d)
    (h : ∀ p : FreeMomenta (2 * d + 1),
      let k := torusConservingMomenta q.color p
      (∀ i, k i ∈ allowedModes J) →
      (∑' t, (F t).symbol d q.color k) = ∑' t, (G t).symbol d q.color k) :
    ∃ v : ℂ,
      HasSum (fun t => torusPairing q ((F t).symbol d q.color)) v ∧
      HasSum (fun t => torusPairing q ((G t).symbol d q.color)) v := by
  have hEq : torusPairing q (fun k => ∑' t, (F t).symbol d q.color k) =
      torusPairing q (fun k => ∑' t, (G t).symbol d q.color k) := by
    unfold torusPairing
    congr 1
    apply congrArg _
    funext p
    let k := torusConservingMomenta q.color p
    by_cases hk : ∀ i, k i ∈ allowedModes J
    · exact congrArg (fun a => a * ∏ i, (q.packet i).density (k i)) (h p hk)
    · obtain ⟨i, hi⟩ := not_forall.mp hk
      have hz : (q.packet i).density (k i) = 0 := by
        by_contra hn
        exact hi ((q.packet i).supported hn)
      have hp : (∏ i, (q.packet i).density (k i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz
      change _ * (∏ i, (q.packet i).density (k i)) = _ * (∏ i, (q.packet i).density (k i))
      rw [hp, mul_zero, mul_zero]
  exact ⟨_, treeWords_hasSum_torusPairing_of_symbolMass F q hF,
    hEq.symm ▸ treeWords_hasSum_torusPairing_of_symbolMass G q hG⟩

private theorem branchConservingFibre_of_children {n d j : ℕ}
    {P : Fin (n + 2) → Type} {r : Fin (n + 2)} [Countable (P r)]
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (F G : ∀ i, Position → P i → TreeWords) (hOther : ∀ i, i ≠ r → F i = G i)
    {A B : Position → P r → TreeWords} {w : P r → ℝ} {N : ℕ}
    (hA : PlacedWordControl w A N) (hB : PlacedWordControl w B N)
    (hw : Summable fun i => (w i ^ 4)⁻¹)
    (hLeft : ∀ x p, (F r x p).ResponseEq
      (((A 0 p).map (translatePrintedWord x)).flatMap (prepareWord z)))
    (hRight : ∀ x p, (G r x p).ResponseEq
      (((B 0 p).map (translatePrintedWord x)).flatMap (prepareWord z)))
    (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' p, (A 0 p).symbol d c k) = ∑' p, (B 0 p).symbol d c k)
    (y : Fin (n + 2) → Position) (p : ∀ i : {i : Fin (n + 2) // i ≠ r}, P i.val)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (j + 2)) :
    let f (H : ∀ i, Position → P i → TreeWords) (v : P r × Position) :=
      (contractChildren (j + 1) z (fun i => H i (Function.update y r v.2 i)
        ((Equiv.piSplitAt r P).symm (v.1, p) i))).symbol d c k
    Summable (f F) → Summable (f G) →
    ∃ b : ℂ, HasSum (f F) b ∧ HasSum (f G) b := by
  classical
  intro f hF hG
  let O (i : {i : Fin (n + 2) // i ≠ r}) := F i.val (y i.val) (p i)
  let U (C : Position → P r → TreeWords) (v : P r × Position) (i : Fin (n + 2)) :=
    if h : i = r then ((C 0 v.1).map (translatePrintedWord v.2)).flatMap (prepareWord z) else O ⟨i, h⟩
  have hAt (H : ∀ i, Position → P i → TreeWords) (C : Position → P r → TreeWords)
      (hRest : ∀ i, i ≠ r → H i = F i)
      (hH : ∀ x p, (H r x p).ResponseEq
        (((C 0 p).map (translatePrintedWord x)).flatMap (prepareWord z))) (v : P r × Position) :
      f H v = (contractChildren (j + 1) z (U C v)).symbol d c k := by
    apply responseEq_symbol
    apply printedContractChildren_response_congr
    intro i
    by_cases hi : i = r
    · subst i
      simpa [Function.update_self, Equiv.piSplitAt, U] using hH v.2 v.1
    · simp [hi, U, O, Function.update_of_ne, Equiv.piSplitAt, hRest i hi, TreeWords.ResponseEq]
  have hL := hAt F A (fun _ _ => rfl) hLeft
  have hR := hAt G B (fun i hi => (hOther i hi).symm) hRight
  obtain ⟨b, hFA, hGB⟩ := printedBranchConservingFibre_hasSum_of_childSymbols z hz r O
    (Finset.range N) c k hk hA hB hw Echart hEq
    (fun i M h => Finset.mem_range.mpr (Nat.lt_of_succ_le (h.elim (hA.valence 0 i M) (hB.valence 0 i M))))
    (hF.congr hL) (hG.congr hR)
  exact ⟨b, hFA.congr_fun hL, hGB.congr_fun hR⟩

private theorem reindex_tsum_eq_of_jointFibres {α β γ : Type}
    (e : α ≃ β × γ) (F G : α → ℂ) (F' G' : β × γ → ℂ)
    (hF : Summable F) (hG : Summable G)
    (hF' : ∀ p, F (e.symm p) = F' p) (hG' : ∀ p, G (e.symm p) = G' p)
    (h : ∀ b, Summable (fun k => F' (b, k)) → Summable (fun k => G' (b, k)) →
      (∑' k, F' (b, k)) = ∑' k, G' (b, k)) :
    (∑' p, F p) = ∑' p, G p := by
  have hsF : Summable F' := (e.symm.summable_iff.mpr hF).congr hF'
  have hsG : Summable G' := (e.symm.summable_iff.mpr hG).congr hG'
  calc
    (∑' p, F p) = ∑' p, F' p := (e.symm.tsum_eq F).symm.trans (tsum_congr hF')
    _ = ∑' p, G' p := by
      rw [hsF.tsum_prod, hsG.tsum_prod]
      apply tsum_congr
      intro b
      have hi : Function.Injective (fun k : γ => (b, k)) := fun _ _ h => (Prod.mk.inj h).2
      exact h b (hsF.comp_injective hi) (hsG.comp_injective hi)
    _ = ∑' p, G p := (tsum_congr fun p => (hG' p).symm).trans (e.symm.tsum_eq G)

/-- The full conserving branch sum can replace any single inherited
child with a family agreeing on the summed conserving symbols. The
anchor is chosen outside that child before summing its joint fibre. -/
theorem printedPreparedBranch_conserving_eq_of_childSymbols {n d j : ℕ}
    {P : Fin (n + 2) → Type} [Countable (ChildPositions P)] (r : Fin (n + 2)) [Countable (P r)]
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (hD : dressingDefined (j + 1) z) (hZ : 1 + z ≠ 0)
    (F G : ∀ i, Position → P i → TreeWords) (hOther : ∀ i, i ≠ r → F i = G i)
    (w : ∀ i, P i → ℝ) (N : Fin (n + 2) → ℕ)
    (hF : ∀ i, PlacedWordControl (w i) (F i) (N i))
    (hG : ∀ i, PlacedWordControl (w i) (G i) (N i))
    (hFw : ∀ i x y v, (F i (x + y) v).ResponseEq ((F i x v).map (translatePrintedWord y)))
    (hGw : ∀ i x y v, (G i (x + y) v).ResponseEq ((G i x v).map (translatePrintedWord y)))
    (hw : Summable (fun p : ChildPositions P => ((childPlacementWeight w p) ^ 4)⁻¹))
    {A B : Position → P r → TreeWords}
    (hA : PlacedWordControl (w r) A (N r)) (hB : PlacedWordControl (w r) B (N r))
    (hw' : Summable fun i => (w r i ^ 4)⁻¹)
    (hLeft : ∀ x p, (F r x p).ResponseEq
      (((A 0 p).map (translatePrintedWord x)).flatMap (prepareWord z)))
    (hRight : ∀ x p, (G r x p).ResponseEq
      (((B 0 p).map (translatePrintedWord x)).flatMap (prepareWord z)))
    (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' p, (A 0 p).symbol d c k) = ∑' p, (B 0 p).symbol d c k)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : FreeMomenta (2 * d + 1))
    (hk : ∀ i, torusConservingMomenta c k i ∈ allowedModes (j + 2)) :
    let v := torusConservingMomenta c k
    (∑' p : ChildPositions P, (placedChildren (j + 1) z 0 p F).symbol d c v) =
    ∑' p : ChildPositions P, (placedChildren (j + 1) z 0 p G).symbol d c v := by
  classical
  intro v
  let anchor : Fin (n + 2) := if r = 0 then 1 else 0
  have ha : anchor ≠ r := by
    by_cases h : r = 0
    · simp [anchor, h]
    · simpa [anchor, h] using (Ne.symm h)
  let Y := {y : Fin (n + 2) → Position // y anchor = 0 ∧ y r = 0}
  let Rest := ∀ i : {i : Fin (n + 2) // i ≠ r}, P i.val
  let I := (Y × Rest) × (P r × Position)
  let e : ChildPositions P ≃ I :=
    (childPositionsEquivAt P anchor).trans
      (((splitRelativeTranslation anchor r ha).prodCongr
        ((Equiv.piSplitAt r P).trans (Equiv.prodComm _ _))).trans
        ((Equiv.prodProdProdComm Y Position Rest (P r)).trans
          ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))))
  let test (H : ∀ i, Position → P i → TreeWords) (p : ChildPositions P) :=
    (placedChildren (j + 1) z 0 p H).symbol d c v
  let slice (H : ∀ i, Position → P i → TreeWords) (b : I) :=
    (contractChildren (j + 1) z (fun i => H i (Function.update b.1.1.val r b.2.2 i)
      ((Equiv.piSplitAt r P).symm (b.2.1, b.1.2) i))).symbol d c v
  have ht (H : ∀ i, Position → P i → TreeWords)
      (hH : ∀ i x y p, (H i (x + y) p).ResponseEq ((H i x p).map (translatePrintedWord y))) (b : I) :
      test H (e.symm b) = slice H b :=
    branch_recAnchor_symbol z H hH c k anchor _ _
  have hs (H : ∀ i, Position → P i → TreeWords)
      (hH : ∀ i, PlacedWordControl (w i) (H i) (N i)) : Summable (test H) := by
    have hm := (placedChildControl_of_children hD hZ w H N hH).summable_symbolMass hw 0 d
    exact (hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_treeWords_symbol_le _ d c v)).of_norm
  change (∑' p, test F p) = ∑' p, test G p
  apply reindex_tsum_eq_of_jointFibres e (test F) (test G) (slice F) (slice G)
    (hs F hF) (hs G hG) (ht F hFw) (ht G hGw)
  intro b hFb hGb
  obtain ⟨x, hx, hy⟩ := branchConservingFibre_of_children z hz F G hOther hA hB hw'
    hLeft hRight Echart hEq b.1.val b.2 c v hk hFb hGb
  exact hx.tsum_eq.trans hy.tsum_eq.symm

end TiltedIsing.Impl.Reference.GMT17Printed

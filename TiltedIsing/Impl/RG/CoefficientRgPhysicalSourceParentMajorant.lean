-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceParentFiber
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedGluing
import Mathlib.Tactic

/-! # Pointwise selected-line majorant in rooted BBF coordinates -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The geometrically weighted difference on a selected line from the marked
root is bounded by its actual displaced row times the weights of the other
lines. Both black/white orientations use the same signed line coordinate
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedAxisRow_weighted_sub_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1))
    (X : Fin (r + 1) → Set (ℝ × ℝ)) (hX : ∀ i, Bornology.IsBounded (X i))
    (a b : {v : Fin (r + 1) // v ≠ root} → ℤ × ℤ)
    (ha : ∀ v, rgIntegerDisplacement (a v) ∈ X (renormalizedAnchorParent G hc root v))
    (hb : ∀ v, rgIntegerDisplacement (b v) ∈ X v.val)
    (v : {v : Fin (r + 1) // v ≠ root})
    (hv : renormalizedAnchorParent G hc root v = root)
    (u : ℤ × ℤ) (hu : rgIntegerDisplacement u ∈ X root)
    (l m : JetLeg) (moveBlack : Bool) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let endpoints := ((l, if moveBlack then a v else b v), (m, if moveBlack then b v else a v))
    let moved := ((l, if moveBlack then u else b v), (m, if moveBlack then b v else u))
    let d := if moveBlack then a v - u else u - a v
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) *
      (s ^ 2 * ‖g.value moved.1 moved.2 - g.value endpoints.1 endpoints.2‖) ≤
      ((∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s (a i - b i)) *
      sourceRGSelectedAxisRow g κ s moved moveBlack d := by
  classical
  intro endpoints moved d
  let J (z : ℤ × ℤ) := g.value (l, z) (m, 0)
  let x := moved.1.2 - moved.2.2
  have hpair (a b : ℤ × ℤ) : g.value (l, a) (m, b) = J (a - b) := by
    simpa only [sub_add_cancel, zero_add] using (g.translate b (l, a - b) (m, 0))
  have hd : endpoints.1.2 - endpoints.2.2 = x + d := by
    cases moveBlack <;> simp [moved, x, endpoints, d]
  let line (z w : ℤ × ℤ) := jetKernelOneStepLineWeight κ s (x + z) *
    ‖J (x + w) - J (x + z)‖
  have hh (k : ℕ) :
      sourceDisplacementHorizontal d (k + 1) =
        sourceDisplacementHorizontal d k + (d.1.sign, 0) := by
    simp [sourceDisplacementHorizontal, Nat.cast_succ, mul_add, Prod.mk_add_mk]
  have hvert (k : ℕ) :
      sourceDisplacementVertical d (k + 1) =
        sourceDisplacementVertical d k + (0, d.2.sign) := by
    simp [sourceDisplacementVertical, Nat.cast_succ, mul_add, Prod.mk_add_mk]
  have hpos (z : ℤ × ℤ) :
      (if moveBlack then moved.1.2 + z else moved.1.2) -
      (if moveBlack then moved.2.2 else moved.2.2 - z) = x + z := by
    cases moveBlack <;> simp [x] <;> abel
  have hvalue (z : ℤ × ℤ) :
      g.value (moved.1.1, if moveBlack then moved.1.2 + z else moved.1.2)
        (moved.2.1, if moveBlack then moved.2.2 else moved.2.2 - z) = J (x + z) :=
    (hpair _ _).trans (congrArg J (hpos z))
  have hrow : sourceRGSelectedAxisRow g κ s moved moveBlack d =
      s ^ 2 * ((∑ k ∈ Finset.range d.1.natAbs,
        line (sourceDisplacementHorizontal d k) (sourceDisplacementHorizontal d (k + 1))) +
      ∑ k ∈ Finset.range d.2.natAbs,
        line (sourceDisplacementVertical d k) (sourceDisplacementVertical d (k + 1))) := by
    unfold sourceRGSelectedAxisRow
    dsimp only
    simp only [hvalue, hpos, mul_add, Finset.mul_sum, hh, hvert, line, mul_assoc]
  have h := sourceSelectedLine_weighted_axis_sub_le G hc root X hX a b ha hb v hv
    u hu (!moveBlack) J κ s hκ hs
  have hrev : (if (!moveBlack) = true then u - a v else a v - u) = d := by
    cases moveBlack <;> rfl
  have hx : (if (!moveBlack) = true then b v - u else u - b v) = x := by
    cases moveBlack <;> rfl
  dsimp only at h
  rw [hrev, hx] at h
  rw [hrow, norm_sub_rev, hpair, hpair, hd]
  simpa only [line, mul_assoc, mul_left_comm (s ^ 2)] using
    mul_le_mul_of_nonneg_left h (sq_nonneg s)


/-- Start the path at the physical, uncentered site. The centered site is
also in the marked child's set. Thus this orientation uses the original
relative offsets and can be summed directly in the parent anchor. -/
theorem sourceRGSelectedAxisRow_weighted_sub_le_forward
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1))
    (X : Fin (r + 1) → Set (ℝ × ℝ)) (hX : ∀ i, Bornology.IsBounded (X i))
    (a b : {v : Fin (r + 1) // v ≠ root} → ℤ × ℤ)
    (ha : ∀ v, rgIntegerDisplacement (a v) ∈ X (renormalizedAnchorParent G hc root v))
    (hb : ∀ v, rgIntegerDisplacement (b v) ∈ X v.val)
    (v : {v : Fin (r + 1) // v ≠ root})
    (hv : renormalizedAnchorParent G hc root v = root)
    (u : ℤ × ℤ) (hu : rgIntegerDisplacement u ∈ X root)
    (l m : JetLeg) (moveBlack : Bool) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let endpoints := ((l, if moveBlack then a v else b v), (m, if moveBlack then b v else a v))
    let moved := ((l, if moveBlack then u else b v), (m, if moveBlack then b v else u))
    let d := if moveBlack then u - a v else a v - u
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) *
      (s ^ 2 * ‖g.value moved.1 moved.2 - g.value endpoints.1 endpoints.2‖) ≤
      ((∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s (a i - b i)) *
      sourceRGSelectedAxisRow g κ s endpoints moveBlack d := by
  classical
  intro endpoints moved d
  let a' := Function.update a v u
  have ha' (i : {i : Fin (r + 1) // i ≠ root}) :
      rgIntegerDisplacement (a' i) ∈ X (renormalizedAnchorParent G hc root i) := by
    by_cases hi : i = v
    · subst i
      simpa only [a', Function.update_self, hv] using hu
    · simpa only [a', Function.update_of_ne hi] using ha i
  have hav : rgIntegerDisplacement (a v) ∈ X root := by
    simpa only [hv] using ha v
  have hh := sourceRGSelectedAxisRow_weighted_sub_le g G hc root X hX a' b ha' hb
    v hv (a v) hav l m moveBlack κ s hκ hs
  dsimp only at hh
  have hprod : (∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s (a' i - b i)) =
      ∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s (a i - b i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [show a' i = a i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
  rw [hprod, show a' v = u from Function.update_self _ _ _, norm_sub_rev] at hh
  exact hh


/-- The finite child positions used in the source-anchored history weight.
The marked root also contains the location of the source. -/
@[expose] def sourceRGMarkedChildSites {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (root : Fin (r + 1)) (source : ℤ × ℤ) (i : Fin (r + 1)) :
    Set (ℝ × ℝ) :=
  {u | ∃ j, a.owner j = i ∧ rgIntegerDisplacement (z j).2 = u} ∪
    {u | i = root ∧ u = rgIntegerDisplacement source}

/-- At an actual Wick history, centering the root's end of a selected line
has the pointwise geometric majorant in the parent anchor variable. The
other line weights are evaluated at their original black/white slots. -/
theorem sourceRGSelectedAxisRow_history_weighted_sub_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (v : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let X := sourceRGMarkedChildSites a z root source
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let moveBlack := decide (a.owner (b v) ≠ v.val)
    let l := z (b v)
    let m := z (w v)
    let l' := (l.1, if moveBlack then source else l.2)
    let m' := (m.1, if moveBlack then m.2 else source)
    let d := if moveBlack then source - l.2 else m.2 - source
    P v = root →
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) *
      (s ^ 2 * ‖g.value l' m' - g.value l m‖) ≤
      ((∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s ((z (b i)).2 - (z (w i)).2)) *
      sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v (x.val v.val - x.val (P v)))
        moveBlack d := by
  classical
  intro G P z X b w moveBlack l m l' m' d hv
  let L (i : {i : Fin (r + 1) // i ≠ root}) :=
    if a.owner (b i) = i.val then (z (w i)).2 else (z (b i)).2
  let R (i : {i : Fin (r + 1) // i ≠ root}) :=
    if a.owner (b i) = i.val then (z (b i)).2 else (z (w i)).2
  have hmem (j : Fin (q + q + n)) : rgIntegerDisplacement (z j).2 ∈ X (a.owner j) :=
    Or.inl ⟨j, rfl, rfl⟩
  have hX (i : Fin (r + 1)) : Bornology.IsBounded (X i) := by
    apply ((Set.finite_range (fun j => rgIntegerDisplacement (z j).2)).union
      (Set.finite_singleton (rgIntegerDisplacement source))).isBounded.subset
    rintro t (⟨j, _, rfl⟩ | ⟨_, rfl⟩)
    · exact Or.inl (Set.mem_range_self _)
    · exact Or.inr rfl
  have hown (i : {i : Fin (r + 1) // i ≠ root}) :
      (a.owner (b i) = i.val ∧ a.owner (w i) = P i) ∨
      (a.owner (b i) = P i ∧ a.owner (w i) = i.val) :=
    jetKernelOneStep_parent_slot_owners a h root i
  have hne (i : {i : Fin (r + 1) // i ≠ root}) : P i ≠ i.val :=
    (renormalizedAnchorParent_adj G (wickSpanningTrees_isTree h.1.property).connected
      root i).ne.symm
  have hL (i : {i : Fin (r + 1) // i ≠ root}) : rgIntegerDisplacement (L i) ∈ X (P i) := by
    rcases hown i with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [L]
      rw [ite_eq_left hb]
      simpa only [hw] using hmem (w i)
    · have hn : a.owner (b i) ≠ i.val := fun he => hne i (hb.symm.trans he)
      dsimp only [L]
      rw [ite_eq_right hn]
      simpa only [hb] using hmem (b i)
  have hR (i : {i : Fin (r + 1) // i ≠ root}) : rgIntegerDisplacement (R i) ∈ X i.val := by
    rcases hown i with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [R]
      rw [ite_eq_left hb]
      simpa only [hb] using hmem (b i)
    · have hn : a.owner (b i) ≠ i.val := fun he => hne i (hb.symm.trans he)
      dsimp only [R]
      rw [ite_eq_right hn]
      simpa only [hw] using hmem (w i)
  have hs' : rgIntegerDisplacement source ∈ X root := Or.inr ⟨rfl, rfl⟩
  have hm := sourceRGSelectedAxisRow_weighted_sub_le_forward g G
    (wickSpanningTrees_isTree h.1.property).connected root X hX L R hL hR v hv
    source hs' l.1 m.1 moveBlack κ s hκ hs
  have hweights :
      (∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s (L i - R i)) =
      ∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s ((z (b i)).2 - (z (w i)).2) := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : a.owner (b i) = i.val
    · simp only [L, R, hi, ite_true, ← neg_sub ((z (b i)).2), jetKernelOneStepLineWeight_neg]
    · simp only [L, R, hi, ite_false]
  rw [sourceRGSelectedAxisRow_eq_spatialEquiv g a κ s root pivot h y x v moveBlack d]
  dsimp only at hm
  rw [hweights] at hm
  by_cases hi : a.owner (b v) = v.val
  · simpa [moveBlack, hi, L, R, l, m, l', m', d] using hm
  · simpa [moveBlack, hi, L, R, l, m, l', m', d] using hm

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
public import TiltedIsing.Impl.Reference.GMT17PrintedTopOrderedSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedTopOrderedSymbol
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

/-! # Alternating responses of the printed top children

A child can be tested by the contraction at the next vertex of (6.58).
The finite retained-slot reindexing uses the alternating law of the
response, including the same signed connected Pfaffian.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Apply a response to the words in one even degree of a finite polynomial. -/
noncomputable def TreeWords.response (P : TreeWords) (d : ℕ)
    (F : (Fin (2 * (d + 1)) → PlaneField) → ℂ) : ℂ := by
  classical
  exact (P.map fun M => if h : M.1 = d then M.2.weight * F (h ▸ M.2.field) else 0).sum

/-- The signed fast weight times the response at one ordered top selection. -/
noncomputable def topResponseSelection {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (field : PlaneSlot degree → PlaneField) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (F : (Fin (2 * (d + 1)) → PlaneField) → ℂ) : ℂ :=
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  if fast.isEmpty then 0 else
    planeExternalSign D * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast field *
      F (field ∘ e)

private theorem topResponseSelection_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (field : PlaneSlot degree → PlaneField) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (F : (Fin (2 * (d + 1)) → PlaneField) → ℂ)
    (hF : ∀ W (σ : Equiv.Perm (Fin (2 * (d + 1)))),
      F (W ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F W)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    topResponseSelection field (σ.toEmbedding.trans e) F = topResponseSelection field e F := by
  let D := selectionDatum e
  have hfast := planeInternalSlots_permute_output D σ
  have hsign := planeExternalSign_permute_output D σ
  change (planeInternalSlots (selectionDatum (σ.toEmbedding.trans e))) =
    planeInternalSlots D at hfast
  change planeExternalSign (selectionDatum (σ.toEmbedding.trans e)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeExternalSign D at hsign
  change topResponseSelection field (σ.toEmbedding.trans e) F =
    topResponseSelection field e F
  unfold topResponseSelection
  dsimp only
  rw [hfast, hsign, show field ∘ (σ.toEmbedding.trans e) = (field ∘ e) ∘ σ from rfl,
    hF]
  split_ifs
  · rfl
  · let z : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
    have hz : z * z = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [z, h]
    calc
      _ = (z * z) * (planeExternalSign D *
          planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst (planeInternalSlots D) field *
          F (field ∘ e)) := by ring
      _ = _ := by rw [hz, one_mul]

/-- In the fixed-placement test from (6.58), pp. 58–59, summing over
all ordered embeddings with inverse outgoing factorial gives the
same symbol as selecting each increasing slow subsequence once. -/
private theorem topResponseSelection_sum_increasing {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (field : PlaneSlot degree → PlaneField)
    (F : (Fin (2 * (d + 1)) → PlaneField) → ℂ)
    (hF : ∀ W (σ : Equiv.Perm (Fin (2 * (d + 1)))),
      F (W ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F W) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
        StrictMono fun i => (planeSlots degree).idxOf (e i)), topResponseSelection field e F) =
      (((2 * (d + 1)).factorial : ℂ)⁻¹) * ∑ e, topResponseSelection field e F := by
  classical
  let idx := fun b : PlaneSlot degree => (planeSlots degree).idxOf b
  have hidx : Function.Injective idx := fun b _ h => (List.idxOf_inj (planeSlots_mem b)).mp h
  let slotOrder : LinearOrder (PlaneSlot degree) := LinearOrder.lift' idx hidx
  have h := sum_embeddings_eq_factorial_sum_increasing
    (fun e => topResponseSelection field e F) (fun e σ => topResponseSelection_permute field e F hF σ)
  have hf : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [h, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem contractFastWords_sum_response {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) (d : ℕ)
    (F : (Fin (2 * (d + 1)) → PlaneField) → ℂ)
    (hF : ∀ W (σ : Equiv.Perm (Fin (2 * (d + 1)))),
      F (W ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F W) :
    let degree := fun i => (M i).1
    let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
    (contractFastWords 0 0 M).response d F =
      ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
        (∏ i, (M i).2.weight) * ∑ e, topResponseSelection field e F := by
  classical
  let degree := fun i => (M i).1
  let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
  let bound := ∑ i, (degree i + 1)
  let term (m : Fin bound) (e : Fin (2 * ((m : ℕ) + 1)) ↪ PlaneSlot degree) :
      Option (Σ d : ℕ, PlaneGroupedMonomial d) :=
    let D : PlaneWickDatum (s + 1) m.val := ⟨degree, e, fun _ => (0, 0)⟩
    let fast := planeInternalSlots D
    if fast.isEmpty then none else
      some ⟨m.val, ⟨((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
        planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast field *
          (∏ i, (M i).2.weight), field ∘ e⟩⟩
  let choices (m : Fin bound) := Finset.univ.filter
    (fun e : Fin (2 * ((m : ℕ) + 1)) ↪ PlaneSlot degree =>
      StrictMono fun i => (planeSlots degree).idxOf (e i))
  let eval (P : Σ m : ℕ, PlaneGroupedMonomial m) : ℂ :=
    if h : P.1 = d then P.2.weight * F (h ▸ P.2.field) else 0
  change (((List.finRange bound).flatMap fun m =>
    (choices m).toList.filterMap (term m)).map eval).sum = _
  rw [list_sum_map_flatMap]
  simp only [list_sum_map_filterMap, Finset.sum_map_toList, List.finRange, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]
  by_cases hd : d < bound
  · let m : Fin bound := ⟨d, hd⟩
    have hz (e : Fin bound) (hne : e ≠ m) :
        (∑ q ∈ choices e, (term e q).elim 0 eval) = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      have h : e.val ≠ d := fun h => hne (Fin.ext h)
      simp only [term]
      split_ifs <;> simp [eval, h]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m) (fun e _ => hz e)]
    have he (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
        (term m e).elim 0 eval = ((s + 1).factorial : ℂ)⁻¹ *
          (∏ i, (M i).2.weight) * topResponseSelection field e F := by
      simp only [term, topResponseSelection, m]
      split_ifs <;> simp only [Option.elim, eval, dite_eq_ite, ite_true, mul_zero]
      ring
    change (∑ e ∈ choices m, (term m e).elim 0 eval) = _
    simp only [he, ← Finset.mul_sum]
    rw [show (∑ e ∈ choices m, topResponseSelection field e F) =
        (((2 * (d + 1)).factorial : ℂ)⁻¹) * ∑ e, topResponseSelection field e F from
      topResponseSelection_sum_increasing field F hF]
    ring
  · have hl : (∑ m : Fin bound, ∑ e ∈ choices m, (term m e).elim 0 eval) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      apply Finset.sum_eq_zero
      intro e _
      have hm := m.isLt
      have hne : m.val ≠ d := by omega
      simp only [term]
      split_ifs <;> simp [eval, hne]
    rw [hl]
    have hr : (∑ e, topResponseSelection field e F) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have h := selection_fast_length e
      have he :
          (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)).length = 0 :=
        by change _ + 2 * (d + 1) = 2 * bound at h; omega
      have hempty :
          (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)).isEmpty = true :=
        by rw [List.length_eq_zero_iff.mp he]; rfl
      simp only [topResponseSelection, hempty, ite_true]
    rw [hr, mul_zero]

private theorem topResponseSelection_resolve_colors {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (site : PlaneSlot degree → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (F : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
    topResponseSelection (fun b => bareFieldAt (site b)) e F =
      ∑ color : PlaneSlot degree → Fin 4,
        let q : PlaneTopContourDatum degree d := (fun b => (site b, color b), e)
        if (planeInternalSlots D).isEmpty then 0 else
          planeExternalSign D * planeConnectedPfaffian (dressedLine 0 0)
            (planeTopContourWick q) (planeTopContourOutput q) *
              (∏ b, constantSiteVector (site b) (color b)) *
                F (fun i => planeFieldAt (site (e i), color (e i))) := by
  classical
  intro D
  let C : Leg → Leg → ℂ := dressedLine 0 0
  let ret (color : PlaneSlot degree → Fin 4) := fun i => color (e i)
  let f (c : Fin (2 * (d + 1)) → Fin 4) :=
    (∏ i, constantSiteVector (site (e i)) (c i)) *
      F (fun i => planeFieldAt (site (e i), c i))
  have hf : F (fun i => bareFieldAt (site (e i))) = ∑ c, f c := by
    unfold bareFieldAt
    rw [F.map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [F.map_smul_univ]
    rfl
  change (if (planeInternalSlots D).isEmpty then 0 else
    planeExternalSign D * planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D)
      (fun b => bareFieldAt (site b)) * F (fun i => bareFieldAt (site (e i)))) = _
  split_ifs with h
  · simp
  · rw [hf, Finset.mul_sum]
    let E : (Σ c, {color : PlaneSlot degree → Fin 4 // ret color = c}) ≃
        (PlaneSlot degree → Fin 4) := Equiv.sigmaFiberEquiv ret
    rw [← Fintype.sum_equiv E _ _ (fun _ => rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    let W : Fin (2 * (d + 1)) → Leg := fun i => (site (e i), c i)
    rw [groupedPfaffian_bareFieldAt_eq_native_colors C site e W]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (topColorCompletion e c) _ _ fun g => ?_
    let col := (topColorCompletion e c g).val
    let q : PlaneTopContourDatum degree d := (fun b => (site b, col b), e)
    have hcol : ret col = c := (topColorCompletion e c g).property
    have hD : planeTopColoredWickDatum site ⟨e, g⟩ = planeTopContourWick q := by
      change (⟨degree, e, fun b => (site b.val, g b)⟩ : PlaneWickDatum (s + 1) d) =
        ⟨degree, e, fun b => (site b.val, col b.val)⟩
      apply congrArg (fun v => (⟨degree, e, v⟩ : PlaneWickDatum (s + 1) d))
      funext b
      exact Prod.ext rfl (congrFun ((topColorCompletion e c).symm_apply_apply g) b).symm
    have hW : planeTopContourOutput q = W := funext fun i => Prod.ext rfl (congrFun hcol i)
    have hp := topColorCompletion_prod e c site g
    change (planeExternalSign D * ((∏ b : {b : PlaneSlot degree // b ∉ Set.range e},
      constantSiteVector (site b.val) (g b)) * planeConnectedPfaffian C _ W)) * f c =
      planeExternalSign D * planeConnectedPfaffian C (planeTopContourWick q) (planeTopContourOutput q) *
        (∏ b, constantSiteVector (site b) (col b)) *
        F (fun i => planeFieldAt (site (e i), ret col i))
    dsimp only at hp
    rw [hD, hW, hcol, ← hp]
    unfold f
    ring

private theorem topResponseSelection_repin {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (offset : PlaneSlot degree → Position) (t : Fin s → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (F : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (hF : ∀ (w : Fin (2 * (d + 1)) → Leg) (x : Position),
      (∏ i, fermiPhase (w i).2 x) *
        F (fun i => planeFieldAt ((w i).1 + x, (w i).2)) =
          F (fun i => planeFieldAt (w i))) :
    topResponseSelection (fun b => bareFieldAt (Fin.cases 0 t b.1 + offset b)) e F =
      topResponseSelection (fun b => bareFieldAt (planeTopRelativePositions offset (e 0) t b)) e F := by
  classical
  let site (b : PlaneSlot degree) := Fin.cases 0 t b.1 + offset b
  let root := site (e 0)
  let rel (b : PlaneSlot degree) := planeTopRelativePositions offset (e 0) t b
  unfold topResponseSelection
  dsimp only
  rw [topConnectedPfaffian_eq_rooted offset t (e 0)]
  split_ifs
  · rfl
  · let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
    let A := planeExternalSign D * planeGroupedConnectedPfaffian (dressedLine 0 0)
      Sigma.fst (planeInternalSlots D) (fun b => bareFieldAt (rel b))
    refine congrArg (fun v : ℂ => A * v) ?_
    change F (fun i => bareFieldAt (site (e i))) = F (fun i => bareFieldAt (rel (e i)))
    have hsite (b) : site b = rel b + root := by
      change site b = (site b - root) + root
      exact (sub_add_cancel _ _).symm
    simp only [bareFieldAt]
    rw [F.map_sum, F.map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [F.map_smul_univ, F.map_smul_univ]
    have hf := hF (fun i => (rel (e i), c i)) root
    have hscalar :
        (∏ i, fermiPrefactor (c i) * fermiPhase (c i) (site (e i))) =
          (∏ i, fermiPrefactor (c i) * fermiPhase (c i) (rel (e i))) *
            ∏ i, fermiPhase (c i) root := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [hsite, fermiPhase_add, mul_assoc]
    change (∏ i, fermiPrefactor (c i) * fermiPhase (c i) (site (e i))) *
        F (fun i => planeFieldAt (site (e i), c i)) = _
    rw [hscalar, mul_assoc]
    have hv : (fun i => planeFieldAt (site (e i), c i)) =
        (fun i => planeFieldAt (rel (e i) + root, c i)) := by
      funext i
      rw [hsite (e i)]
    rw [hv]
    exact congrArg (fun v : ℂ => (∏ i, fermiPrefactor (c i) *
      fermiPhase (c i) (rel (e i))) * v) hf

/-- One bare endpoint monomial anchored relative to the first endpoint. -/
noncomputable def topBareChildAt (a : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (t : Fin s → Position) (i : Fin (s + 1)) :
    Σ d : ℕ, PlaneGroupedMonomial d :=
  ⟨(endpoints i).degree, ⟨(endpoints i).activity a, fun b =>
    bareFieldAt (Fin.cases 0 t i + (endpoints i).sites b)⟩⟩

/-- The fast word list at a single top-shell endpoint placement. -/
noncomputable def topFastChildWords (a : ℝ) {s : ℕ} (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩) : TreeWords :=
  contractFastWords 0 0 (topBareChildAt a endpoints (topPlacementEquiv endpoints p))

/-- The top placed words split into the bare carry and the fast child list. -/
theorem topChild_words_eq_carry_append_fast (a w : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p =
      (if s = 0 then (endpoints 0).words a 0 else []) ++ topFastChildWords a endpoints p :=
  top_words_eq_append a w endpoints p

/-- Evaluate the fast part of a top child against an alternating multilinear
response that respects phased translations. The first retained field anchors
each response. The finite color and retained-slot sums have the same signs
and insertion factorials as in the point expansion. -/
theorem topFastChild_response_eq_rooted (a : ℝ) {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩)
    (F : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (hF : ∀ W (σ : Equiv.Perm (Fin (2 * (d + 1)))), F (W ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * F W)
    (hTranslate : ∀ (w : Fin (2 * (d + 1)) → Leg) (x : Position),
      (∏ i, fermiPhase (w i).2 x) *
        F (fun i => planeFieldAt ((w i).1 + x, (w i).2)) =
          F (fun i => planeFieldAt (w i))) :
    let t := topPlacementEquiv endpoints p
    (topFastChildWords a endpoints p).response d F =
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
          ∑ c : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
            let u : TopCanonicalPlacement d := ⟨⟨s, endpoints⟩, e, c, t⟩
            topPlacedCoefficient a u *
              F (fun i => planeFieldAt ((topContourPlacementDatum endpoints u.2).1.val i)) := by
  classical
  intro t
  let degree := fun i => (endpoints i).degree
  let offset (b : PlaneSlot degree) := (endpoints b.1).sites b.2
  have h₁ := contractFastWords_sum_response (topBareChildAt a endpoints t) d F hF
  change _ = ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
    (∏ i, (endpoints i).activity a) * ∑ e, topResponseSelection
      (fun b => bareFieldAt (Fin.cases 0 t b.1 + offset b)) e F at h₁
  rw [topFastChildWords, h₁]
  simp_rw [topResponseSelection_repin offset t _ F hTranslate, topResponseSelection_resolve_colors]
  let n : ℂ := ((2 * (d + 1)).factorial : ℂ)
  let B := ((s + 1).factorial : ℂ)⁻¹ * (∏ i, (endpoints i).activity a)
  have hB : ((s + 1).factorial : ℂ)⁻¹ * n⁻¹ * (∏ i, (endpoints i).activity a) = n⁻¹ * B := by
    unfold B
    ring
  rw [hB]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl fun color _ => ?_)
  let u : TopCanonicalPlacement d := ⟨⟨s, endpoints⟩, e, color, t⟩
  let q := (topContourPlacementWord endpoints u.2).val
  let D := planeTopContourWick q
  let G := F (fun i => planeFieldAt (planeTopContourOutput q i))
  change (n⁻¹ * B) * (if (planeInternalSlots D).isEmpty then 0 else
    planeExternalSign D * planeConnectedPfaffian (dressedLine 0 0) D
      (planeTopContourOutput q) * (∏ b, constantSiteVector (q.1 b).1 (q.1 b).2) * G) =
      topPlacedCoefficient a u * G
  rw [topPlacedCoefficient_eq_ordered, show dressedLine 0 0 = planeCovariance 0 0 by simp [dressedLine]]
  change _ = (if (planeInternalSlots D).isEmpty then 0 else
    ((s + 1).factorial : ℂ)⁻¹ * n⁻¹ * (∏ i, (endpoints i).activity a) *
      (planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D
        (planeTopContourOutput q) * ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2)) * G
  split_ifs
  · simp
  · unfold B
    ring

end TiltedIsing.Impl.Reference.GMT17Printed

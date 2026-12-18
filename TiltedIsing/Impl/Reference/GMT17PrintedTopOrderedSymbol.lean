-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeColors
public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementMass
public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import all TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOutputOrder
import Mathlib.Tactic

/-! # The ordered symbol after the outgoing determinant is expanded -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private noncomputable def orderedTopSelection {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (site : PlaneSlot degree → Position) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  if fast.isEmpty then 0 else
    planeExternalSign D * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast
      (fun b => bareFieldAt (site b)) *
      ∏ i, fieldSymbol (c i) (k i) (bareFieldAt (site (e i)))

private theorem topSelectionSymbol_eq_sum_ordered {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (site : PlaneSlot degree → Position) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    topSelectionSymbol (fun b => bareFieldAt (site b)) e c k =
      ∑ σ : Equiv.Perm (Fin (2 * (d + 1))), orderedTopSelection site (σ.toEmbedding.trans e) c k := by
  classical
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  have hfast (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
      planeInternalSlots (⟨degree, σ.toEmbedding.trans e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d) =
        planeInternalSlots D :=
    planeInternalSlots_permute_output D σ
  have hsign (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
      planeExternalSign (⟨degree, σ.toEmbedding.trans e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeExternalSign D :=
    planeExternalSign_permute_output D σ
  simp only [topSelectionSymbol, orderedTopSelection, hfast, hsign]
  change (if (planeInternalSlots D).isEmpty then 0 else _) = _
  split_ifs
  · exact Finset.sum_const_zero.symm
  · simp only [wordSymbol, Matrix.det_apply', Matrix.of_apply, Units.smul_def,
      Int.cast_smul_eq_zsmul, Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_topSelections_eq_ordered {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (site : PlaneSlot degree → Position)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (∑ e, topSelectionSymbol (fun b => bareFieldAt (site b)) e c k) =
      ((2 * (d + 1)).factorial : ℂ) * ∑ e, orderedTopSelection site e c k := by
  classical
  simp_rw [topSelectionSymbol_eq_sum_ordered site]
  rw [Finset.sum_comm]
  have he (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
      (∑ e, orderedTopSelection site (σ.toEmbedding.trans e) c k) =
        ∑ e, orderedTopSelection site e c k := by
    let E : Equiv.Perm ((Fin (2 * (d + 1))) ↪ PlaneSlot degree) := {
      toFun := fun e => σ.toEmbedding.trans e
      invFun := fun e => σ.symm.toEmbedding.trans e
      left_inv := fun e => Function.Embedding.ext fun i => by simp
      right_inv := fun e => Function.Embedding.ext fun i => by simp }
    exact Fintype.sum_equiv E _ _ fun _ => rfl
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem orderedTopSelection_eq_rooted {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (offset : PlaneSlot degree → Position) (t : Fin s → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (c : Fin (2 * (d + 1)) → Fin 4)
    (p : FreeMomenta (2 * d + 1)) :
    let k := torusConservingMomenta c p
    orderedTopSelection (fun b => Fin.cases 0 t b.1 + offset b) e c k =
      orderedTopSelection (planeTopRelativePositions offset (e 0) t) e c k := by
  intro k
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let site (b : PlaneSlot degree) := Fin.cases 0 t b.1 + offset b
  let root := site (e 0)
  simp only [orderedTopSelection]
  rw [topConnectedPfaffian_eq_rooted offset t (e 0)]
  split_ifs
  · rfl
  · congr 1
    have hshift (i : Fin (2 * (d + 1))) :
        site (e i) = root + planeTopRelativePositions offset (e 0) t (e i) := by
      simp only [site, root, planeTopRelativePositions]
      abel
    simp_rw [show ∀ i, Fin.cases 0 t (e i).1 + offset (e i) =
      root + planeTopRelativePositions offset (e 0) t (e i) from hshift]
    simp only [fieldSymbol_bareFieldAt, fermiPhase_add, positionCharacter_add]
    have hfactor (i : Fin (2 * (d + 1))) :
        fermiPrefactor (c i) *
              (fermiPhase (c i) root * fermiPhase (c i) (planeTopRelativePositions offset (e 0) t (e i))) *
            (positionCharacter (-k i) root * positionCharacter (-k i)
              (planeTopRelativePositions offset (e 0) t (e i))) =
        (fermiPhase (c i) root * positionCharacter (-k i) root) *
          (fermiPrefactor (c i) * fermiPhase (c i) (planeTopRelativePositions offset (e 0) t (e i)) *
            positionCharacter (-k i) (planeTopRelativePositions offset (e 0) t (e i))) := by ring
    simp_rw [hfactor]
    have htorus : (∏ i, fermiPhase (c i) root * positionCharacter (-k i) root) = 1 :=
      torusConserving_translationFactor c p root
    rw [Finset.prod_mul_distrib, htorus, one_mul]

private noncomputable def topColorCompletion {α : Type*} {n : ℕ}
    (e : Fin n ↪ α) (c : Fin n → Fin 4) :
    ({b : α // b ∉ Set.range e} → Fin 4) ≃
      {color : α → Fin 4 // (fun i => color (e i)) = c} := by
  classical
  let g (f : {b : α // b ∉ Set.range e} → Fin 4) (b : α) :=
    if hb : b ∈ Set.range e then c (Classical.choose hb) else f ⟨b, hb⟩
  refine {
    toFun := fun f => ⟨g f, ?_⟩
    invFun := fun f b => f.val b.val
    left_inv := ?_
    right_inv := ?_ }
  · funext i
    have hi : e i ∈ Set.range e := ⟨i, rfl⟩
    exact (dif_pos hi).trans (congrArg c (e.injective (Classical.choose_spec hi)))
  · intro f
    funext b
    exact dif_neg b.property
  · intro f
    apply Subtype.ext
    funext b
    by_cases h : b ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      exact (dif_pos (Set.mem_range_self i)).trans
        ((congrArg c (e.injective (Classical.choose_spec (Set.mem_range_self i)))).trans
          (congrFun f.property i).symm)
    · exact dif_neg h

private theorem topColorCompletion_prod {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (e : Fin n ↪ α) (c : Fin n → Fin 4) (site : α → Position)
    (f : {b : α // b ∉ Set.range e} → Fin 4) :
    let color := (topColorCompletion e c f).val
    (∏ b : {b : α // b ∉ Set.range e}, constantSiteVector (site b.val) (f b)) *
      (∏ i, constantSiteVector (site (e i)) (c i)) =
      ∏ b, constantSiteVector (site b) (color b) := by
  classical
  intro color
  let g (b : α) := constantSiteVector (site b) (color b)
  have hg (b : {b : α // b ∉ Set.range e}) :
      constantSiteVector (site b.val) (f b) = g b.val := by
    change constantSiteVector (site b.val) (f b) =
      constantSiteVector (site b.val) ((topColorCompletion e c f).val b.val)
    exact congrArg (constantSiteVector (site b.val))
      (congrFun ((topColorCompletion e c).symm_apply_apply f) b).symm
  have hext :
      (∏ i, constantSiteVector (site (e i)) (c i)) =
        ∏ b : Set.range e, g b.val := by
    let E := Equiv.ofInjective e e.injective
    apply Fintype.prod_equiv E
    intro i
    exact congrArg (constantSiteVector (site (e i)))
      (congrFun (topColorCompletion e c f).property i).symm
  rw [hext, mul_comm]
  simp_rw [hg]
  convert Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) g using 2
  congr 1
  exact congrArg (fun F : Fintype (Set.range e) => @Finset.univ _ F) (Subsingleton.elim _ _)

private theorem orderedTopSelection_eq_completeColors {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (site : PlaneSlot degree → Position) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    orderedTopSelection site e c k =
      ∑ color : PlaneSlot degree → Fin 4,
        if (fun i => color (e i)) = c then
          let q : PlaneTopContourDatum degree d := (fun b => (site b, color b), e)
          let D := planeTopContourWick q
          if (planeInternalSlots D).isEmpty then 0 else
            planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D
              (planeTopContourOutput q) *
              (∏ b, constantSiteVector (site b) (color b)) *
              ∏ i, positionCharacter (-k i) (site (e i))
        else 0 := by
  classical
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let w (i : Fin (2 * (d + 1))) := (site (e i), c i)
  let F (color : PlaneSlot degree → Fin 4) :=
    let q : PlaneTopContourDatum degree d := (fun b => (site b, color b), e)
    let X := planeTopContourWick q
    if (planeInternalSlots X).isEmpty then 0 else
      planeExternalSign X * planeConnectedPfaffian (planeCovariance 0 0) X
        (planeTopContourOutput q) *
        (∏ b, constantSiteVector (site b) (color b)) *
        ∏ i, positionCharacter (-k i) (site (e i))
  have hs : (∑ color : PlaneSlot degree → Fin 4, if (fun i => color (e i)) = c then F color else 0) =
      ∑ color : {color : PlaneSlot degree → Fin 4 // (fun i => color (e i)) = c}, F color.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _
      (fun f => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and])
      F
  rw [hs, ← Fintype.sum_equiv (topColorCompletion e c) (fun f => F (topColorCompletion e c f).val)
      (fun f => F f.val) (fun _ => rfl)]
  simp only [orderedTopSelection]
  rw [groupedPfaffian_bareFieldAt_eq_native_colors (dressedLine 0 0) site e w]
  split_ifs with h
  · exact (Finset.sum_eq_zero fun _ _ => if_pos h).symm
  · have hext :
        (∏ i, fieldSymbol (c i) (k i) (bareFieldAt (site (e i)))) =
        (∏ i, constantSiteVector (site (e i)) (c i)) *
          ∏ i, positionCharacter (-k i) (site (e i)) := by
      simp only [fieldSymbol_bareFieldAt, constantSiteVector]
      exact Finset.prod_mul_distrib
    rw [hext]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    let color := (topColorCompletion e c f).val
    let q : PlaneTopContourDatum degree d := (fun b => (site b, color b), e)
    have hD : planeTopColoredWickDatum site ⟨e, f⟩ = planeTopContourWick q := by
      change (⟨degree, e, fun b => (site b.val, f b)⟩ : PlaneWickDatum (s + 1) d) =
        ⟨degree, e, fun b => (site b.val, color b.val)⟩
      apply congrArg (fun g => (⟨degree, e, g⟩ : PlaneWickDatum (s + 1) d))
      funext b
      exact Prod.ext rfl (congrFun ((topColorCompletion e c).symm_apply_apply f) b).symm
    have hout : planeTopContourOutput q = w := funext fun i =>
      Prod.ext rfl (congrFun (topColorCompletion e c f).property i)
    change _ = F color
    change _ = if (planeInternalSlots D).isEmpty then 0 else _
    rw [ite_eq_right h]
    rw [hD, hout]
    have hp := topColorCompletion_prod e c site f
    dsimp only at hp
    change _ * ((∏ b : {b : PlaneSlot degree // b ∉ Set.range e},
        constantSiteVector (site b.val) (f b)) * _) *
      ((∏ i, constantSiteVector (site (e i)) (c i)) * _) = _
    rw [show dressedLine 0 0 = planeCovariance 0 0 by simp [dressedLine]]
    rw [← hp]
    change planeExternalSign D * (_ * planeConnectedPfaffian (planeCovariance 0 0)
      (planeTopContourWick q) w) * _ =
      planeExternalSign (planeTopContourWick q) * planeConnectedPfaffian (planeCovariance 0 0)
        (planeTopContourWick q) w * _ * _
    have hd : planeExternalSign D = planeExternalSign (planeTopContourWick q) := rfl
    rw [hd]
    ring

/-- The ordered conserving Fourier weight, with the fixed probe
colors imposed on the rooted output. -/
noncomputable def topProbeWeight {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (w : RootedTopWord d) : ℂ := by
  classical
  exact if (fun i => (w.val i).2) = c then
    ∏ i, positionCharacter (-k i) (w.val i).1 else 0

theorem topPlacedCoefficient_eq_ordered {d : ℕ} (a : ℝ) (u : TopCanonicalPlacement d) :
    let q := (topContourPlacementWord u.1.2 u.2).val
    let D := planeTopContourWick q
    topPlacedCoefficient a u =
      if (planeInternalSlots D).isEmpty then 0 else
        ((u.1.1 + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
        (∏ i, (u.1.2 i).activity a) *
        (planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D
          (planeTopContourOutput q) * ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2) := by
  intro q D
  change (topVertexMultiplicity u.1.2 : ℂ) *
    (if (planeInternalSlots D).isEmpty then 0 else
      ((u.1.1 + 1).factorial : ℂ)⁻¹ *
      ((((2 * (d + 1)).factorial : ℂ)⁻¹) *
        ∏ i, ((2 * ((u.1.2 i).degree + 1)).factorial : ℂ)⁻¹) *
      planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D
        (planeTopContourOutput q) * (∏ i, (u.1.2 i).activity a) *
        ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2) = _
  split_ifs
  · rw [mul_zero]
  · have hmul : (topVertexMultiplicity u.1.2 : ℂ) *
        (∏ i, ((2 * ((u.1.2 i).degree + 1)).factorial : ℂ)⁻¹) = 1 := by
      rw [topVertexMultiplicity, Nat.cast_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ =>
        mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _)
    linear_combination hmul * (((u.1.1 + 1).factorial : ℂ)⁻¹ *
      (((2 * (d + 1)).factorial : ℂ)⁻¹) * (∏ i, (u.1.2 i).activity a) *
      (planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D
        (planeTopContourOutput q) * ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2))

/-- On the periodic conservation surface, each whole top placement
has a finite expansion with its first retained occurrence at the
origin. The output factorial comes from the ordered exterior test. -/
theorem topPlacementFastSymbol_torus_eq_ordered (a : ℝ) {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (t : Fin s → Position)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)) :
    let degree := fun i => (endpoints i).degree
    let k := torusConservingMomenta c p
    topPlacementFastSymbol a endpoints t d c k =
      ((2 * (d + 1)).factorial : ℂ) *
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree, ∑ color : PlaneSlot degree → Fin 4,
        let u : TopCanonicalPlacement d := ⟨⟨s, endpoints⟩, e, color, t⟩
        topProbeWeight c k (topContourPlacementDatum endpoints u.2).1 * topPlacedCoefficient a u := by
  classical
  intro degree k
  let offset (b : PlaneSlot degree) := (endpoints b.1).sites b.2
  change ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
    (∏ i, (endpoints i).activity a) *
    (∑ e, topSelectionSymbol (fun b => bareFieldAt (Fin.cases 0 t b.1 + offset b)) e c k) = _
  rw [sum_topSelections_eq_ordered]
  have hroot :
      (∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
        orderedTopSelection (fun b => Fin.cases 0 t b.1 + offset b) e c k) =
        ∑ e, orderedTopSelection (planeTopRelativePositions offset (e 0) t) e c k :=
    Finset.sum_congr rfl fun e _ => orderedTopSelection_eq_rooted offset t e c p
  rw [hroot]
  let n : ℂ := ((2 * (d + 1)).factorial : ℂ)
  let B : ℂ := ((s + 1).factorial : ℂ)⁻¹ * n⁻¹ * (∏ i, (endpoints i).activity a)
  change B * (n * _) = n * _
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg (n * ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [orderedTopSelection_eq_completeColors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun color _ => ?_
  let u : TopCanonicalPlacement d := ⟨⟨s, endpoints⟩, e, color, t⟩
  let q := (topContourPlacementWord endpoints u.2).val
  let D := planeTopContourWick q
  let x := planeTopRelativePositions offset (e 0) t
  change B * (if (fun i => color (e i)) = c then
      if (planeInternalSlots D).isEmpty then 0 else
        planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D
          (planeTopContourOutput q) * (∏ b, constantSiteVector (q.1 b).1 (q.1 b).2) *
          ∏ i, positionCharacter (-k i) (x (e i))
    else 0) = topProbeWeight c k (topContourPlacementDatum endpoints u.2).1 * topPlacedCoefficient a u
  rw [topPlacedCoefficient_eq_ordered]
  change _ = (if (fun i => color (e i)) = c then
    ∏ i, positionCharacter (-k i) (x (e i)) else 0) * _
  split_ifs <;> simp only [mul_zero, zero_mul, B, n] <;> ring

end TiltedIsing.Impl.Reference.GMT17Printed

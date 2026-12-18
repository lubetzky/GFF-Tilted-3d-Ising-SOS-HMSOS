-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionAllocation
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex

import Mathlib.Tactic

/-! # Canonical fibres in a positive finite correction order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- A positive finite correction at fixed original input degrees
is the sum of the restricted canonical rows on those degrees.
The selected colour predicate is exactly the original child mask. -/
theorem vacuumPlanarSpatial_completeDegree_positive_eq_canonical
    {r m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (f : Fin (r+1) → ℕ) (hf : ∀ i, Even (f i + 2))
    (K : Fin (r+1) → Raw) (v : JetLeg × V → GeneratorSpace d) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let c (i : Fin (r+1)) (x : Fin (f i + 2) → JetLeg × V) :=
      ((f i + 2).factorial : ℂ)⁻¹ * K i (f i + 2) (fun j => (x j).1) (fun j => (x j).2.val)
    let black (a : JetLeg × V) := decide (a.1.1.val % 2 = 0)
    let restricted := fun i => vacuumPlanarSpatialRestrict V (fun _ => K i) []
    vacuumPlanarSpatial_positivePart d
      (∑ y : (i : Fin (r+1)) → Fin (f i + 2) → JetLeg × V,
        (∏ i, c i (y i)) •
        finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily (fun i => List.ofFn (y i)))
          (black ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (ix.symm ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (ix.symm ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (v ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))) =
      ∑ e : ↥(jetKernelOneStepRetainedBox f),
        ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
          ∑ k : JetKernelOneStepColorFiber f e.val S,
            let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S k
            (a.external.factorial : ℂ)⁻¹ •
              (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
                sourceRGRawColorContraction g (r+1) a restricted a.external α (Subtype.val ∘ x) •
                  ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  classical
  intro C c black restricted
  rw [vacuumPlanarSpatial_completeDegree_eq_colorSelections C (fun i => f i+2) hf c ix.symm ix.symm v]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  let F (k : (i : Fin (r+1)) → Fin (f i + 2) → Bool) :=
    ∑ y : (i : Fin (r+1)) → Fin (f i + 2) → JetLeg × V,
      let coord := fun j => y ((jetKernelOneStepInputEnum (fun i => f i+2)).symm j).1
                             ((jetKernelOneStepInputEnum (fun i => f i+2)).symm j).2
      let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (k i j))
      if (fun i j => black (y i j)) = k then
        if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
          if 2 ≤ firstTreeRoleCount role .external then
            (∏ i, c i (y i)) • finiteVolumeBBFChoicePolynomial C
              (jetKernelOneStepInputFamily (fun i => f i+2)) role h
              (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord)
          else 0
        else 0
      else 0
  calc
    _ = ∑ k, F k := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro y _
      let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (k i j))
      dsimp only [F, black]
      by_cases hy : (fun i j => decide ((y i j).1.1.val % 2 = 0)) = k
      · simp only [hy, ite_true]
        by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
        · simp only [role, dite_eq_left hb, map_smul,
            vacuumPlanarSpatial_positivePart_choicePolynomial C _ _ hf S k _ _ _ hb]
          split_ifs <;> simp
        · simp only [role, dite_eq_right hb, map_zero]
      · simp only [hy, ite_false, map_zero]
    _ = _ := ?_
  have hfinite :
      (∑ k, F k) = ∑ k : JetKernelOneStepColorFiber f e.val S, F k.val := by
    let valid (k : (i : Fin (r+1)) → Fin (f i + 2) → Bool) :=
      let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (k i j))
      firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack ∧
        2 ≤ firstTreeRoleCount role .external ∧ ∀ i, Even (f i+2)
    calc
      _ = ∑ k ∈ Finset.univ.filter valid, F k := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : valid k
        · rw [ite_eq_left hk]
        · rw [ite_eq_right hk]
          apply Finset.sum_eq_zero
          intro y _
          by_cases hy : (fun i j => black (y i j)) = k
          · simp only [hy, ite_true]
            split_ifs with hb hp
            · exact (hk ⟨hb,hp,hf⟩).elim
            · rfl
            · rfl
          · simp only [hy, ite_false]
      _ = _ := Finset.sum_subtype (p := valid) _ (fun k => by simp) F
  rw [hfinite]
  apply Finset.sum_congr rfl
  intro k _
  let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S k
  rw [← vacuumPlanarSpatial_correctionSection_colorPolynomial a g V K ix v]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let α (i : Fin (r+1)) (j : Fin (f i+2)) := (y i j).1
  have hm (i : Fin (r+1)) :
      a.mask i (fun j => α i (Fin.cast (a.length i) j)) ↔
        (fun j => black (y i j)) = k.val i := by
    refine (a.mask_original i (α i)).trans ?_
    change (∀ j, ((α i j).1.val % 2 = 0 ↔ k.val i j = true)) ↔ _
    constructor
    · intro h
      funext j
      exact Bool.eq_iff_iff.mpr (by simpa only [black, α, decide_eq_true_eq] using h j)
    · intro h j
      have hj := Bool.eq_iff_iff.mp (congrFun h j)
      simpa only [black, α, decide_eq_true_eq] using hj
  let role := jetKernelOneStepInputRole S (fun i j =>
    jetKernelOneStepColorRepresentative (k.val i j))
  have hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack := a.balanced
  have hp : 2 ≤ firstTreeRoleCount role .external := a.nonconstant
  let coord := fun j => y ((jetKernelOneStepInputEnum (fun i => f i+2)).symm j).1
                         ((jetKernelOneStepInputEnum (fun i => f i+2)).symm j).2
  let P := finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i+2))
    role hb (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord)
  let M (i : Fin (r+1)) := sourceRGRawMaskedInput a.family a.mask K i
    (fun j => (y i (Fin.cast (a.length i) j)).1)
    (fun j => (y i (Fin.cast (a.length i) j)).2.val)
  change (if (fun i j => black (y i j)) = k.val then
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      if 2 ≤ firstTreeRoleCount role .external then (∏ i, c i (y i)) • P else 0
    else 0
    else 0) = (∏ i, ((a.family.words i).length.factorial : ℂ))⁻¹ • (∏ i, M i) • P
  by_cases hy : (fun i j => black (y i j)) = k.val
  · have hmask (i : Fin (r+1)) :
        a.mask i (fun j => (y i (Fin.cast (a.length i) j)).1) := (hm i).mpr (congrFun hy i)
    have castInput (i : Fin (r+1)) {n N : ℕ} (hn : n = N)
        (lab : Fin N → JetLeg) (pos : Fin N → Pt) :
        K i n (fun j => lab (Fin.cast hn j)) (fun j => pos (Fin.cast hn j)) = K i N lab pos := by
      subst n
      rfl
    have hprod :
        (∏ i, M i) = ∏ i, K i (f i+2) (fun j => (y i j).1) (fun j => (y i j).2.val) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (ite_eq_left (hmask i)).trans
        (castInput i (a.length i) (fun j => (y i j).1) (fun j => (y i j).2.val))
    have hfac :
        (∏ i, ((a.family.words i).length.factorial : ℂ)) =
          ∏ i, ((f i+2).factorial : ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun n : ℕ => (n.factorial : ℂ)) (a.length i)
    rw [ite_eq_left hy, dite_eq_left hb, ite_eq_left hp, hfac, hprod, smul_smul]
    simp only [c, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  · obtain ⟨i, hi⟩ : ∃ i, (fun j => black (y i j)) ≠ k.val i := by
      by_contra! h
      exact hy (funext h)
    have hmask : ¬ a.mask i (fun j => (y i (Fin.cast (a.length i) j)).1) :=
      fun h => hi ((hm i).mp h)
    have hprod : (∏ j, M j) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hmask)
    simp only [ite_eq_right hy, hprod, zero_smul, smul_zero]

end TiltedIsing.Impl.RG.Packet3


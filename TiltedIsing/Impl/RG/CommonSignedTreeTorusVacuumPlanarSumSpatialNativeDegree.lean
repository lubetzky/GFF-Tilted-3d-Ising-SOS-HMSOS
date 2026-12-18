-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeOccurrences
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumColors
import Mathlib.Tactic

/-! # Native vacuum data at fixed input degrees -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The vacuum datum determined by the original complete degrees and
their balanced colour assignment. -/
@[expose] noncomputable def vacuumPlanarSpatial_nativeColorDatum {r : ℕ}
    (f : Fin (r+1) → ℕ) (hf : ∀ i, Even (f i+2))
    (k : VacuumPlanarSpatialVacuumColors (fun i => f i+2)) :
    SourceRGVacuumColorDatum (r+1) :=
  (vacuumPlanarSpatialVacuumDatumEquiv r).symm ⟨⟨f,hf⟩,k⟩

/-- At fixed complete degrees, the section scalar of the actual
BBF polynomial sums the actual native vacuum data and all of their
occurrence assignments once. The field factorial is part of the
canonical datum normalization. -/
theorem vacuumPlanarSpatial_nativeCompleteDegree_eq_occurrences
    {r m j : ℕ} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (f : Fin (r+1) → ℕ) (hf : ∀ i, Even (f i+2))
    (K : Fin (r+1) → Raw) (v : JetLeg × V → GeneratorSpace j) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun a b =>
      g.value ((ix a).1,(ix a).2.val) ((ix b).1,(ix b).2.val)
    let c (i : Fin (r+1)) (x : Fin (f i+2) → JetLeg × V) :=
      ((f i+2).factorial : ℂ)⁻¹ * K i (f i+2) (fun k => (x k).1) (fun k => (x k).2.val)
    let black (x : JetLeg × V) := decide (x.1.1.val % 2 = 0)
    grassmannScalarPart j
      (∑ y : (i : Fin (r+1)) → Fin (f i+2) → JetLeg × V,
        (∏ i, c i (y i)) •
        finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily (fun i => List.ofFn (y i)))
          (black ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (ix.symm ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (ix.symm ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (v ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))) =
      ∑ k : VacuumPlanarSpatialVacuumColors (fun i => f i+2),
        let d := vacuumPlanarSpatial_nativeColorDatum f hf k
        let role := jetKernelOneStepInputRole d.selection
          (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
        let q := firstTreeRoleCount role .fastBlack
        (jetKernelOneStepDatumNormalization d.family) *
        ∑ z₀ : Fin (q+q) → JetLeg × V,
          let z : BulkVacuumOccurrences d := fun l => ((z₀ l).1,(z₀ l).2.val)
          let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
            (fun i => (Fin.cast d.vacuum i).elim0)
          jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask K) occ *
            gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
              (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial _) := by
  classical
  intro C c black
  have hcolors := vacuumPlanarSpatial_completeDegree_scalar_eq_vacuumColors C (fun i => f i+2) hf c
    ix.symm ix.symm v
  simp only [Function.comp_def] at hcolors ⊢
  rw [hcolors]
  apply Finset.sum_congr rfl
  intro k _
  let d := vacuumPlanarSpatial_nativeColorDatum f hf k
  let role := jetKernelOneStepInputRole d.selection
    (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
  let Y := (i : Fin (r+1)) → Fin (f i+2) → JetLeg × V
  let slot := jetKernelOneStepInputEnum (fun i => f i+2)
  let es (y : Y) :=
    let coord := fun l => y (slot.symm l).1 (slot.symm l).2
    grassmannScalarPart j (finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i+2))
      role d.balanced (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord))
  let M (y : Y) (i : Fin (r+1)) :=
    sourceRGRawMaskedInput d.family d.mask K i
      (fun l => (y i (Fin.cast (d.length i) l)).1)
      (fun l => (y i (Fin.cast (d.length i) l)).2.val)
  have hfac : jetKernelOneStepDatumNormalization d.family =
      (∏ i, (((f i+2).factorial : ℕ) : ℂ))⁻¹ := by
    unfold jetKernelOneStepDatumNormalization
    have hnum : ((firstTreeRoleCount role .external).factorial : ℂ) = 1 :=
      (congrArg (fun n : ℕ => (n.factorial : ℂ)) d.vacuum).trans Nat.cast_one
    change ((firstTreeRoleCount role .external).factorial : ℂ) / (∏ i, ↑(d.family.words i).length.factorial) = _
    rw [hnum, one_div]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun n : ℕ => (n.factorial : ℂ)) (d.length i)
  calc
    _ = jetKernelOneStepDatumNormalization d.family * (∑ y : Y, (∏ i, M y i) * es y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      have hm (i : Fin (r+1)) :
          d.mask i (fun l => (y i (Fin.cast (d.length i) l)).1) ↔
            (fun l => black (y i l)) = k.val i := by
        have hlen : (d.family.words i).length = f i+2 := d.length i
        change (∀ l : Fin (d.family.words i).length,
          (y i (Fin.cast hlen l)).1.1.val % 2 = 0 ↔ k.val i (Fin.cast hlen l) = true) ↔ _
        constructor
        · intro h
          funext l
          have h' := h (Fin.cast hlen.symm l)
          have hl : (Fin.cast hlen (Fin.cast hlen.symm l)) = l := Fin.ext rfl
          rw [hl] at h'
          exact Bool.eq_iff_iff.mpr (by simpa only [black, decide_eq_true_eq] using h')
        · intro h l
          have hh := Bool.eq_iff_iff.mp (congrFun h (Fin.cast hlen l))
          simpa only [black, decide_eq_true_eq] using hh
      by_cases hy : (fun i l => black (y i l)) = k.val
      · have hmask (i : Fin (r+1)) :
            d.mask i (fun l => (y i (Fin.cast (d.length i) l)).1) := (hm i).mpr (congrFun hy i)
        have castRaw (i : Fin (r+1)) {n N : ℕ} (h : n=N) (lab : Fin N → JetLeg) (pos : Fin N → Pt) :
            K i n (fun l => lab (Fin.cast h l)) (fun l => pos (Fin.cast h l)) = K i N lab pos := by
          subst n
          rfl
        have hprod : (∏ i, M y i) = ∏ i, K i (f i+2)
            (fun l => (y i l).1) (fun l => (y i l).2.val) := by
          apply Finset.prod_congr rfl
          intro i _
          have hlen : (d.family.words i).length = f i+2 := d.length i
          exact (ite_eq_left (hmask i)).trans (castRaw i hlen
            (fun l => (y i l).1) (fun l => (y i l).2.val))
        change (if (fun i l => black (y i l)) = k.val then (∏ i, c i (y i)) * es y else 0) = _
        rw [ite_eq_left hy, hfac, hprod]
        dsimp only [c]
        rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_assoc]
      · obtain ⟨i, hi⟩ : ∃ i, (fun l => black (y i l)) ≠ k.val i := by
          by_contra! h
          exact hy (funext h)
        have hn : (∏ i, M y i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
          (ite_eq_right (fun h => hi ((hm i).mp h)))
        change (if (fun i l => black (y i l)) = k.val then (∏ i, c i (y i)) * es y else 0) = _
        rw [ite_eq_right hy, hn, zero_mul, mul_zero]
    _ = _ := congrArg (fun a : ℂ => jetKernelOneStepDatumNormalization d.family * a)
      (vacuumPlanarSpatial_nativeDatum_choiceSum_eq_occurrences d g V ix v
        (sourceRGRawMaskedInput d.family d.mask K))

end TiltedIsing.Impl.RG.Packet3


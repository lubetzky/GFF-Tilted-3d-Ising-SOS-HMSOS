-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeCutoffSum
import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite plane vertices with ordered child histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- A finite coefficient sum with its occurrence addresses. The address
type can depend on the readout's word, degree, colour and sites. -/
structure PhysicalT3PlaneRows where
  Index : Type
  finite : Fintype Index
  amplitude : Index → ℂ

/-- The finite sum of the amplitudes on the original addresses. -/
@[expose] noncomputable def PhysicalT3PlaneRows.total (R : PhysicalT3PlaneRows) : ℂ :=
  ∑ h ∈ @Finset.univ R.Index R.finite, R.amplitude h

/-- A family of addresses at each ordered raw coefficient. -/
abbrev PhysicalT3PlaneCoefficientRows :=
  SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → PhysicalT3PlaneRows

/-- The output and internal slots of a production address, in their
original occurrence order. In particular the assignment is on the plane. -/
@[expose] noncomputable def physicalT3PlaneOccurrences {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin s) (q + q + n)} {word : SourceWord}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (α : Fin n → JetLeg) (x : Fin n → Pt) (v : PhysicalT3ProductionVertex a word S) :
    Fin (q + q + n) → JetLeg × Pt :=
  jetKernelOneStepOccurrences v.2.2.1.val (α ∘ v.2.1) (x ∘ v.2.1)

/-- The full plane word of a child, retaining every original slot,
including the slots used in a residual entry. -/
@[expose] noncomputable def physicalT3PlaneChildWord {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin s) (q + q + n)} {word : SourceWord}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (α : Fin n → JetLeg) (x : Fin n → Pt) (v : PhysicalT3ProductionVertex a word S)
    (i : Fin s) : Fin (a.words i).length → JetLeg × Pt :=
  physicalT3PlaneOccurrences α x v ∘ (a.words i).get

/-- The signed multiplier on a native vertex, excluding its child
coefficients. The native channel includes the deletion, Wick and Gram
factors and uses the original internal assignments. -/
@[expose] noncomputable def physicalT3PlaneVertexFactor {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)} {word : SourceWord}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (v : PhysicalT3ProductionVertex a word S) : ℂ :=
  physicalT3CutoffVertexFactor word v.1 v.2.1 * jetKernelOneStepDatumNormalization a *
    renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g v.2.2.1.val)
      v.2.2.2.1.val v.2.2.2.2.val

/-- The masked child fibre at its allotted subword and full plane tuple.
A failed native mask contributes zero copies of its child row. -/
@[expose] noncomputable def physicalT3PlaneVertexChild {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)} {word : SourceWord}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (R : Fin (s + 1) → PhysicalT3PlaneCoefficientRows)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : PhysicalT3ProductionVertex a word S) (i : Fin (s + 1)) : PhysicalT3PlaneRows :=
  let y := physicalT3PlaneChildWord α x v i
  if mask i (Prod.fst ∘ y) then
    R i (subword word v.1 i) (a.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)
  else ⟨PEmpty, inferInstance, PEmpty.elim⟩

/-- A single native vertex with an ordered choice of one history in each
of its children. Each child is evaluated on its own absolute positions. -/
@[expose] noncomputable def physicalT3PlaneVertexRows {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Pt))
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (R : Fin (s + 1) → PhysicalT3PlaneCoefficientRows)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : PhysicalT3PlaneRows :=
  let child (v : PhysicalT3ProductionVertex a word S) (i : Fin (s+1)) :=
    physicalT3PlaneVertexChild mask R α x v i
  letI (v : PhysicalT3ProductionVertex a word S) (i : Fin (s+1)) :
      Fintype (child v i).Index := (child v i).finite
  ⟨Σ v : PhysicalT3ProductionVertex a word S, (i : Fin (s+1)) → (child v i).Index,
    inferInstance, fun h => physicalT3PlaneVertexFactor g h.1 *
      ∏ i, (child h.1 i).amplitude (h.2 i)⟩

/-- The finite native evaluator first allocates the source word, then
uses the finite multilinear map and output alternation. Slot-dependent
inputs permit the first-child pin at an empty scalar word. -/
@[expose] noncomputable def physicalT3PlaneFiniteVertex {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Pt))
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Fin (s + 1) → SourceWord → Raw)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  ((s+1).factorial : ℂ)⁻¹ * ((word.length.factorial : ℂ)⁻¹ *
    ∑ f : Fin word.length → Fin (s+1),
      (∏ i, ((subword word f i).length.factorial : ℂ)) *
        jetKernelOneStepAlternating (fun b y =>
          jetKernelOneStepDatumNormalization a * jetKernelOneStepFiniteContraction a g S
            (sourceRGRawMaskedInput a mask (fun i => U i (subword word f i))) b y) α x)

/-- For identical kernel families in all slots this is the native
finite contraction. -/
theorem physicalT3PlaneFiniteVertex_const {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Pt))
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Raw)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3PlaneFiniteVertex a word S mask g (fun _ => U) α x =
      physicalT3FiniteNativeContraction a word S mask g U α x := rfl

private theorem physicalT3PlaneFiniteVertex_eq_productionSum {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Pt))
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Fin (s + 1) → SourceWord → Raw)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3PlaneFiniteVertex a word S mask g U α x =
      ∑ v : PhysicalT3ProductionVertex a word S, physicalT3PlaneVertexFactor g v *
        ∏ i, let y := physicalT3PlaneChildWord α x v i
             sourceRGRawMaskedInput a mask (fun j => U j (subword word v.1 j))
               i (Prod.fst ∘ y) (Prod.snd ∘ y) := by
  have hC (C : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a C =
        ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a C h.1.val h.2.val := by
    rw [renormalizedVertexCumulant_eq_bbf a heven, Fintype.sum_sigma]
    refine (Finset.sum_coe_sort _ _).symm.trans ?_
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_coe_sort _ _).symm
  unfold physicalT3PlaneFiniteVertex jetKernelOneStepAlternating
  simp only [jetKernelOneStepFiniteContraction_apply, hC, PhysicalT3ProductionVertex,
    Fintype.sum_prod_type, physicalT3PlaneVertexFactor, physicalT3PlaneChildWord,
    physicalT3PlaneOccurrences, jetKernelOneStepInputProduct]
  simp_rw [← Finset.sum_coe_sort S, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro h _
  unfold physicalT3CutoffVertexFactor
  rw [mul_inv_rev]
  let A : ℂ := ((s+1).factorial : ℂ)⁻¹
  let B : ℂ := (word.length.factorial : ℂ)⁻¹
  let C : ℂ := ∏ i, ((subword word f i).length.factorial : ℂ)
  let D : ℂ := (n.factorial : ℂ)⁻¹
  let E : ℂ := (Equiv.Perm.sign π : ℂ)
  let N := jetKernelOneStepDatumNormalization a
  let Y := jetKernelOneStepOccurrences z.val (α ∘ π) (x ∘ π)
  let P := jetKernelOneStepInputProduct a
    (sourceRGRawMaskedInput a mask (fun i => U i (subword word f i))) Y
  let H := renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z.val)
    h.1.val h.2.val
  change A * (B * (C * (D * (E * (N * (P * H)))))) = (B * A * C * (D * E)) * N * H * P
  ring

/-- For every vertex, summing its ordered child choices yields the
independently truncated native contraction. The vertex's native weight
appears once. No positions or histories are identified by their values. -/
theorem physicalT3PlaneVertexRows_total_of_childTotals {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Pt))
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Fin (s + 1) → SourceWord → Raw)
    (R : Fin (s + 1) → PhysicalT3PlaneCoefficientRows)
    (hR : ∀ i w d b y, (R i w d b y).total = U i w d b y)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    (physicalT3PlaneVertexRows a word S mask g R α x).total =
      physicalT3PlaneFiniteVertex a word S mask g U α x := by
  rw [physicalT3PlaneFiniteVertex_eq_productionSum a heven]
  let child (v : PhysicalT3ProductionVertex a word S) (i : Fin (s+1)) :=
    physicalT3PlaneVertexChild mask R α x v i
  letI (v : PhysicalT3ProductionVertex a word S) (i : Fin (s+1)) :
      Fintype (child v i).Index := (child v i).finite
  change (∑ h : Σ v : PhysicalT3ProductionVertex a word S, (i : Fin (s+1)) → (child v i).Index,
      physicalT3PlaneVertexFactor g h.1 * ∏ i, (child h.1 i).amplitude (h.2 i)) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  change (∑ h : (i : Fin (s + 1)) → (child v i).Index,
    physicalT3PlaneVertexFactor g v * ∏ i, (child v i).amplitude (h i)) = _
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  let y := physicalT3PlaneChildWord α x v i
  change (physicalT3PlaneVertexChild mask R α x v i).total =
    sourceRGRawMaskedInput a mask (fun j => U j (subword word v.1 j))
      i (Prod.fst ∘ y) (Prod.snd ∘ y)
  by_cases hm : mask i (Prod.fst ∘ y)
  · rw [show physicalT3PlaneVertexChild mask R α x v i =
        R i (subword word v.1 i) (a.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y) by
          exact if_pos hm, hR]
    exact (if_pos hm).symm
  · rw [show physicalT3PlaneVertexChild mask R α x v i =
        ⟨PEmpty, inferInstance, PEmpty.elim⟩ by exact if_neg hm]
    rw [sourceRGRawMaskedInput, if_neg hm]
    exact Finset.sum_of_isEmpty _

end TiltedIsing.Impl.RG.Packet3

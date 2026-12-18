-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneVertex
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-! # Coefficient extraction on the labelled native UV carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Multiplicity of each tag in the ordered child assignment. The
compensator occupies `none` and each ordinary primitive has its own tag. -/
@[expose] noncomputable def physicalT3ChildTagCount {ι : Type*} [DecidableEq ι] {m : ℕ}
    (tag : Fin m → Option ι) : Option ι →₀ ℕ :=
  ∑ i, Finsupp.single (tag i) 1

/-- The tag multiplicity counts the native child slots carrying that
label, including repeated copies of an ordinary primitive. -/
theorem physicalT3_childTagCount_apply {ι : Type*} [DecidableEq ι] {m : ℕ}
    (tag : Fin m → Option ι) (b : Option ι) :
    physicalT3ChildTagCount tag b = (Finset.univ.filter (fun i => tag i = b)).card := by
  rw [physicalT3ChildTagCount, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply

/-- The number of pairs of a labelled four-output datum is fixed by the
degrees of all its ordinary children and the number of compensators.
The residual pair count uses the actual selected tree length. -/
theorem physicalT3_taggedNativeQuartic_pairs_of_degrees
    {ι : Type*} [DecidableEq ι] {s : ℕ} (d : JetKernelOneStepColorDatum (s+1))
    (tag : Fin (s+1) → Option ι) (halfDegree : ι → ℕ)
    (hdeg : ∀ i, (d.family.words i).length = 2 * (tag i).elim 1 halfDegree)
    (h4 : d.external = 4)
    (hist : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    let n := ((Finset.univ : Finset (Fin (s+1))).filter (fun i => tag i = none)).card
    let ordinary := ∑ i, (tag i).elim 0 halfDegree
    d.pairs + 2 = n + ordinary ∧ d.pairs - hist.1.val.toList.length = n + ordinary - (s+2) := by
  intro n ordinary
  have hlen (i : Fin (s+1)) : d.degree i + 2 =
      2 * ((if tag i = none then 1 else 0) + (tag i).elim 0 halfDegree) := by
    rw [← d.length i, hdeg]
    cases tag i <;> simp
  have h := d.total_degree
  simp_rw [hlen] at h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.card_filter, h4] at h
  change 2 * (n + ordinary) = d.pairs + d.pairs + 4 at h
  have htree : hist.1.val.toList.length = s := by
    simpa using wickSpanningTrees_card hist.1.property
  omega

/-- Keep every native ordered production address and choose one primitive
tag for each child. The receiving factor tests the original ordered output
slots. The native multiplier retains its Wick sign, selected tree, full
residual determinant and all factorials. -/
@[expose] noncomputable def physicalT3TaggedNativeVertex {ι : Type*}
    [Fintype ι] [DecidableEq ι] {s q d : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + d)) (word : SourceWord)
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Option ι → SourceWord → Raw)
    (out : Fin d → JetLeg × Pt) (test : Fin d → JetLeg × Pt → ℂ) : MvPolynomial (Option ι) ℂ := by
  classical
  exact ∑ v : PhysicalT3ProductionVertex a word S, ∑ tag : Fin (s+1) → Option ι,
    MvPolynomial.monomial (physicalT3ChildTagCount tag)
      (((∏ l, test l (out l)) * physicalT3PlaneVertexFactor g v) *
        ∏ i, let y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) v i
          sourceRGRawMaskedInput a mask (fun j => U (tag j) (subword word v.1 j))
            i (Prod.fst ∘ y) (Prod.snd ∘ y))

private theorem childTagMonomial_eval {ι : Type*} [DecidableEq ι] {m : ℕ}
    (tag : Fin m → Option ι) (t : Option ι → ℂ) (c : ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (physicalT3ChildTagCount tag) c) =
      c * ∏ i, t (tag i) := by
  classical
  rw [MvPolynomial.eval_monomial, physicalT3ChildTagCount, ← Finsupp.prod_finsetSum_index]
  · simp [Finsupp.prod_single_index]
  · simp
  · intro i k l
    exact pow_add (t i) k l

/-- The generating polynomial evaluates to the actual finite native
contraction with the tag-weighted input. Tags are assigned before the
child mask or the alternating receiving sum is collected. -/
theorem physicalT3_taggedNativeVertex_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s q d : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + d))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Option ι → SourceWord → Raw)
    (out : Fin d → JetLeg × Pt) (test : Fin d → JetLeg × Pt → ℂ) (t : Option ι → ℂ) :
    MvPolynomial.eval t (physicalT3TaggedNativeVertex a word S mask g U out test) =
      (∏ l, test l (out l)) * physicalT3FiniteNativeContraction a word S mask g
        (fun w k α x => ∑ tag, t tag * U tag w k α x)
        (Prod.fst ∘ out) (Prod.snd ∘ out) := by
  classical
  rw [physicalT3FiniteNativeContraction_eq_productionSum a heven, Finset.mul_sum]
  simp only [physicalT3TaggedNativeVertex, map_sum, childTagMonomial_eval]
  apply Finset.sum_congr rfl
  intro v _
  let y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) v
  let child (tag : Option ι) (i : Fin (s+1)) :=
    sourceRGRawMaskedInput a mask (fun j => U tag (subword word v.1 j))
      i (Prod.fst ∘ y i) (Prod.snd ∘ y i)
  have hchild (i : Fin (s+1)) :
      sourceRGRawMaskedInput a mask
        (fun j k α x => ∑ tag, t tag * U tag (subword word v.1 j) k α x)
        i (Prod.fst ∘ y i) (Prod.snd ∘ y i) = ∑ tag, t tag * child tag i := by
    by_cases h : mask i (Prod.fst ∘ y i) <;> simp [child, sourceRGRawMaskedInput, h]
  have hvertex : physicalT3ProductionVertexWeight mask g
      (fun w k α x => ∑ tag, t tag * U tag w k α x) (Prod.fst ∘ out) (Prod.snd ∘ out) v =
      physicalT3PlaneVertexFactor g v * ∏ i, ∑ tag, t tag * child tag i := by
    rw [← Finset.prod_congr rfl (fun i _ => hchild i)]
    unfold physicalT3ProductionVertexWeight physicalT3PlaneVertexFactor jetKernelOneStepInputProduct
    simp only [y, physicalT3PlaneChildWord, physicalT3PlaneOccurrences, Function.comp_def]
    ring
  rw [hvertex, ← mul_assoc, Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tag _
  change (((∏ l, test l (out l)) * physicalT3PlaneVertexFactor g v) *
      ∏ i, child (tag i) i) * (∏ i, t (tag i)) = _
  rw [Finset.prod_mul_distrib]
  ring

/-- The coefficient of a prescribed ordinary/compensator monomial is
the signed sum over exactly its labelled assignments. Repeated tags stay
on their ordered slots, and the native factorials remain in each row. -/
theorem physicalT3_taggedNativeVertex_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s q d : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + d))
    (word : SourceWord) (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Option ι → SourceWord → Raw)
    (out : Fin d → JetLeg × Pt) (test : Fin d → JetLeg × Pt → ℂ) (ν : Option ι →₀ ℕ) :
    (physicalT3TaggedNativeVertex a word S mask g U out test).coeff ν =
      ∑ v : PhysicalT3ProductionVertex a word S, ∑ tag : Fin (s+1) → Option ι,
        if physicalT3ChildTagCount tag = ν then
          (((∏ l, test l (out l)) * physicalT3PlaneVertexFactor g v) *
            ∏ i, let y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) v i
              sourceRGRawMaskedInput a mask (fun j => U (tag j) (subword word v.1 j))
                i (Prod.fst ∘ y) (Prod.snd ∘ y))
        else 0 := by
  classical
  simp [physicalT3TaggedNativeVertex, MvPolynomial.coeff_monomial]

end TiltedIsing.Impl.RG.Packet3


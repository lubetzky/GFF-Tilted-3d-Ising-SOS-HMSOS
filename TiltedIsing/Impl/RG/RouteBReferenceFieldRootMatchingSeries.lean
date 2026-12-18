-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingExchange
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingOrderedMass
import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingChildSectors
import Mathlib.Tactic.Ring
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement

/-! # Fixed-matching series for a tested lattice branching datum -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3

/-- Exchange the absolute history series with the finite owner,
retained-permutation and matching sums of one branching datum. The
surviving terms are the actual tested lattice placements, with the
source-allocation and exterior factorials outside each spatial sum. -/
theorem packet9RouteB_allocatedFieldFourier_eq_matchingSeries
    {p₀ : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p₀)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p₀ U)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hLine : ∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖))
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3), Summable (correctionSectorRow U c κ ρ s)) :
    let A : GaussianOccurrenceFamily (Fin (r+1)) (d.pairs+d.pairs+d.external) := d.family
    let I := (Fin d.external → JetMultiIndex) × RGAnchoredPositionTuple (d.external+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots d.external m d.nonconstant).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin d.external) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let raw (v : Σ i : I, RouteBAllocatedFieldHistory d (e i)) :=
      routeBAllocatedFieldHistoryRow G d U (e v.1) (a v.1) (Y v.1 ∘ Sum.inl) v.2 * test v.1
    Summable (fun v => ‖raw v‖) →
    (∑' v, raw v) = ∑ owner : Fin m → Fin (r+1), ∑ π : Equiv.Perm (Fin d.external),
      let C := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (∏ j, (((item5AllocationSlots owner j).length).factorial : ℂ)) *
        (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
          (jetKernelOneStepDatumNormalization A * A.wickSign))
      C * ∑ σ : Equiv.Perm (Fin d.pairs),
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
          ∑' x : I × (Fin (d.pairs+d.pairs) → JetLeg × Pt),
            let w := routeBOrderedFieldOccurrenceEquiv (q := d.pairs) d.nonconstant α col π x
            routeBFieldMatchingTestedRow G U A d.mask owner σ (α ∘ π) (u ∘ π) η w.val.1 w.val.2
        else 0 := by
  classical
  intro A I Y e a test raw hRaw
  let P := (Fin m → Fin (r+1)) × Equiv.Perm (Fin d.external)
  let X := I × (Fin (d.pairs+d.pairs) → JetLeg × Pt)
  let E : P × X ≃ Σ v : I, (Fin (e v).length → Fin (r+1)) ×
      (Equiv.Perm (Fin d.external) × (Fin (d.pairs+d.pairs) → JetLeg × Pt)) :=
    { toFun := fun ((owner,π),(v,z)) => ⟨v,owner ∘ Fin.cast List.length_ofFn,π,z⟩
      invFun := fun ⟨v,owner,π,z⟩ => ((owner ∘ Fin.cast List.length_ofFn.symm,π),(v,z))
      left_inv := by rintro ⟨⟨owner,π⟩,v,z⟩; simp [Function.comp_def]
      right_inv := by rintro ⟨v,owner,π,z⟩; simp [Function.comp_def] }
  let C (owner : Fin m → Fin (r+1)) (π : Equiv.Perm (Fin d.external)) :=
    (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (∏ j, (((item5AllocationSlots owner j).length).factorial : ℂ)) *
      (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
        (jetKernelOneStepDatumNormalization A * A.wickSign))
  let row (v : P) (σ : Equiv.Perm (Fin d.pairs)) (x : X) :=
    let w := routeBOrderedFieldOccurrenceEquiv (q := d.pairs) d.nonconstant α col v.2 x
    if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
      routeBFieldMatchingTestedRow G U A d.mask v.1 σ (α ∘ v.2) (u ∘ v.2) η w.val.1 w.val.2
    else 0
  have hRow (v : P) (σ : Equiv.Perm (Fin d.pairs)) : Summable (row v σ) := by
    by_cases h : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · have hr : row v σ = fun x : X =>
          let w := routeBOrderedFieldOccurrenceEquiv (q := d.pairs) d.nonconstant α col v.2 x
          routeBFieldMatchingTestedRow G U A d.mask v.1 σ (α ∘ v.2) (u ∘ v.2) η w.val.1 w.val.2 := by
        funext x
        simp only [row, ite_eq_left h]
      rw [hr]
      exact (routeB_orderedFieldMatching_summable_of_childMass G hU d
        v.1 σ h hLine α u η col v.2 (fun i k =>
          routeB_fieldChildMass_of_finiteSectors U hκ hρ hs hU.norm_translate hSectors A v.1 i
            (by change 2 ≤ (d.family.words i).length; rw [d.length]; omega) k)).of_norm
    · simp [row, h]
  have hGroup := packet9RouteB_allocatedFieldFourier_groupedMatchings G d U e a
    (fun v => Y v ∘ Sum.inl) test hRaw
  dsimp only at hGroup
  rw [hGroup.2, ← E.tsum_eq]
  let grouped (v : P × X) := C v.1.1 v.1.2 * ∑ σ, row v.1 σ v.2
  have hEq (v : P × X) :
      (let i := E v
       let owner := i.2.1
       let π := i.2.2.1
       let z := i.2.2.2
       let K := sourceRGRawMaskedInput A d.mask (fun j => U (subword (e i.1) owner j))
       ((((r+1).factorial : ℂ)⁻¹ * ((e i.1).length.factorial : ℂ)⁻¹) *
         (∏ j, ((subword (e i.1) owner j).length.factorial : ℂ)) *
         (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
           (jetKernelOneStepDatumNormalization A *
             jetKernelOneStepInputProduct A K
               (jetKernelOneStepOccurrences z (a i.1 ∘ π) (Y i.1 ∘ Sum.inl ∘ π)))) *
         (A.wickSign * ∑ σ : Equiv.Perm (Fin d.pairs),
           if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
             gaussianMomentCoefficient (jetKernelOneStepCovariance G.value z) σ else 0)) * test i.1) =
        grouped v := by
    obtain ⟨⟨owner,π⟩,⟨v,z⟩⟩ := v
    have hCount (j : Fin (r+1)) :
        (subword (e v) (owner ∘ Fin.cast List.length_ofFn) j).length =
          (item5AllocationSlots owner j).length := by
      rw [item5_subword_eq_allocationSlots, List.length_map]
      have h := item5AllocationSlots_cast (n := (e v).length) (m := m)
        (show (e v).length = m from List.length_ofFn) owner j
      simpa only [List.length_map, Function.comp_def] using congrArg List.length h
    let own : Fin (e v).length → Fin (r+1) := owner ∘ Fin.cast List.length_ofFn
    change ((((r+1).factorial : ℂ)⁻¹ * ((e v).length.factorial : ℂ)⁻¹) *
      (∏ j, ((subword (e v) own j).length.factorial : ℂ)) *
      (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
        (jetKernelOneStepDatumNormalization A *
          jetKernelOneStepInputProduct A
            (sourceRGRawMaskedInput A d.mask (fun j => U (subword (e v) own j)))
            (jetKernelOneStepOccurrences z (a v ∘ π) (Y v ∘ Sum.inl ∘ π)))) *
      (A.wickSign * ∑ σ : Equiv.Perm (Fin d.pairs),
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient (jetKernelOneStepCovariance G.value z) σ else 0)) * test v =
      C owner π * ∑ σ, row (owner,π) σ (v,z)
    change ∀ j, (subword (e v) own j).length = _ at hCount
    simp only [hCount, show (e v).length = m from List.length_ofFn]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · simp only [row, ite_eq_left h]
      have hTest := routeB_fieldMatchingOrderedTest_eq (q := d.pairs) (f := d.external)
        G U A d.mask owner σ d.nonconstant α u η col π v.1 v.2 z
      refine Eq.trans ?_ (congrArg (C owner π * ·) hTest).symm
      change _ = C owner π * ((jetKernelOneStepInputProduct A
        (sourceRGRawMaskedInput A d.mask (fun j => U (subword (e v) own j)))
        (jetKernelOneStepOccurrences z (a v ∘ π) (Y v ∘ Sum.inl ∘ π)) *
        gaussianMomentCoefficient (jetKernelOneStepCovariance G.value z) σ) * test v)
      unfold C
      ring
    · simp [row, h]
  refine (tsum_congr hEq).trans ?_
  have hGrouped : Summable grouped := by
    have h := E.summable_iff.mpr hGroup.1
    exact (h.congr (fun v => congrArg norm (hEq v))).of_norm
  rw [hGrouped.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.sum_congr rfl
  intro π _
  change (∑' x : X, C owner π * ∑ σ, row (owner,π) σ x) = _
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => hRow (owner,π) σ)]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · simp only [row, ite_eq_left h]
    rfl
  · simp [row, h]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

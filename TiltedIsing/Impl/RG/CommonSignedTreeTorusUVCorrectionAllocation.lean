-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumChild
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingAllocationOrder
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedHistory
import Mathlib.Tactic

/-! # Exact source allocation for the corrected retained kernel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

private theorem correctionMixedInitialChild_perm_of_markedNorm
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (V : JetKernel O.shell.p)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg) (x : Fin f → Pt)
    (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)) :
    sourceRGMixedInitialChild w V mask α x (e ∘ σ) = sourceRGMixedInitialChild w V mask α x e := by
  let g : SourceRGNormalizedShells := fun _ => movingNativeCorrectionSymbol O
  let H : JetKernelPrescribedHistory := ⟨fun _ => ⟨0,0,0⟩, fun _ => 1⟩
  by_cases hm : m = 0
  · subst m
    rw [show e ∘ σ = e from Subsingleton.elim _ _]
  · have h := sourceRGMixedRunningChild_comp_perm_of_analytic O g H V w 0 mask α x e σ
      (fun E => coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
        w a c ρ hρ hw O.shell.p E f α x)
    simpa only [sourceRGMixedRunningChild, sourceRGMixedInitialChild, hm, ite_false,
      sourceRGSourceFieldDifference] using h

/-- The source slots of the actual ordered kernel may be enumerated
by the same fibre equivalences as in the counted correction estimate.
The equality preserves the sign of the masked coefficient. -/
theorem physicalUVCorrection_mixedChild_eq_subword_of_markedNorm
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (V : JetKernel O.shell.p)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {f r : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg) (x : Fin f → Pt)
    (e : SourceWord) (owner : Fin e.length → Fin r) (i : Fin r)
    (l : ℕ) (labels : Fin l ≃ {j : Fin e.length // owner j = i}) :
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    sourceRGMixedInitialChild w V mask α x (fun j => e.get (labels j).val) =
      if mask α then U (subword e owner i) f α x else 0 := by
  intro U
  obtain ⟨k, labels', hList⟩ := sourceAllocatedDirections_exists_enumeration owner i
  have he : l = k := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels.trans labels'.symm)
  subst k
  let σ : Equiv.Perm (Fin l) := labels.trans labels'.symm
  have hσ : (fun j => e.get (labels j).val) =
      (fun j => e.get (labels' j).val) ∘ σ := by
    funext j
    simp [σ]
  rw [hσ, correctionMixedInitialChild_perm_of_markedNorm O w V a c ρ hρ hw]
  have hword : List.ofFn (fun j => e.get (labels' j).val) = subword e owner i := (hList e.get).symm
  exact mixedInitialChild_eq_orderedWord w V mask α x _ _ hword

private theorem correctionRawSector_self {n : ℕ}
    (K : (Fin n → JetLeg) → (Fin n → Pt) → ℂ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceRGRawSector K n α x = K α x := by
  unfold sourceRGRawSector
  rw [dite_eq_left (rfl : n = n)]

/-- The actual allocated color contraction evaluated on a retained
word. The children in the count and in the signed assembly are
identical on the full input words, including zero-source children.
The source factorial is outside each group's normalized contraction. -/
theorem physicalUVCorrection_allocate_eq_countedContractions_of_markedNorm
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (V : JetKernel O.shell.p)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (e : SourceWord)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let labels (owner : Fin e.length → Fin (r+1)) (i : Fin (r+1)) :=
      (Fintype.equivFin {j : Fin e.length // owner j = i}).symm
    let K (owner : Fin e.length → Fin (r+1)) (i : Fin (r+1))
        (a : Fin (d.family.words i).length → JetLeg) (z : Fin (d.family.words i).length → Pt) :=
      sourceRGMixedInitialChild w V (d.mask i) a z (fun j => e.get (labels owner i j).val)
    allocate e U (fun W => sourceRGRawColorContraction g (r+1) d W d.external α x) =
      ∑ owner : Fin e.length → Fin (r+1), (sourceAllocationFactor owner : ℂ) *
        jetKernelOneStepAlternatingContraction d.family g.value (K owner) α x := by
  intro g U labels K
  unfold allocate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  let W (i : Fin (r + 1)) := U (subword e owner i)
  have hsector : sourceRGRawColorContraction g (r+1) d W d.external α x =
      jetKernelOneStepAlternatingContraction d.family g.value (sourceRGRawMaskedInput d.family d.mask W) α x :=
    correctionRawSector_self _ α x
  have hK : sourceRGRawMaskedInput d.family d.mask W = K owner := by
    funext i α₀ z
    exact (physicalUVCorrection_mixedChild_eq_subword_of_markedNorm O w V a c ρ hρ hw
      (d.mask i) α₀ z e owner i _ (labels owner i)).symm
  change (e.length.factorial : ℂ)⁻¹ * ((∏ i, ((subword e owner i).length.factorial : ℂ)) *
    sourceRGRawColorContraction g (r+1) d W d.external α x) = _
  rw [sourceAllocationFactor_eq_subword e owner, mul_assoc, hsector, hK]

/-- The same allocation identity on a finite tuple of source offsets.
This is the version on the relative fields and source carrier of the
counted estimate. -/
theorem physicalUVCorrection_allocate_ofFn_eq_countedContractions_of_markedNorm
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (V : JetKernel O.shell.p)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (e : Fin m → CoefficientRgEdge)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let labels (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :=
      (Fintype.equivFin {j : Fin m // owner j = i}).symm
    let K (owner : Fin m → Fin (r+1)) (i : Fin (r+1))
        (a : Fin (d.family.words i).length → JetLeg) (z : Fin (d.family.words i).length → Pt) :=
      sourceRGMixedInitialChild w V (d.mask i) a z (fun j => e (labels owner i j).val)
    allocate (List.ofFn e) U (fun W => sourceRGRawColorContraction g (r+1) d W d.external α x) =
      ∑ owner : Fin m → Fin (r+1), (sourceAllocationFactor owner : ℂ) *
        jetKernelOneStepAlternatingContraction d.family g.value (K owner) α x := by
  generalize he : List.ofFn e = word
  have hm : m = word.length := by simpa only [List.length_ofFn] using congrArg List.length he
  subst m
  have h : e = word.get := List.ofFn_inj.mp (he.trans (List.ofFn_get word).symm)
  subst e
  exact physicalUVCorrection_allocate_eq_countedContractions_of_markedNorm O w V a c ρ hρ hw d word α x

end TiltedIsing.Impl.RG.Packet3


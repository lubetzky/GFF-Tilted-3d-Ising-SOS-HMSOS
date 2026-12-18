-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstCollectionBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalGas

/-! # Actual vertical defects in a lift-first window -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {hinj : CylNoVerticalPeriod P}
  {hfin : CylFiniteIndex P} {R : Cube → Bool}

/-- The actual vertical defect families with lift-first reference footprints in the window. -/
def CylLiftFirstVerticalFamilyAllowed
    (W : Set (QuotientOrientedFace (cylQuotient P hinj hfin)))
    (F : Finset (CylAxisDefect P 2 R)) : Prop :=
  (∀ d ∈ F, d.support.Nonempty) ∧ CylAxisDefectFamilySeparated F ∧
    ∀ d ∈ F, quotientOrientedFace (cylQuotient P hinj hfin) ''
      cylLiftFirstFaces P 2 R d.support ⊆ W

/-- Actual vertical defect families inject into the lift-first quotient activity gas, preserving
the support and the excess of each defect (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem cylLiftFirstVerticalFamilySum_le_collectionSum (hper : CylPeriodic P R)
    (hends : HasVerticalEnds R) (hanti : AntitoneIn 2 R) (t : ℝ)
    (W : Finset (QuotientOrientedFace (cylQuotient P hinj hfin))) :
    (∑' F : {F : Finset (CylAxisDefect P 2 R) //
        CylLiftFirstVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) (W : Set _) F},
        ∏ d ∈ F.1, cylVerticalWeight t R d) ≤
      liftFirstCollectionSum t (cylQuotient P hinj hfin)
        (cylQuotientHeight hinj hfin hper hends) W := by
  classical
  let Q := cylQuotient P hinj hfin
  let h := cylQuotientHeight hinj hfin hper hends
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let support : CylAxisDefect P 2 R → Finset (TransverseQuotientSites Q) :=
    cylDefectSupportFinset (hinj := hinj) (hfin := hfin) hper hends
  have hcoe : ∀ d, (support d : Set (TransverseQuotientSites Q)) = d.support :=
    coe_cylDefectSupportFinset hper hends hanti
  let A := (quotientBudgetSupports Q Finset.univ).filter fun (D : Finset (TransverseQuotientSites Q)) =>
    quotientOrientedFace Q '' liftFirstFaces 2 (sosSpin h.val) (quotientSupportLift Q (D : Set _)) ⊆
      (W : Set _)
  let S := A.powerset.filter QuotientActualSupportsCompatible
  have hR : sosSpin h.val = R := sosSpin_cylHeight hanti hends
  have hmain := sosBudget_familySum_le_activityGas support (cylVerticalWeight t R) S
    (CylLiftFirstVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) (W : Set _))
    (by
      intro F hF d hd e he hde
      by_contra hne
      obtain ⟨q, hq⟩ := hF.1 d hd
      have hqd : q ∈ (support d : Set (TransverseQuotientSites Q)) := by rw [hcoe]; exact hq
      have hqe : q ∈ (support e : Set (TransverseQuotientSites Q)) := by
        have : support d = support e := hde
        rw [← this]; exact hqd
      rw [hcoe] at hqe
      exact hF.2.1 d hd e he hne q hq q hqe (Or.inl rfl))
    (by
      intro F hF
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro D hD
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
        have hne : d.support.Nonempty := hF.1 d hd
        have hbudget : support d ∈ quotientBudgetSupports Q Finset.univ := by
          rw [mem_quotientBudgetSupports]
          refine ⟨Finset.subset_univ _, ?_, ?_⟩
          · rw [← Finset.coe_nonempty, hcoe]; exact hne
          · rw [hcoe]
            exact cylSupport_connected d.support hne d.connected
        have hfoot : quotientOrientedFace Q ''
            liftFirstFaces 2 (sosSpin h.val) (quotientSupportLift Q (support d : Set _)) ⊆
            (W : Set _) := by
          rw [hR, hcoe]
          exact hF.2.2 d hd
        exact Finset.mem_filter.mpr ⟨hbudget, hfoot⟩
      · intro D hD E hE hDE v hv w hw
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE
        have hne : d ≠ e := fun h => hDE (by rw [h])
        have hv' : v ∈ d.support := by rw [← hcoe]; exact hv
        have hw' : w ∈ e.support := by rw [← hcoe]; exact hw
        rintro (hvw | hadj)
        · exact hF.2.1 d hd e he hne v hv' w hw' (Or.inl hvw)
        · exact hF.2.1 d hd e he hne v hv' w hw' (Or.inr hadj))
  refine hmain.trans ?_
  change _ ≤ ∑ F ∈ S, ∏ D ∈ F, quotientDefectActivity t Q h (D : Set _)
  apply Finset.sum_le_sum
  intro B hB
  refine Finset.prod_le_prod' fun b hb => ?_
  have hbS : b ∈ A :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 hb
  have hbne : b.Nonempty := by
    have := (Finset.mem_filter.mp hbS).1
    exact ((mem_quotientBudgetSupports Q Finset.univ b).mp this).2.1
  unfold quotientDefectActivity
  let ι : {a : CylAxisDefect P 2 R // support a = b} →
      {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = (b : Set _)} :=
    fun a => ⟨cylDefectFiber P hper hends a.1, by
      rw [cylDefectFiber_support hper hends hanti, ← hcoe, a.2]⟩
  have hι : Function.Injective ι := by
    intro a a' haa
    apply Subtype.ext
    apply CylAxisDefect.ext_of_configuration_support
    · exact congrArg (fun s : {s : QuotientOneStepFiber Q h //
        quotientFiberDefectSupport Q h s = (b : Set _)} => s.1.1) haa
    · rw [← hcoe a.1, ← hcoe a'.1, a.2, a'.2]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hι
    (fun s => ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h s.1)))
  apply le_of_eq
  apply tsum_congr
  intro a
  have hane : a.1.support.Nonempty := by
    have := hcoe a.1
    rw [a.2] at this
    rw [← this]
    exact_mod_cast hbne
  change cylVerticalWeight t R a.1 = ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h
    (cylDefectFiber P hper hends a.1))
  unfold cylVerticalWeight quotientFiberBoltzmannWeight
  rw [cylDefectFiber_excess hper hends hanti a.1 hane]

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalStage
public import TiltedIsing.Impl.Interface.FirstFiberPhysicalBudget
public import TiltedIsing.Impl.Sos.PositiveBudgetGasSummation

/-! # The gas of vertical defects over `P` is bounded by the generic first-fibre gas

For a reference `R` over the cylinder of `P`, the sum over separated families of
`CylAxisDefect P 2 R` whose assigned footprints (read on a second reference `φ`) lie in a window `W`
of face orbits is bounded by the generic `physicalFirstBudgetSum` of the transverse quotient
`cylQuotient P` (the proof of Proposition 3.25 [`prop:interface-positive-budget`], over `Γ_M` by the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). The proof is the
cast-free analogue of
`interfacePositiveBudgetLowerFiber_verticalWeight_le_physicalFirstBudgetSum`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {hinj : CylNoVerticalPeriod P}
  {hfin : CylFiniteIndex P} {R : Cube → Bool}

/-- A star-connected support on the transverse torus of `P` is connected in the quotient support
graph of `cylQuotient P`. -/
theorem cylSupport_connected (D : Set (CylAxisSquareTorus P 2)) (hne : D.Nonempty)
    (hc : CylAxisQuotientSqStarConnected P 2 D) :
    ((quotientSupportGraph (cylQuotient P hinj hfin)).induce
      (D : Set (TransverseQuotientSites (cylQuotient P hinj hfin)))).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ?_⟩
  · intro a b
    have key : ∀ r, Relation.ReflTransGen
        (fun a b => a ∈ D ∧ b ∈ D ∧ CylAxisQuotientSqStarAdj P 2 a b) a.1 r →
        ∀ hr : r ∈ D, ((quotientSupportGraph (cylQuotient P hinj hfin)).induce
          (D : Set (TransverseQuotientSites (cylQuotient P hinj hfin)))).Reachable a ⟨r, hr⟩ := by
      intro r hpath
      induction hpath with
      | refl => intro hr; exact SimpleGraph.Reachable.refl _
      | @tail b c _ hstep ih =>
        intro hc'
        refine (ih hstep.1).trans ?_
        by_cases hbc : b = c
        · subst hbc
          exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable
            (by
              change (quotientSupportGraph (cylQuotient P hinj hfin)).Adj b c
              exact ⟨hbc, Or.inr hstep.2.2⟩)
    exact key b.1 (hc a.1 b.1 a.2 b.2) b.2
  · obtain ⟨v, hv⟩ := hne
    exact ⟨⟨v, hv⟩⟩

/-- The quotient support finset of a vertical defect. -/
def cylDefectSupportFinset (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (d : CylAxisDefect P 2 R) : Finset (TransverseQuotientSites (cylQuotient P hinj hfin)) :=
  quotientFiberDefectSupportFinset (cylQuotient P hinj hfin)
    (cylQuotientHeight hinj hfin hper hends) (cylDefectFiber P hper hends d)

theorem coe_cylDefectSupportFinset (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (hanti : AntitoneIn 2 R) (d : CylAxisDefect P 2 R) :
    (cylDefectSupportFinset (hinj := hinj) (hfin := hfin) hper hends d :
      Set (TransverseQuotientSites (cylQuotient P hinj hfin))) = d.support := by
  unfold cylDefectSupportFinset
  rw [quotientFiberDefectSupportFinset_coe_eq]
  exact cylDefectFiber_support hper hends hanti d

/-- The Boltzmann weight of a vertical defect: `e^{-t (E(σ) - E(R))}`. -/
def cylVerticalWeight (t : ℝ) (R : Cube → Bool) (d : CylAxisDefect P 2 R) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * ((cylEnergy P d.configuration : ℝ) - cylEnergy P R)))

/-- Families of vertical defects over `R` with nonempty separated supports whose third-stage
footprints, read on `φ`, have face orbits in the window `W`. -/
def CylVerticalFamilyAllowed (φ : Cube → Bool)
    (W : Set (QuotientOrientedFace (cylQuotient P hinj hfin)))
    (F : Finset (CylAxisDefect P 2 R)) : Prop :=
  (∀ d ∈ F, d.support.Nonempty) ∧ CylAxisDefectFamilySeparated F ∧
    ∀ d ∈ F, quotientOrientedFace (cylQuotient P hinj hfin) ''
      thirdStageFootprint (cylQuotient P hinj hfin) φ
        (d.support : Set (TransverseQuotientSites (cylQuotient P hinj hfin))) ⊆ W

theorem CylAxisDefect.ext_of_configuration_support {i : Fin 3} {φ : Cube → Bool}
    {a b : CylAxisDefect P i φ} (hc : a.configuration = b.configuration)
    (hs : a.support = b.support) : a = b := by
  cases a
  cases b
  simp only at hc hs
  subst hc
  subst hs
  rfl

/-- The family sum of vertical defects over `R` is bounded by the generic first-fibre gas of the
transverse quotient of `P`: the cast-free cylinder analogue of
`interfacePositiveBudgetLowerFiber_verticalWeight_le_physicalFirstBudgetSum`. -/
theorem cylVerticalFamilySum_le_physicalFirstBudgetSum (hper : CylPeriodic P R)
    (hends : HasVerticalEnds R) (hanti : AntitoneIn 2 R) (t : ℝ) (φ : Cube → Bool)
    (W : Set (QuotientOrientedFace (cylQuotient P hinj hfin))) :
    (∑' F : {F : Finset (CylAxisDefect P 2 R) //
        CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ W F},
        ∏ d ∈ F.1, cylVerticalWeight t R d) ≤
      physicalFirstBudgetSum t (cylQuotient P hinj hfin)
        (cylQuotientHeight hinj hfin hper hends) φ W := by
  classical
  let Q := cylQuotient P hinj hfin
  let h := cylQuotientHeight hinj hfin hper hends
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let support : CylAxisDefect P 2 R → Finset (TransverseQuotientSites Q) :=
    cylDefectSupportFinset (hinj := hinj) (hfin := hfin) hper hends
  have hcoe : ∀ d, (support d : Set (TransverseQuotientSites Q)) = d.support :=
    coe_cylDefectSupportFinset hper hends hanti
  let S := (physicalFirstBudgetSupports Q φ W).powerset.filter QuotientActualSupportsCompatible
  have hmain := sosBudget_familySum_le_activityGas support (cylVerticalWeight t R) S
    (CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ W)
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
            thirdStageFootprint Q φ (support d : Set _) ⊆ W := by
          rw [hcoe]; exact hF.2.2 d hd
        unfold physicalFirstBudgetSupports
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
  unfold physicalFirstBudgetSum
  apply Finset.sum_le_sum
  intro B hB
  refine Finset.prod_le_prod' fun b hb => ?_
  have hbS : b ∈ physicalFirstBudgetSupports Q φ W :=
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
end

/-!
## The third-stage gas over `P` (the proof of Proposition 3.25 [`prop:interface-positive-budget`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`])

```lean
theorem cylVerticalFamilySum_le_physicalFirstBudgetSum (hper : CylPeriodic P R)
    (hends : HasVerticalEnds R) (hanti : AntitoneIn 2 R) (t : ℝ) (φ : Cube → Bool)
    (W : Set (QuotientOrientedFace (cylQuotient P hinj hfin))) :
    (∑' F : {F : Finset (CylAxisDefect P 2 R) // CylVerticalFamilyAllowed φ W F},
        ∏ d ∈ F.1, cylVerticalWeight t R d) ≤
      physicalFirstBudgetSum t (cylQuotient P hinj hfin)
        (cylQuotientHeight hinj hfin hper hends) φ W
```

* `R` is the reference of the stage (the lower history's final surface), `P`-periodic with vertical
  ends and antitone in `x₃` (so it is the graph of its column charges).
* A family is a finite set of vertical defects with nonempty, pairwise separated supports whose
  third-stage footprints read on `φ` have face orbits in `W` (`CylVerticalFamilyAllowed`).
* The weight of a defect is `e^{-t (E(σ) − E(R))}`, `cylVerticalWeight`.
* The bound is the one-way injection of defects into `QuotientOneStepFiber`, grouped by support
  (`sosBudget_familySum_le_activityGas`); no unique-decomposition statement is used.
-/


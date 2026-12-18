-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetExpansion
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetAxisTwoInverse
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetAxisTwoEnergy
public import TiltedIsing.Impl.Interface.FirstFiberPhysicalBudget
public import TiltedIsing.Impl.Sos.SmallLocalityFamilyUniqueness
public import TiltedIsing.Impl.Sos.StackCoverQuotientEnergy

/-! # Actual third-stage histories inside the quotient gas

For a fixed lower history, every actual vertical defect gives one supported binary-column
quotient state over that lower history's axis-two SOS reference. The family bridge identifies its
exact support family, separated gas states, combined interface, and energy bookkeeping
(§3.3.2 [`sec:interface-first-fiber`]; the proof of Lemma 3.24 [`lem:interface-components`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The axis-two graph represented by a lower history is the graph of its column charge height. -/
private theorem interfaceLowerHistory_axisTwoGraph
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    axisRotatedConfig 2 L.finalSurface =
      sosSpin (axisConfigQuotientHeight 2 L.finalSurface) := by
  let M := Classical.choose L.finalPeriodic
  have hcarrier : L.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    Classical.choose_spec L.finalPeriodic
  have hfix : tetris 2 L.finalSurface = L.finalSurface :=
    axisConfigTetris_eq_self_of_antitone 2 M L.finalSurface hcarrier L.finalSos
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M L.finalSurface hcarrier 2
  funext c
  have hpoint : L.finalSurface c =
      decide (cubeCoord c 2 < charge (fiber 2 L.finalSurface c)) := by
    have ht := congrFun hfix c
    rw [tetris_apply 2 L.finalSurface hends c] at ht
    exact ht.symm
  have hbase : fiber 2 L.finalSurface c =
      fiber 2 L.finalSurface (c.1, c.2.1, 0) := by
    funext z
    rfl
  rw [hbase] at hpoint
  change L.finalSurface c =
    decide (c.2.2 < axisConfigQuotientHeight 2 L.finalSurface (c.1, c.2.1))
  exact hpoint

/-- The axis-two configuration height of a lower history agrees with its physical quotient
reference height. -/
theorem interfacePositiveBudgetLower_axisTwoHeight
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (interfaceLowerHistoryReference L).1 =
      axisConfigQuotientHeight 2 L.finalSurface := by
  funext x
  change TiltedIsing.columnHeight L.finalSurface x =
    axisConfigQuotientHeight 2 L.finalSurface x
  rw [← charge_column_eq_columnHeight L.finalSurface x]
  simp [axisConfigQuotientHeight, axisSortingFiberBase, column]

/-- Each actual direction-two defect over a lower history gives the corresponding physical
quotient one-step state over that history's fixed reference. Its quotient excess is its exact
physical Ising energy drop. -/
theorem interfacePositiveBudgetLower_verticalPhysicalState
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface) :
    ∃ q : QuotientOneStepFiber (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceLowerHistoryReference L),
      q.1 = d.configuration ∧
      quotientFiberDefectSupport (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceLowerHistoryReference L) q =
          quotientSetCast (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂)
            (axisDefectSupportQuotient d) ∧
      (quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceLowerHistoryReference L) q : ℝ) =
        (TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n L.finalSurface := by
  classical
  let M := Classical.choose L.finalPeriodic
  have hcarrier : L.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    Classical.choose_spec L.finalPeriodic
  have hfix : tetris 2 L.finalSurface = L.finalSurface :=
    axisConfigTetris_eq_self_of_antitone 2 M L.finalSurface hcarrier L.finalSos
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let R := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let hA := axisConfigQuotientPeriodicHeight 2 M L.finalSurface hcarrier
  let h := interfaceLowerHistoryReference L
  have hQR : Q = R := axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂
  have href : quotientHeightCast hQR hA = h := by
    apply Subtype.ext
    rw [quotientHeightCast_val]
    rw [interfacePositiveBudgetLower_axisTwoHeight]
    rfl
  have hheight : axisQuotientHeight d = hA.1 := by
    rw [axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage d M hcarrier hfix]
    rfl
  have hOwnRef : axisQuotientPeriodicHeight d = hA := Subtype.ext hheight
  have hrot : axisRotatedConfig 2 d.configuration = d.configuration := by
    funext c
    rfl
  have hmodA : IsQuotientModification Q d.configuration hA
      (axisDefectSupportQuotient d) := by
    simpa only [hOwnRef, hrot] using axisTorusDefect_quotientModification d
  let D := quotientSetCast hQR (axisDefectSupportQuotient d)
  have hmodR : IsQuotientModification R d.configuration
      (quotientHeightCast hQR hA) D :=
    quotientModification_cast hQR d.configuration hA
      (axisDefectSupportQuotient d) hmodA
  have hmod : IsQuotientModification R d.configuration h D := by
    rw [← href]
    exact hmodR
  let q : QuotientOneStepFiber R h :=
    ⟨d.configuration, ⟨hmod.1, hmod.2.1, hmod.2.2.1⟩⟩
  have hsupport : quotientFiberDefectSupport R h q = D :=
    quotientFiberDefectSupport_eq_of_modification R h d.configuration D hmod
  refine ⟨q, rfl, hsupport, ?_⟩
  have henergy := interfaceAxisTwoDefectQuotientExcess_eq_isingEnergy_sub d
  have hcast : (axisDefectQuotientExcess d : ℝ) =
      (quotientPreimageExcessOn R d.configuration D : ℝ) := by
    unfold axisDefectQuotientExcess
    change (quotientPreimageExcessOn Q d.configuration
      (axisDefectSupportQuotient d) : ℝ) = _
    exact congrArg (fun E : ℕ => (E : ℝ))
      (quotientPreimageExcessOn_cast hQR d.configuration
        (axisDefectSupportQuotient d))
  calc
    (quotientFiberExcess R h q : ℝ) =
        (quotientPreimageExcessOn R d.configuration D : ℝ) := by
          simp [quotientFiberExcess, q, hsupport]
    _ = (axisDefectQuotientExcess d : ℝ) := hcast.symm
    _ = (TiltedIsing.isingEnergy n d.configuration : ℝ) -
        TiltedIsing.isingEnergy n L.finalSurface := henergy

private theorem quotientSupportLift_setCast {Q R : FiniteTransverseQuotient}
    (h : Q = R) (D : Set (TransverseQuotientSites Q)) :
    quotientSupportLift R (quotientSetCast h D) = quotientSupportLift Q D := by
  cases h
  rfl

private theorem quotientSetCast_nonempty_iff {Q R : FiniteTransverseQuotient}
    (h : Q = R) (D : Set (TransverseQuotientSites Q)) :
    (quotientSetCast h D).Nonempty ↔ D.Nonempty := by
  cases h
  rfl

private theorem quotientSetCast_connected_iff {Q R : FiniteTransverseQuotient}
    (h : Q = R) (D : Set (TransverseQuotientSites Q)) :
    ((quotientSupportGraph R).induce (quotientSetCast h D)).Connected ↔
      ((quotientSupportGraph Q).induce D).Connected := by
  cases h
  rfl

private theorem axisDefectSupportLift_quotient_eq
    {ψ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 2 ψ) :
    quotientSupportLift (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)
        (axisDefectSupportQuotient d) = axisSupportLift 2 d.support := by
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  ext v
  change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm
      (QuotientAddGroup.mk v : TransverseQuotientSites Q) ∈
        axisDefectSupportQuotient d) ↔
    QuotientAddGroup.mk v ∈ d.support
  cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
  rfl

/-- The support of an actual vertical defect is an allowed physical first-fiber polymer whenever
its assigned component footprint lies in the prescribed patch. -/
theorem interfacePositiveBudgetLower_verticalSupport_mem_physicalSupports
    {W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (X : @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 X.1.lower.finalSurface)
    (hd : d ∈ X.1.verticalDefects) :
    quotientFiberDefectSupportFinset (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceLowerHistoryReference X.1.lower)
        (Classical.choose (interfacePositiveBudgetLower_verticalPhysicalState X.1.lower d)) ∈
      physicalFirstBudgetSupports (tiltedTorusQuotientCarrier n Θ₁ Θ₂) φ.1 (W : Set _) := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let h := interfaceLowerHistoryReference X.1.lower
  let q := Classical.choose (interfacePositiveBudgetLower_verticalPhysicalState X.1.lower d)
  have hq := Classical.choose_spec (interfacePositiveBudgetLower_verticalPhysicalState X.1.lower d)
  rcases hq with ⟨hconfig, hsupport, henergy⟩
  let D := quotientSetCast (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂)
    (axisDefectSupportQuotient d)
  let Dfin := quotientFiberDefectSupportFinset Q h q
  have hfin : (Dfin : Set (TransverseQuotientSites Q)) = D := by
    rw [quotientFiberDefectSupportFinset_coe_eq, hsupport]
  have hnonempty : D.Nonempty := by
    exact (quotientSetCast_nonempty_iff
      (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂)
      (axisDefectSupportQuotient d)).2
      ((axisDefectSupportQuotient_nonempty_iff d).2
        (X.1.verticalNonempty d hd))
  have hconnected : ((quotientSupportGraph Q).induce D).Connected := by
    exact (quotientSetCast_connected_iff
      (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂)
      (axisDefectSupportQuotient d)).2
      (axisDefectSupportQuotient_connected d (X.1.verticalNonempty d hd))
  have hfootLift : thirdStageFootprint Q φ.1 (Dfin : Set _) =
      interfaceBaseAssignedFootprint X.1.lower X.1.verticalDefects
        (Sum.inr ⟨d, hd⟩) := by
    rw [hfin]
    unfold thirdStageFootprint interfaceBaseAssignedFootprint
    rw [quotientSupportLift_setCast]
    rw [axisDefectSupportLift_quotient_eq d]
    change orientedReferenceFaces φ.1 ∩
        physicalColumnFootprintMask (nbhd2 (axisSupportLift 2 d.support)) =
      axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support))
    exact (axisReferenceFootprint_vertical φ.1 _).symm
  have hfoot := X.1.assignedFootprint_subset (W : Set _) X.2
    (Sum.inr ⟨d, hd⟩)
  have hmem : quotientOrientedFace Q ''
      thirdStageFootprint Q φ.1 (Dfin : Set _) ⊆ (W : Set _) := by
    rw [hfootLift]
    exact hfoot
  have hmemBudget : Dfin ∈ quotientBudgetSupports Q Finset.univ := by
    rw [mem_quotientBudgetSupports]
    have hnonemptyFin : Dfin.Nonempty := by
      apply Finset.coe_nonempty.mp
      exact Eq.mp (congrArg Set.Nonempty hfin.symm) hnonempty
    have hconnectedFin :
        ((quotientSupportGraph Q).induce (Dfin : Set _)).Connected := by
      exact Eq.mp
        (congrArg (fun S : Set (TransverseQuotientSites Q) =>
          ((quotientSupportGraph Q).induce S).Connected) hfin.symm) hconnected
    exact ⟨Finset.subset_univ _, hnonemptyFin, hconnectedFin⟩
  unfold physicalFirstBudgetSupports
  exact Finset.mem_filter.mpr ⟨hmemBudget, hmem⟩

/-- The actual separated vertical defects in a complete history become exact quotient modifications
over the fixed lower-history height. Their support family is compatible, each binary-column state
is admissible for `InterfaceVerticalGas`, and quotient insertion reconstructs the actual interface.
The final conjunct shows each quotient code has an inverse equal to its source defect. -/
theorem interfacePositiveBudgetHistory_verticalQuotientGasData
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    ∃ e : Fin X.verticalDefects.card ≃ {d // d ∈ X.verticalDefects},
      let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
      let M := Classical.choose X.lower.finalPeriodic
      let h := axisConfigQuotientPeriodicHeight 2 M X.lower.finalSurface
        (Classical.choose_spec X.lower.finalPeriodic)
      let D : Fin X.verticalDefects.card → Set (TransverseQuotientSites Q) :=
        fun j => axisDefectSupportQuotient (e j).1
      let I : Fin X.verticalDefects.card → Cube → Bool :=
        fun j => axisRotatedConfig 2 (e j).1.configuration
      QuotientPairwiseSeparatedSupports Q D ∧
      (∀ j, IsQuotientModification Q (I j) h (D j)) ∧
      (∀ j, AdmissibleOneStep (I j)) ∧
      (∀ j, ∃ σ : QuotientOneStepFiber Q h,
        σ.1 = I j ∧ quotientFiberDefectSupport Q h σ = D j) ∧
      axisRotatedConfig 2 X.interface = combineQuotientPatches Q h D I ∧
      quotientPreimageExcessOn Q (combineQuotientPatches Q h D I) (⋃ j, D j) =
        ∑ j, quotientPreimageExcessOn Q (I j) (D j) ∧
      (∀ j, axisDefectQuotientExcess (e j).1 =
        quotientPreimageExcessOn Q (I j) (D j)) ∧
      (∀ j, ∃ c : InterfaceAxisTwoQuotientCode h,
        c.state.1 = I j ∧ c.support = D j ∧
        interfaceAxisTwoQuotientCodeToDefect h
          (by
            change axisRotatedConfig 2 X.lower.finalSurface =
              sosSpin (axisConfigQuotientHeight 2 X.lower.finalSurface)
            exact interfaceLowerHistory_axisTwoGraph X.lower) c = (e j).1) := by
  classical
  let F := X.verticalDefects
  let L := X.lower
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let M := Classical.choose L.finalPeriodic
  have hcarrier : L.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    Classical.choose_spec L.finalPeriodic
  have hfix : tetris 2 L.finalSurface = L.finalSurface :=
    axisConfigTetris_eq_self_of_antitone 2 M L.finalSurface hcarrier L.finalSos
  let h := axisConfigQuotientPeriodicHeight 2 M L.finalSurface hcarrier
  have href : axisRotatedConfig 2 L.finalSurface = sosSpin h.1 := by
    simpa [h, axisConfigQuotientPeriodicHeight] using
      interfaceLowerHistory_axisTwoGraph L
  have hheight : ∀ d ∈ F, axisQuotientHeight d = h.1 := by
    intro d hd
    rw [axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage d M hcarrier hfix]
    rfl
  let e : Fin F.card ≃ {d // d ∈ F} :=
    (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin {d // d ∈ F}).symm
  have hpre := axisDefectFamily_quotientPreimagesOnReference F
    X.verticalNonempty X.verticalSeparated e h hheight href
  let D : Fin F.card → Set (TransverseQuotientSites Q) :=
    fun j => axisDefectSupportQuotient (e j).1
  let I : Fin F.card → Cube → Bool :=
    fun j => axisRotatedConfig 2 (e j).1.configuration
  have hmod : ∀ j, IsQuotientModification Q (I j) h (D j) := hpre.2.2.2.1
  have hgas := (interfaceVerticalGas Q h).1 F.card D I hpre.2.2.1 hmod
  let ecode := interfaceAxisTwoDefectQuotientCodeEquiv h href
    (fun d => by
      rw [axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage d M hcarrier hfix]
      rfl)
  refine ⟨e, ?_⟩
  dsimp only [Q, h, D, I]
  refine ⟨hpre.2.2.1, hmod, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact quotientFiber_admissibleOneStep Q
      (axisConfigQuotientPeriodicHeight 2 M L.finalSurface hcarrier)
      ⟨I j, ⟨(hmod j).1, (hmod j).2.1, (hmod j).2.2.1⟩⟩
  · intro j
    obtain ⟨σ, hσ, hsupport⟩ := hpre.2.2.2.2.1 j
    exact ⟨σ, hσ, hsupport⟩
  · have hcombine :
      axisRotatedConfig 2 (combineAxisDefectFamily n Θ₁ Θ₂ 2
        L.finalSurface F X.verticalSeparated) = combineQuotientPatches Q h D I :=
      hpre.2.2.2.2.2
    calc
      axisRotatedConfig 2 X.interface =
          axisRotatedConfig 2 (combineAxisDefectFamily n Θ₁ Θ₂ 2
            L.finalSurface F X.verticalSeparated) := by rw [X.interfaceIsPatch]
      _ = combineQuotientPatches Q h D I := hcombine
  · exact hgas.2.2
  · intro j
    rfl
  · intro j
    let d := (e j).1
    let x : {d' : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface // d'.support.Nonempty} :=
      ⟨d, X.verticalNonempty d (e j).2⟩
    let c := ecode x
    refine ⟨c, ?_, ?_, ?_⟩
    · change (interfaceAxisTwoDefectToQuotientCode h d
        (X.verticalNonempty d (e j).2) (hheight d (e j).2)).state.1 =
          axisRotatedConfig 2 d.configuration
      rfl
    · change (interfaceAxisTwoDefectToQuotientCode h d
        (X.verticalNonempty d (e j).2) (hheight d (e j).2)).support =
          axisDefectSupportQuotient d
      rfl
    · have hleft := ecode.left_inv x
      change (ecode.invFun (ecode x)) = d
      exact congrArg Subtype.val hleft

/-- The actual third-stage energy drop of a complete history is the sum of its vertical-defect
excesses. This is the source energy allocation corresponding to the quotient support sum above. -/
theorem interfacePositiveBudgetHistory_verticalExcess_eq_defectSum
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    ((TiltedIsing.isingEnergy n X.interface : ℝ) -
      TiltedIsing.isingEnergy n X.lower.finalSurface) =
      ∑ d ∈ X.verticalDefects, (axisTorusDefectExcess d : ℝ) := by
  let Ltorus : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨X.lower.finalSurface, X.lower.finalPeriodic⟩
  have henergy := combineAxisDefectFamily_energy Ltorus
    X.verticalDefects X.verticalSeparated
  have henergyReal :
      ((TiltedIsing.isingEnergy n
          (combineAxisDefectFamily n Θ₁ Θ₂ 2 X.lower.finalSurface
            X.verticalDefects X.verticalSeparated) : ℝ) -
        TiltedIsing.isingEnergy n X.lower.finalSurface) =
      ∑ d ∈ X.verticalDefects,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface) := by
    exact_mod_cast henergy
  calc
    (TiltedIsing.isingEnergy n X.interface : ℝ) -
        TiltedIsing.isingEnergy n X.lower.finalSurface =
      ∑ d ∈ X.verticalDefects,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface) := by
            rw [X.interfaceIsPatch]
            exact henergyReal
    _ = ∑ d ∈ X.verticalDefects, (axisTorusDefectExcess d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (axisTorusDefectExcess_eq d).symm

end
end TiltedIsing.Impl.Interface

end

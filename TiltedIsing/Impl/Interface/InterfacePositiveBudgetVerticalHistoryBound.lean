-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryQuotientGas
public import TiltedIsing.Impl.Sos.PositiveBudgetGasSummation

/-! # One-way comparison from actual vertical histories to the physical quotient gas

Every actual vertical defect is encoded by its supported physical quotient state. The map is
injective on each separated history family and preserves its Boltzmann weight; the gas sum also
includes unsupported extra quotient states (the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

private theorem quotientSetCast_injective {Q R : FiniteTransverseQuotient}
    (h : Q = R) : Function.Injective (quotientSetCast h) := by
  cases h
  intro A B hab
  exact hab

private theorem quotientSetCast_mem_iff {Q R : FiniteTransverseQuotient}
    (h : Q = R) (D : Set (TransverseQuotientSites Q))
    (x : TransverseQuotientSites R) :
    x ∈ quotientSetCast h D ↔
      cast (congrArg TransverseQuotientSites h).symm x ∈ D := by
  cases h
  rfl

private theorem quotientSqStarAdj_cast {Q R : FiniteTransverseQuotient}
    (h : Q = R) (x y : TransverseQuotientSites Q) :
    quotientSqStarAdj R
      (cast (congrArg TransverseQuotientSites h) x)
      (cast (congrArg TransverseQuotientSites h) y) ↔
    quotientSqStarAdj Q x y := by
  cases h
  rfl

private theorem axisDefectSupportQuotient_injective
    {ψ : Cube → Bool} {d e : AxisTorusDefect n Θ₁ Θ₂ 2 ψ}
    (h : axisDefectSupportQuotient d = axisDefectSupportQuotient e) :
    d.support = e.support := by
  ext q
  have hm := congrArg
    (fun D : Set (TransverseQuotientSites
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)) =>
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) q) ∈ D) h
  have hm' :
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) q) ∈ d.support) =
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) q) ∈ e.support) := by
    simpa [axisDefectSupportQuotient, axisSetToQuotient] using hm
  exact Iff.of_eq hm'

private theorem axisDefectSupport_cast
    {ψ χ : Cube → Bool} (h : ψ = χ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 ψ) :
    (cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) h) d).support = d.support := by
  cases h
  rfl

private theorem axisDefectExcess_cast
    {ψ χ : Cube → Bool} (h : ψ = χ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 ψ) :
    axisTorusDefectExcess (cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) h) d) =
      axisTorusDefectExcess d := by
  cases h
  rfl

universe u

private theorem heq_finset_of_cast_eq {A B C : Type u}
    (hA : A = C) (hB : B = C) (F : Finset A) (G : Finset B)
    (h : cast (congrArg Finset hA) F = cast (congrArg Finset hB) G) : HEq F G := by
  cases hA
  cases hB
  exact heq_of_eq h

private theorem castFinset_mem {A B : Type u} (h : A = B)
    (F : Finset A) (x : B) :
    x ∈ cast (congrArg Finset h) F ↔ cast h.symm x ∈ F := by
  cases h
  rfl

private theorem castFinset_prod {A B : Type u} (h : A = B)
    (F : Finset A) (w : B → ℝ≥0∞) :
    (∏ x ∈ cast (congrArg Finset h) F, w x) =
      ∏ x ∈ F, w (cast h x) := by
  cases h
  rfl

private def interfaceBudgetVerticalPhysicalState
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface) :
    QuotientOneStepFiber (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceLowerHistoryReference L) :=
  Classical.choose (interfacePositiveBudgetLower_verticalPhysicalState L d)

private def interfaceBudgetVerticalPhysicalSupport
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface) :
    Finset (TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  quotientFiberDefectSupportFinset (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
    (interfaceLowerHistoryReference L) (interfaceBudgetVerticalPhysicalState L d)

private theorem interfaceBudgetVerticalPhysicalSupport_cast
    (L K : twoStepHistory n Θ₁ Θ₂ φ hφ) (hLK : K = L)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 K.finalSurface) :
    interfaceBudgetVerticalPhysicalSupport L
      (cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2)
        (congrArg (fun S : twoStepHistory n Θ₁ Θ₂ φ hφ => S.finalSurface) hLK)) d) =
    interfaceBudgetVerticalPhysicalSupport K d := by
  let hSurf := congrArg (fun S : twoStepHistory n Θ₁ Θ₂ φ hφ => S.finalSurface) hLK
  let hType := congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hSurf
  let dL := cast hType d
  have haxisSupport : axisDefectSupportQuotient dL = axisDefectSupportQuotient d := by
    ext q
    change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q ∈ dL.support) ↔
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q ∈ d.support)
    rw [axisDefectSupport_cast hSurf d]
  apply Finset.coe_injective
  unfold interfaceBudgetVerticalPhysicalSupport
  rw [quotientFiberDefectSupportFinset_coe_eq,
    quotientFiberDefectSupportFinset_coe_eq]
  rcases Classical.choose_spec
      (interfacePositiveBudgetLower_verticalPhysicalState L dL) with
    ⟨_, hsL, _⟩
  rcases Classical.choose_spec
      (interfacePositiveBudgetLower_verticalPhysicalState K d) with
    ⟨_, hsK, _⟩
  change quotientFiberDefectSupport _ (interfaceLowerHistoryReference L)
      (interfaceBudgetVerticalPhysicalState L dL) =
    quotientSetCast _ (axisDefectSupportQuotient dL) at hsL
  change quotientFiberDefectSupport _ (interfaceLowerHistoryReference K)
      (interfaceBudgetVerticalPhysicalState K d) =
    quotientSetCast _ (axisDefectSupportQuotient d) at hsK
  rw [hsL, hsK, haxisSupport]

private def interfaceBudgetVerticalPhysicalWeight (t : ℝ)
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t *
    (quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceLowerHistoryReference L) (interfaceBudgetVerticalPhysicalState L d) : ℝ)))

private theorem interfaceBudgetVerticalPhysicalWeight_eq (t : ℝ)
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface) :
    interfaceBudgetVerticalPhysicalWeight t L d =
      ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess d : ℝ))) := by
  unfold interfaceBudgetVerticalPhysicalWeight interfaceBudgetVerticalPhysicalState
  rcases Classical.choose_spec (interfacePositiveBudgetLower_verticalPhysicalState L d)
    with ⟨_, _, henergy⟩
  rw [henergy, axisTorusDefectExcess_eq]

private theorem interfaceBudgetVerticalFamilyWeight_eq (t : ℝ)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfacePositiveBudgetVerticalWeight t X =
      ∏ d ∈ X.verticalDefects,
        ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess d : ℝ))) := by
  rw [interfacePositiveBudgetVerticalWeight,
    interfacePositiveBudgetHistory_verticalExcess_eq_defectSum]
  calc
    ENNReal.ofReal (Real.exp (-t *
        ∑ d ∈ X.verticalDefects, (axisTorusDefectExcess d : ℝ))) =
      ENNReal.ofReal (∏ d ∈ X.verticalDefects,
        Real.exp (-t * (axisTorusDefectExcess d : ℝ))) := by
          congr 1
          rw [Finset.mul_sum, Real.exp_sum]
    _ = ∏ d ∈ X.verticalDefects,
        ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess d : ℝ))) :=
          ENNReal.ofReal_prod_of_nonneg (fun d hd => Real.exp_nonneg _)

private theorem interfaceBudgetVerticalPhysicalState_injective
    (L : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Function.Injective (interfaceBudgetVerticalPhysicalState L) := by
  intro d e hde
  have hconfig : (interfaceBudgetVerticalPhysicalState L d).1 =
      (interfaceBudgetVerticalPhysicalState L e).1 := congrArg Subtype.val hde
  have hq := hde
  have hqd := Classical.choose_spec
    (interfacePositiveBudgetLower_verticalPhysicalState L d)
  have hqe := Classical.choose_spec
    (interfacePositiveBudgetLower_verticalPhysicalState L e)
  rcases hqd with ⟨hconfigD, hsupportD, _⟩
  rcases hqe with ⟨hconfigE, hsupportE, _⟩
  have hconfigDE : d.configuration = e.configuration :=
    hconfigD.symm.trans (hconfig.trans hconfigE)
  have hsupportPhysical :
      quotientSetCast (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂)
        (axisDefectSupportQuotient d) =
      quotientSetCast (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂)
        (axisDefectSupportQuotient e) := by
    rw [← hsupportD, ← hsupportE]
    exact congrArg (fun q : QuotientOneStepFiber
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (interfaceLowerHistoryReference L) =>
        quotientFiberDefectSupport (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceLowerHistoryReference L) q) hq
  have hsupportAxis := axisDefectSupportQuotient_injective
    (quotientSetCast_injective
      (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂) hsupportPhysical)
  exact axisTorusDefect_ext hconfigDE hsupportAxis

private def interfaceBudgetLowerFiberVerticalDefects
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (L : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W)
    (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface) :=
  cast (congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ =>
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2 K.finalSurface)) X.2) X.1.1.verticalDefects

private def interfaceBudgetLowerFiberRawVerticalDefect
    {W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (L : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W)
    (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface) :
    AxisTorusDefect n Θ₁ Θ₂ 2 X.1.1.lower.finalSurface :=
  cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) (congrArg
    (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) X.2).symm) d

private theorem interfaceBudgetLowerFiberRawVerticalDefect_mem
    {W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (L : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W)
    (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface) :
    d ∈ interfaceBudgetLowerFiberVerticalDefects W L X ↔
      interfaceBudgetLowerFiberRawVerticalDefect L X d ∈ X.1.1.verticalDefects := by
  let hSurf := congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) X.2
  let htype := congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hSurf
  change d ∈ cast (congrArg Finset htype) X.1.1.verticalDefects ↔
    cast htype.symm d ∈ X.1.1.verticalDefects
  exact castFinset_mem htype X.1.1.verticalDefects d

private theorem interfaceBudgetLowerFiberRawVerticalDefect_support
    {W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (L : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W)
    (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface) :
    (interfaceBudgetLowerFiberRawVerticalDefect L X d).support = d.support :=
  axisDefectSupport_cast
    (congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) X.2.symm) d

private theorem interfaceBudgetLowerFiberRawVerticalDefect_excess
    {W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (L : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W)
    (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface) :
    axisTorusDefectExcess (interfaceBudgetLowerFiberRawVerticalDefect L X d) =
      axisTorusDefectExcess d :=
  axisDefectExcess_cast
    (congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) X.2.symm) d

private theorem axisDefectFamilySeparated_cast
    {ψ χ : Cube → Bool} (h : ψ = χ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 ψ))
    (hs : AxisDefectFamilySeparated F) :
    AxisDefectFamilySeparated
      (cast (congrArg Finset (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) h)) F) := by
  cases h
  exact hs

private theorem combineAxisDefectFamily_eq_of_heq
    (K L : twoStepHistory n Θ₁ Θ₂ φ hφ) (hKL : K = L)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 K.finalSurface))
    (G : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
    (hFG : HEq F G) :
    combineAxisDefectFamily n Θ₁ Θ₂ 2 K.finalSurface F hF =
      combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface G hG := by
  cases hKL
  cases hFG
  rfl

/-- The entire actual vertical fiber over one lower history is bounded by its physical first-fiber
hard-core gas. The injection used in the defect activities is one-way. -/
theorem interfacePositiveBudgetLowerFiber_verticalWeight_le_physicalFirstBudgetSum
    (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (L : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W) :
    (∑' X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L,
      interfacePositiveBudgetVerticalWeight t X.1.1) ≤
    physicalFirstBudgetSum t (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceLowerHistoryReference L.1) φ.1 (W : Set _) := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let S := physicalFirstBudgetSupports Q φ.1 (W : Set _)
  let supportFamilies := S.powerset.filter QuotientActualSupportsCompatible
  let α := AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface
  let support : α → Finset (TransverseQuotientSites Q) :=
    fun d => interfaceBudgetVerticalPhysicalSupport L.1 d
  let weight : α → ℝ≥0∞ := fun d => interfaceBudgetVerticalPhysicalWeight t L.1 d
  let represent (F : Finset α) : Prop :=
    ∃ X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L,
      interfaceBudgetLowerFiberVerticalDefects W L X = F
  let enc (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L) :
      {F : Finset α // represent F} :=
    ⟨interfaceBudgetLowerFiberVerticalDefects W L X, ⟨X, rfl⟩⟩
  have henc : Function.Injective enc := by
    intro X Y hXY
    apply Subtype.ext
    apply Subtype.ext
    have hF : interfaceBudgetLowerFiberVerticalDefects W L X =
        interfaceBudgetLowerFiberVerticalDefects W L Y :=
      congrArg Subtype.val hXY
    have hLower : X.1.1.lower = Y.1.1.lower := X.2.trans Y.2.symm
    have hXType : AxisTorusDefect n Θ₁ Θ₂ 2 X.1.1.lower.finalSurface =
        AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface :=
      congrArg (AxisTorusDefect n Θ₁ Θ₂ 2)
        (congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) X.2)
    have hYType : AxisTorusDefect n Θ₁ Θ₂ 2 Y.1.1.lower.finalSurface =
        AxisTorusDefect n Θ₁ Θ₂ 2 L.1.finalSurface :=
      congrArg (AxisTorusDefect n Θ₁ Θ₂ 2)
        (congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) Y.2)
    have hRawF : HEq X.1.1.verticalDefects Y.1.1.verticalDefects :=
      heq_finset_of_cast_eq hXType hYType
        X.1.1.verticalDefects Y.1.1.verticalDefects (by
          change cast (congrArg Finset hXType) X.1.1.verticalDefects =
            cast (congrArg Finset hYType) Y.1.1.verticalDefects
          exact hF)
    have hpatch : X.1.1.interface = Y.1.1.interface := by
      rw [X.1.1.interfaceIsPatch, Y.1.1.interfaceIsPatch]
      exact combineAxisDefectFamily_eq_of_heq X.1.1.lower Y.1.1.lower hLower
        X.1.1.verticalDefects Y.1.1.verticalDefects
        X.1.1.verticalSeparated Y.1.1.verticalSeparated hRawF
    have hhist : X.1.1 = Y.1.1 :=
      interfaceCompleteHistory_ext hLower hRawF hpatch
    exact hhist
  have hwt (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L) :
      interfacePositiveBudgetVerticalWeight t X.1.1 =
        ∏ d ∈ (enc X).1, weight d := by
    let hSurf := congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) X.2
    let htype := congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hSurf
    rw [interfaceBudgetVerticalFamilyWeight_eq t X.1.1]
    change (∏ d ∈ X.1.1.verticalDefects,
        ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess d : ℝ)))) =
      ∏ d ∈ cast (congrArg Finset htype) X.1.1.verticalDefects, weight d
    rw [castFinset_prod htype]
    apply Finset.prod_congr rfl
    intro d hd
    change ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess d : ℝ))) =
      interfaceBudgetVerticalPhysicalWeight t L.1 (cast htype d)
    rw [interfaceBudgetVerticalPhysicalWeight_eq, axisDefectExcess_cast hSurf]
  have hseparatedNorm
      (X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L) :
      AxisDefectFamilySeparated (interfaceBudgetLowerFiberVerticalDefects W L X) := by
    unfold interfaceBudgetLowerFiberVerticalDefects
    exact axisDefectFamilySeparated_cast
      (congrArg (fun K : twoStepHistory n Θ₁ Θ₂ φ hφ => K.finalSurface) X.2)
      X.1.1.verticalDefects X.1.1.verticalSeparated
  have hinj (F : Finset α) (hF : represent F) :
      Set.InjOn support (F : Set α) := by
    obtain ⟨X, hXF⟩ := hF
    have hsep := hseparatedNorm X
    have hXF : interfaceBudgetLowerFiberVerticalDefects W L X = F := hXF
    intro d hd e he hde
    have hdF : d ∈ interfaceBudgetLowerFiberVerticalDefects W L X := by
      rw [hXF]
      exact hd
    have heF : e ∈ interfaceBudgetLowerFiberVerticalDefects W L X := by
      rw [hXF]
      exact he
    by_contra hne
    let dRaw := interfaceBudgetLowerFiberRawVerticalDefect L X d
    have hdRaw : dRaw ∈ X.1.1.verticalDefects :=
      (interfaceBudgetLowerFiberRawVerticalDefect_mem L X d).mp hdF
    obtain ⟨q, hq⟩ := X.1.1.verticalNonempty dRaw hdRaw
    have hqD : q ∈ d.support := by
      rw [← interfaceBudgetLowerFiberRawVerticalDefect_support L X d]
      exact hq
    have hsd := Classical.choose_spec
      (interfacePositiveBudgetLower_verticalPhysicalState L.1 d)
    have hse := Classical.choose_spec
      (interfacePositiveBudgetLower_verticalPhysicalState L.1 e)
    rcases hsd with ⟨_, hsuppD, _⟩
    rcases hse with ⟨_, hsuppE, _⟩
    change interfaceBudgetVerticalPhysicalSupport L.1 d =
      interfaceBudgetVerticalPhysicalSupport L.1 e at hde
    have hSuppSet :
        quotientFiberDefectSupport Q (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 d) =
        quotientFiberDefectSupport Q (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 e) := by
      exact (quotientFiberDefectSupportFinset_coe_eq Q
          (interfaceLowerHistoryReference L.1)
          (interfaceBudgetVerticalPhysicalState L.1 d)).symm.trans
        ((congrArg (fun F : Finset (TransverseQuotientSites Q) =>
          (F : Set (TransverseQuotientSites Q))) hde).trans
          (quotientFiberDefectSupportFinset_coe_eq Q
            (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 e)))
    have hCastSupport := hsuppD.symm.trans (hSuppSet.trans hsuppE)
    have hAxisSupp := axisDefectSupportQuotient_injective
      (quotientSetCast_injective
        (axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂) hCastSupport)
    have hqE : q ∈ e.support := hAxisSupp ▸ hqD
    exact hsep d hdF e heF hne q hqD q hqE (Or.inl rfl)
  have hvalid (F : Finset α) (hF : represent F) :
      F.image support ∈ supportFamilies := by
    obtain ⟨X, hXF⟩ := hF
    have hXF : interfaceBudgetLowerFiberVerticalDefects W L X = F := hXF
    have hsep := hseparatedNorm X
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro D hD
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
      have hdF : d ∈ interfaceBudgetLowerFiberVerticalDefects W L X := by
        rw [hXF]
        exact hd
      let dRaw := interfaceBudgetLowerFiberRawVerticalDefect L X d
      have hdRaw : dRaw ∈ X.1.1.verticalDefects :=
        (interfaceBudgetLowerFiberRawVerticalDefect_mem L X d).mp hdF
      have hrawMem := interfacePositiveBudgetLower_verticalSupport_mem_physicalSupports
        X.1 dRaw hdRaw
      have hSupport : support d =
          interfaceBudgetVerticalPhysicalSupport X.1.1.lower dRaw := by
        simpa [support, dRaw, interfaceBudgetLowerFiberRawVerticalDefect,
          cast_cast] using
          (interfaceBudgetVerticalPhysicalSupport_cast L.1 X.1.1.lower X.2 dRaw)
      change interfaceBudgetVerticalPhysicalSupport L.1 d =
        interfaceBudgetVerticalPhysicalSupport X.1.1.lower dRaw at hSupport
      have hmem : interfaceBudgetVerticalPhysicalSupport L.1 d ∈ S :=
        hSupport.symm ▸ hrawMem
      simpa [support] using hmem
    · intro D hD E hE hDE x hx y hy hxy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE
      have hdF : d ∈ interfaceBudgetLowerFiberVerticalDefects W L X := by
        rw [hXF]
        exact hd
      have heF : e ∈ interfaceBudgetLowerFiberVerticalDefects W L X := by
        rw [hXF]
        exact he
      have hne : d ≠ e := by
        intro hde
        subst e
        exact hDE rfl
      let hQR := axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂
      have hsd := Classical.choose_spec
        (interfacePositiveBudgetLower_verticalPhysicalState L.1 d)
      have hse := Classical.choose_spec
        (interfacePositiveBudgetLower_verticalPhysicalState L.1 e)
      rcases hsd with ⟨_, hsuppD, _⟩
      rcases hse with ⟨_, hsuppE, _⟩
      change quotientFiberDefectSupport Q (interfaceLowerHistoryReference L.1)
          (interfaceBudgetVerticalPhysicalState L.1 d) =
        quotientSetCast hQR (axisDefectSupportQuotient d) at hsuppD
      change quotientFiberDefectSupport Q (interfaceLowerHistoryReference L.1)
          (interfaceBudgetVerticalPhysicalState L.1 e) =
        quotientSetCast hQR (axisDefectSupportQuotient e) at hsuppE
      let qA : TransverseQuotientSites
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2) :=
        cast (congrArg TransverseQuotientSites hQR).symm x
      let rA : TransverseQuotientSites
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2) :=
        cast (congrArg TransverseQuotientSites hQR).symm y
      have hxA : qA ∈ axisDefectSupportQuotient d := by
        have hxSet : x ∈ quotientFiberDefectSupport Q
            (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 d) := by
          change x ∈ quotientFiberDefectSupportFinset Q
            (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 d) at hx
          rw [← quotientFiberDefectSupportFinset_coe_eq]
          exact hx
        rw [hsuppD] at hxSet
        change x ∈ quotientSetCast hQR (axisDefectSupportQuotient d) at hxSet
        exact (quotientSetCast_mem_iff hQR _ _).mp hxSet
      have hyA : rA ∈ axisDefectSupportQuotient e := by
        have hySet : y ∈ quotientFiberDefectSupport Q
            (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 e) := by
          change y ∈ quotientFiberDefectSupportFinset Q
            (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 e) at hy
          rw [← quotientFiberDefectSupportFinset_coe_eq]
          exact hy
        rw [hsuppE] at hySet
        change y ∈ quotientSetCast hQR (axisDefectSupportQuotient e) at hySet
        exact (quotientSetCast_mem_iff hQR _ _).mp hySet
      have hxy' : quotientSqStarAdj
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2) qA rA := by
        have hxCast : cast (congrArg TransverseQuotientSites hQR) qA = x := by
          simp [qA]
        have hyCast : cast (congrArg TransverseQuotientSites hQR) rA = y := by
          simp [rA]
        rw [← hxCast, ← hyCast] at hxy
        exact (quotientSqStarAdj_cast hQR qA rA).mp hxy
      have hxyA := quotientAdj_to_axisAdj hxy'
      exact hsep d hdF e heF hne
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm qA)
        (by
          change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm qA) ∈ d.support
          exact hxA)
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm rA)
        (by
          change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm rA) ∈ e.support
          exact hyA)
        hxyA
  have hweightOnSupport (D : Finset (TransverseQuotientSites Q)) :
      (∑' d : {d : α // support d = D}, weight d.1) ≤
        quotientDefectActivity t Q (interfaceLowerHistoryReference L.1) (D : Set _) := by
    let encD : {d : α // support d = D} →
        {q : QuotientOneStepFiber Q (interfaceLowerHistoryReference L.1) //
          quotientFiberDefectSupport Q (interfaceLowerHistoryReference L.1) q =
            (D : Set (TransverseQuotientSites Q))} :=
      fun d => ⟨interfaceBudgetVerticalPhysicalState L.1 d.1, by
        rw [← quotientFiberDefectSupportFinset_coe_eq]
        exact congrArg (fun F : Finset (TransverseQuotientSites Q) =>
          (F : Set (TransverseQuotientSites Q))) d.2⟩
    have hencD : Function.Injective encD := by
      intro d e he
      apply Subtype.ext
      exact interfaceBudgetVerticalPhysicalState_injective L.1
        (congrArg Subtype.val he)
    have hweightD (d : {d : α // support d = D}) :
        weight d.1 = ENNReal.ofReal
          (quotientFiberBoltzmannWeight t Q (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 d.1)) := by
      rfl
    rw [quotientDefectActivity]
    calc
      _ = ∑' d : {d : α // support d = D},
          ENNReal.ofReal (quotientFiberBoltzmannWeight t Q
            (interfaceLowerHistoryReference L.1)
            (interfaceBudgetVerticalPhysicalState L.1 d.1)) := by
              apply tsum_congr
              intro d
              exact hweightD d
      _ ≤ ∑' q : {q : QuotientOneStepFiber Q (interfaceLowerHistoryReference L.1) //
          quotientFiberDefectSupport Q (interfaceLowerHistoryReference L.1) q = (D : Set _)},
          ENNReal.ofReal (quotientFiberBoltzmannWeight t Q
            (interfaceLowerHistoryReference L.1) q.1) := by
          exact ENNReal.tsum_comp_le_tsum_of_injective hencD
            (fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight t Q
              (interfaceLowerHistoryReference L.1) q.1))
      _ = quotientDefectActivity t Q (interfaceLowerHistoryReference L.1) (D : Set _) := by
          rfl
  have hgeneric := TiltedIsing.Impl.Sos.sosBudget_familySum_le_activityGas
    support weight supportFamilies represent hinj hvalid
  have hcompare :
      (∑' F : {F : Finset α // represent F}, ∏ d ∈ F.1, weight d) ≤
        physicalFirstBudgetSum t Q (interfaceLowerHistoryReference L.1) φ.1 (W : Set _) := by
    calc
      _ ≤ ∑ F ∈ supportFamilies,
          ∏ D ∈ F, (∑' d : {d : α // support d = D}, weight d.1) := hgeneric
      _ ≤ ∑ F ∈ supportFamilies,
          ∏ D ∈ F, quotientDefectActivity t Q (interfaceLowerHistoryReference L.1)
            (D : Set _) := by
          apply Finset.sum_le_sum
          intro F hF
          apply Finset.prod_le_prod'
          intro D hD
          exact hweightOnSupport D
      _ = physicalFirstBudgetSum t Q (interfaceLowerHistoryReference L.1)
          φ.1 (W : Set _) := by
          simp [physicalFirstBudgetSum, S, supportFamilies]
  calc
    _ = ∑' X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W L,
        ∏ d ∈ (enc X).1, weight d := by
          apply tsum_congr
          intro X
          exact hwt X
    _ ≤ ∑' F : {F : Finset α // represent F}, ∏ d ∈ F.1, weight d :=
      ENNReal.tsum_comp_le_tsum_of_injective henc
        (fun F => ∏ d ∈ F.1, weight d)
    _ ≤ _ := hcompare

end
end TiltedIsing.Impl.Interface

end

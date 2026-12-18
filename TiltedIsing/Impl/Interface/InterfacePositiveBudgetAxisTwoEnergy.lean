-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.AxisQuotientBridge
public import TiltedIsing.Impl.Tetris.PolymerTorus
public import TiltedIsing.Impl.Sos.StackCoverExcess
public import TiltedIsing.Impl.Sos.StackCoverQuotientEnergy
public import TiltedIsing.Impl.Sos.ActualLayerQuotientBridge
public import TiltedIsing.Impl.Lozenge.TorusLattice
public import TiltedIsing.Impl.Interface.FirstFiberBudgetPressure

/-! # Axis-two quotient energy bridge

The direction-two transverse quotient is the physical tilted square torus. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

private theorem axisTwoPeriodMap_eq_tiltedPeriodMap (n Θ₁ Θ₂ : ℕ+) :
    axisPeriodMap n Θ₁ Θ₂ 2 = tiltedTorusPeriodMap n := by
  apply AddMonoidHom.ext
  intro p
  rcases p with ⟨a, b⟩
  simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods,
    tiltedTorusPeriodMap] <;> constructor <;> ring

private def axisSubgroupCast {S T : AddSubgroup Square} (h : S = T)
    (p : S) : T := cast (congrArg (fun U : AddSubgroup Square => (U : Type _)) h) p

private theorem axisSubgroupCast_val {S T : AddSubgroup Square} (h : S = T)
    (p : S) : (axisSubgroupCast h p : T).1 = p.1 := by
  cases h
  rfl

private theorem axisAddMonoidHom_heq {S T : AddSubgroup Square} (h : S = T)
    (f : S →+ ℤ) (g : T →+ ℤ)
    (hfg : ∀ p : S, f p = g (axisSubgroupCast h p)) : HEq f g := by
  cases h
  apply heq_of_eq
  ext p
  exact hfg p

theorem axisTwoFiniteTransverseQuotient_eq_tiltedCarrier
    (n Θ₁ Θ₂ : ℕ+) :
    axisFiniteTransverseQuotient n Θ₁ Θ₂ 2 =
      tiltedTorusQuotientCarrier n Θ₁ Θ₂ := by
  unfold axisFiniteTransverseQuotient tiltedTorusQuotientCarrier
  have hperiods : (axisPeriodMap n Θ₁ Θ₂ 2).range = tiltedTorusPeriodSubgroup n := by
    apply AddSubgroup.ext
    intro x
    change (∃ p, axisPeriodMap n Θ₁ Θ₂ 2 p = x) ↔
      ∃ q, tiltedTorusPeriodMap n q = x
    have hmap := axisTwoPeriodMap_eq_tiltedPeriodMap n Θ₁ Θ₂
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, (congrArg (fun f : Square →+ Square => f p) hmap).symm.trans hp⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, (congrArg (fun f : Square →+ Square => f q) hmap).trans hq⟩
  rw [FiniteTransverseQuotient.mk.injEq]
  constructor
  · exact hperiods
  · apply axisAddMonoidHom_heq hperiods
    intro p
    let q := (axisPeriodRangeEquiv n Θ₁ Θ₂ 2).symm p
    have hp : axisPeriodMap n Θ₁ Θ₂ 2 q = p.1 := by
      exact congrArg Subtype.val
        ((axisPeriodRangeEquiv n Θ₁ Θ₂ 2).apply_symm_apply p)
    let r := (tiltedTorusPeriodEquiv n).symm (axisSubgroupCast hperiods p)
    have hr : tiltedTorusPeriodMap n r = p.1 := by
      calc
        tiltedTorusPeriodMap n r = (axisSubgroupCast hperiods p).1 := by
          change ((tiltedTorusPeriodEquiv n) r).1 = _
          exact congrArg Subtype.val ((tiltedTorusPeriodEquiv n).apply_symm_apply
            (axisSubgroupCast hperiods p))
        _ = p.1 := axisSubgroupCast_val hperiods p
    have hqr : q = r := by
      apply (axisPeriodMap_injective n Θ₁ Θ₂ 2)
      calc
        axisPeriodMap n Θ₁ Θ₂ 2 q = p.1 := hp
        _ = tiltedTorusPeriodMap n r := hr.symm
        _ = axisPeriodMap n Θ₁ Θ₂ 2 r := by
          exact (congrArg (fun f : Square →+ Square => f r)
            (axisTwoPeriodMap_eq_tiltedPeriodMap n Θ₁ Θ₂)).symm
    change cubeCoord (physicalPeriods n Θ₁ Θ₂ q) 2 =
      tiltedTorusHeightOffset n Θ₁ Θ₂ (axisSubgroupCast hperiods p)
    rw [hqr]
    simp [r, tiltedTorusHeightOffset, tiltedTorusOffsetSource,
      tiltedTorusPeriodEquiv, tiltedTorusPeriodMap, cubeCoord, physicalPeriods]
    ring

@[expose] def quotientHeightCast {Q R : FiniteTransverseQuotient} (h : Q = R)
    (H : QuotientPeriodicHeight Q) : QuotientPeriodicHeight R :=
  cast (congrArg QuotientPeriodicHeight h) H

@[expose] def quotientSetCast {Q R : FiniteTransverseQuotient} (h : Q = R)
    (D : Set (TransverseQuotientSites Q)) : Set (TransverseQuotientSites R) :=
  cast (congrArg (fun S : FiniteTransverseQuotient =>
    Set (TransverseQuotientSites S)) h) D

theorem quotientHeightCast_val {Q R : FiniteTransverseQuotient} (h : Q = R)
    (H : QuotientPeriodicHeight Q) : (quotientHeightCast h H).1 = H.1 := by
  cases h
  rfl

theorem quotientModification_cast {Q R : FiniteTransverseQuotient}
    (h : Q = R) (σ : Cube → Bool) (H : QuotientPeriodicHeight Q)
    (D : Set (TransverseQuotientSites Q))
    (hmod : IsQuotientModification Q σ H D) :
    IsQuotientModification R σ (quotientHeightCast h H) (quotientSetCast h D) := by
  cases h
  exact hmod

theorem quotientPreimageExcessOn_cast {Q R : FiniteTransverseQuotient}
    (h : Q = R) (σ : Cube → Bool) (D : Set (TransverseQuotientSites Q)) :
    quotientPreimageExcessOn Q σ D =
      quotientPreimageExcessOn R σ (quotientSetCast h D) := by
  cases h
  rfl

/-- For an actual direction-two defect, the finite quotient code excess is exactly its frozen
Ising energy drop. The support/value code is the modification support used by the finite torus
energy identity (§3.3.2 [`sec:interface-first-fiber`]; the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceAxisTwoDefectQuotientExcess_eq_isingEnergy_sub
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 φ) :
    (axisDefectQuotientExcess d : ℝ) =
      (TiltedIsing.isingEnergy n d.configuration : ℝ) -
        TiltedIsing.isingEnergy n φ := by
  rcases d.periodicBubbleFree with ⟨M, hcfg, hbubble⟩
  let h := axisQuotientHeight d
  have hspin : φ = sosSpin h := by
    calc
      φ = axisRotatedConfig 2 φ := by
        funext c
        rfl
      _ = sosSpin h := axisRotatedImage_eq_quotientGraph d
  have hφcfg : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    rw [← d.tetrisImage]
    exact tetris_mem_tiltedConfigs n Θ₁ Θ₂ M d.configuration hcfg 2
  have hSconfig : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    rw [← hspin]
    exact hφcfg
  have hheight (x : Square) :
      TiltedIsing.columnHeight (sosSpin h) x = h x := by
    rw [← charge_column_eq_columnHeight]
    exact charge_graphColumn (h x)
  have hgraph : IsGraphConfiguration (sosSpin h) := by
    intro x z
    rw [hheight]
    rfl
  let S : SosCylinderHeight n Θ₁ Θ₂ M := ⟨h, hSconfig, hgraph⟩
  let J := 2 * M + 5
  have hcut := interfaceVerticalCutoff_of_slab n Θ₁ Θ₂ M d.configuration
    (sosSpin h) hcfg hSconfig hgraph
  have hcut' : FiberTruncation S.1 J (column d.configuration) := by
    simpa [S, J, hheight] using hcut
  have himage : tetris 2 d.configuration = sosSpin S.1 := by
    simpa [S] using d.tetrisImage.trans hspin
  let I : InterfaceToSosFiber n Θ₁ Θ₂ M J S :=
    ⟨⟨⟨d.configuration, hcfg⟩, hbubble⟩, himage, hcut'⟩
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let R := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let H := axisQuotientPeriodicHeight d
  let D := axisDefectSupportQuotient d
  have hQR : Q = R := axisTwoFiniteTransverseQuotient_eq_tiltedCarrier n Θ₁ Θ₂
  let H' := quotientHeightCast hQR H
  let D' := quotientSetCast hQR D
  have hmod := quotientModification_cast hQR d.configuration H D
    (axisTorusDefect_quotientModification d)
  have href : H' = interfaceFirstFiberReferenceHeight M S := by
    apply Subtype.ext
    rw [quotientHeightCast_val hQR H, interfaceFirstFiberReferenceHeight_eq]
    rfl
  let q := interfaceToSosFiber_quotientEmbedding M J S I
  have hmodI : IsQuotientModification R d.configuration
      (interfaceFirstFiberReferenceHeight M S) D' := by
    rw [← href]
    exact hmod
  let qI : QuotientOneStepFiber R (interfaceFirstFiberReferenceHeight M S) :=
    ⟨d.configuration, ⟨hmodI.1, hmodI.2.1, hmodI.2.2.1⟩⟩
  have hq : q = qI := by
    apply Subtype.ext
    rfl
  have hsupport : quotientFiberDefectSupport R
      (interfaceFirstFiberReferenceHeight M S) q = D' := by
    rw [hq]
    exact quotientFiberDefectSupport_eq_of_modification R
      (interfaceFirstFiberReferenceHeight M S) d.configuration D' hmodI
  have hbridge := interfaceToSosFiber_quotientExcess_eq_interfaceExcess M J S I
  have hphysical : (quotientFiberExcess R (interfaceFirstFiberReferenceHeight M S) q : ℝ) =
      (TiltedIsing.isingEnergy n d.configuration : ℝ) - TiltedIsing.isingEnergy n φ := by
    simpa [interfaceToSosExcess, I, S, hspin] using hbridge
  have hcode : (axisDefectQuotientExcess d : ℝ) =
      (quotientFiberExcess R (interfaceFirstFiberReferenceHeight M S) q : ℝ) := by
    calc
      (axisDefectQuotientExcess d : ℝ) =
          (quotientPreimageExcessOn R d.configuration D' : ℝ) := by
        unfold axisDefectQuotientExcess
        change (quotientPreimageExcessOn Q d.configuration D : ℝ) = _
        exact congrArg (fun e : ℕ => (e : ℝ))
          (quotientPreimageExcessOn_cast hQR d.configuration D)
      _ = (quotientFiberExcess R
          (interfaceFirstFiberReferenceHeight M S) q : ℝ) := by
        rw [quotientFiberExcess, hq, quotientFiberDefectSupport_eq_of_modification
          R (interfaceFirstFiberReferenceHeight M S) d.configuration D' hmodI]
  rw [hcode]
  exact hphysical

end TiltedIsing.Impl.Interface

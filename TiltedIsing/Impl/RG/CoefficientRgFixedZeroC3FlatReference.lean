-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3Production
public import TiltedIsing.Impl.RG.CriticalFlowResizedReference
import TiltedIsing.Impl.RG.CoefficientRgReferenceChartCongruence
import TiltedIsing.Impl.RG.CriticalFlowNativeTunedSelection
import Mathlib.Tactic

/-! # Flat reference cancellation on the full-scale C3 member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51 TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

private theorem referenceSetup_geometry_eq (P Q : PhysicalDispersionSetup)
    (hD : P.D = Q.D) (hp : P.p0 = Q.p0)
    (hm : (P.s0.val : ℂ) * P.y.1 = (Q.s0.val : ℂ) * Q.y.1) (hv : P.y.2 = Q.y.2) :
    physicalDispersionPlusPoint P = physicalDispersionPlusPoint Q ∧
    physicalDispersionLinearCoefficient P = physicalDispersionLinearCoefficient Q := by
  cases P
  cases Q
  dsimp at hD hp hm hv
  subst hD
  subst hp
  simp only [physicalDispersionPlusPoint, physicalDispersionLinearCoefficient,
    physicalChartLinearCoefficient, physicalChartPosition]
  exact ⟨congrArg _ hm, by rw [hm, hv]⟩

/-- Match the reference geometry of the full-scale C3 member to an
eligible resize of a native chart at the same weights. The reference
transport preserves the product of scale and mass parameter, and keeps the
slope parameter fixed. The actual nonlinear C3 dispersion is used by the
production history. -/
theorem physicalPacketFive_c3FlatReference_of_externalInputs
    (E₀ : InfraredShellData) (F : TemperatureIndexedFamily (ℝ × ℝ))
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hPrinted : GMT17Proposition10Input) :
    ∃ S B r C : ℝ, 0 < S ∧ 0 < B ∧ 0 < r ∧ 0 < C ∧
      ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : C3FirstStepMember W support s b), s.val ≤ S → b ≤ B →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (t : ℝ), |t| ≤ r →
          ∀ j, |normalizedPureReferenceBeta (P.O i y) (fun _ => t) j| ≤
            C * |t| ^ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  obtain ⟨support, _, hSupport, _, select⟩ :=
    physicalPacketFive_nativeMemberWithJointRows_of_externalInputs F W hexistence hparity
  obtain ⟨S, r, C, hS, hr, hC, flat⟩ :=
    physicalPacketFour_flatReferenceCancellation_on_resizes_of_proposition10
      E₀ support hSupport hPrinted
  let ε : ConditionalRGDegreeParameter := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨s', b', P', hs', _, _⟩ := select ε S 1 hS one_pos
  refine ⟨s'.val / 2, b', r, C, half_pos s'.property, P'.hb, hr, hC, ?_⟩
  intro a s b P hs hb i y t ht j
  let u : PhysicalChartParameter := ((s.val / s'.val : ℝ) • y.val.1, y.val.2)
  have hRatio : s.val / s'.val ≤ 1 := (div_le_one₀ s'.property).mpr
    (hs.trans (by linarith [s'.property]))
  have hMass : (s.val : ℂ) * y.val.1 = (s'.val : ℂ) * u.1 := by
    dsimp [u]
    rw [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr s'.property.ne']
  have hNorm : physicalChartParameterNorm u ≤ physicalChartParameterNorm y.val := by
    unfold physicalChartParameterNorm
    apply Real.sqrt_le_sqrt
    gcongr
    change ‖(s.val / s'.val : ℝ) • y.val.1‖ ≤ ‖y.val.1‖
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg s.property.le s'.property.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hRatio
  let y' : DressedSourceParameter s'.val b' :=
    ⟨u, hNorm.trans (y.property.trans
      (mul_le_mul hb (hs.trans (by linarith [s'.property])) s.property.le P'.hb.le))⟩
  let D := P.O i y
  let O := P'.O i y'
  let base := physicalNativeShellChart (movingNativeChart O)
  have hcut : s.val ≤ base.shell.dStar.val := by
    change s.val ≤ O.shell.dStar.val / 2
    rw [(P'.chart i y').1]
    exact hs
  let E := criticalResizeCutoff base s hcut
  let G := sourceFastSetup (P.fast i) y
  let G' := sourceFastSetup (P'.fast i) y'
  have hD₀ : G.D = G'.D := by
    change (P.source i).toDressedDispersionSourceData.chart.D = kasteleynBareDispersion i.val
    rw [P.source_eq]
    rfl
  have hp₀ : G.p0 = G'.p0 := by
    change (P.source i).toDressedDispersionSourceData.chart.p 0 = kasteleynFamilyPoint i.val 0
    rw [P.source_eq]
    rfl
  obtain ⟨hp, hL⟩ := referenceSetup_geometry_eq G G' hD₀ hp₀ hMass rfl
  have hPlus (q : ℝ × ℝ) :
      linearDispersion D.shell 0 q = linearDispersion E.shell 0 q := by
    change linearDispersion D.shell 0 q = linearDispersion O.shell 0 q
    rw [(P.chart i y).2.2.2.1 q, (P'.chart i y').2.2.2.1 q]
    change physicalDispersionLinearPlus G q = physicalDispersionLinearPlus G' q
    simp only [physicalDispersionLinearPlus, hL]
  have hP : D.shell.p = E.shell.p := by
    funext w
    fin_cases w
    · change D.shell.p 0 = O.shell.p 0
      rw [show D.shell.p = _ from (P.chart i y).2.1,
        show O.shell.p = _ from (P'.chart i y').2.1]
      change Complex.equivRealProd (physicalDispersionPlusPoint G) =
        Complex.equivRealProd (physicalDispersionPlusPoint G')
      rw [hp]
    · change D.shell.p 1 = O.shell.p 1
      rw [D.opposite_zeros, O.opposite_zeros]
      congr 1
      rw [show D.shell.p = _ from (P.chart i y).2.1,
        show O.shell.p = _ from (P'.chart i y').2.1]
      exact congrArg Complex.equivRealProd hp
  have hDiff : D.shell.differential = E.shell.differential := by
    funext w
    apply ContinuousLinearMap.ext
    intro q
    change linearDispersion D.shell w q = linearDispersion E.shell w q
    fin_cases w
    · exact hPlus q
    · change linearDispersion D.shell 1 q = linearDispersion E.shell 1 q
      rw [D.linear_minus_reflection, E.linear_minus_reflection, hPlus]
  have hA : D.A = E.A := by
    apply ContinuousLinearEquiv.ext
    funext q
    change D.A q = O.A q
    rw [(P.chart i y).2.2.2.2.1 q, (P'.chart i y').2.2.2.2.1 q]
    change physicalDispersionCoordinateMap G q = physicalDispersionCoordinateMap G' q
    simp only [physicalDispersionCoordinateMap, physicalDispersionLinearPlus, hL]
  have hEq := normalizedPureReferenceBeta_eq_of_chartGeometry D E hP hDiff hA
    (P.chart i y).1 (P.outerProfile i y) (fun _ => t) j
  rw [show normalizedPureReferenceBeta (P.O i y) (fun _ => t) j = _ from hEq]
  exact flat W s' b' P' hs' i y' s hcut t ht j

end TiltedIsing.Impl.RG.Packet3

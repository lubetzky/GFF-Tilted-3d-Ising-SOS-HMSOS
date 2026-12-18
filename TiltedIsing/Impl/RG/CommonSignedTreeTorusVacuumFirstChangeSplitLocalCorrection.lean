-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePlanarMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeStencilSpectralMass
import all TiltedIsing.Impl.RG.GeneralFamilyMovingChartJoint
import Mathlib.Tactic

/-! # Common local Fourier data for the matched short rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped InnerProductSpace ContDiff

/-- On the common small chart class, the local corrections have
absolute Fourier series and compact support inside the Fourier seam.
The geometric scale and derivative caps are chosen before the chart. -/
theorem physicalVacuumLocalCorrection_data_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ cap I E : ℝ, 0 < cap ∧ 0 < I ∧ 0 < E ∧
    ∀ (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∀ (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
      (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ B →
      F.s₀ = s → S2PhysicalChart F z O →
      let P := sourceFastSetup F z
      let R := Real.sqrt 2 * (s.val * (2*I))
      ‖O.A.symm.toContinuousLinearMap‖ ≤ I ∧
      (∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E) ∧
      E * (2*I)^2 * O.shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * O.shell.dStar.val ≤ 1/16 ∧ R < Real.pi ∧
      ∀ (j i : Fin 2),
        let g := physicalTorusUVLocalCorrection P O j i
        Continuous g ∧ (∀ q, R < momentumNorm q → g q = 0) ∧
        Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation g (x.1,x.2)‖) := by
  obtain ⟨I, M₁, S, _, _, E, Q, hI, hM₁, hS, _, _, hE, hQ, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E)*(2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  let cap := min (min S 1) (min capD capJ)
  have hcap : 0 < cap := lt_min (lt_min hS one_pos) (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity))
  refine ⟨cap,I,4*E,hcap,hI,by positivity,?_⟩
  intro s hs
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
      x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧
      x.2.1.s₀ = s ∧ S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : X) := i.val.2.2.2
  let P (i : X) := sourceFastSetup i.val.2.1 i.val.2.2.1
  have hO (i : X) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (O i) := i.property.2.2.2
  have hscale (i : X) : (O i).shell.dStar = s := (hO i).1.trans i.property.2.2.1
  have hscale' (i : X) : infraredScale (O i).shell 0 = s.val := by
    simp [infraredScale,hscale i]
  have hbase (i : X) := hcharts i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (by rw [i.property.2.2.1]; exact hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
    i.val.2.2.1 (O i) (hO i)
  have hi (i : X) : ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I := (hbase i).1
  have hm (i : X) : ‖(O i).A.toContinuousLinearMap‖ ≤ M₁ := (hbase i).2.1
  have hD (i : X) (n : ℕ) (q : ℝ × ℝ) := (hbase i).2.2.1 n q
  have h2 (i : X) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 (O i).shell.D q‖ ≤ 4*E := by
    have h := hD i 0 q
    norm_num at h ⊢
    linarith
  have hsmall (i : X) : (O i).shell.dStar.val ≤ 1 ∧
      (4*E) * (2*I)^2 * (O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * (O i).shell.dStar.val ≤ 1/16 := by
    rw [hscale i]
    refine ⟨hs.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity : 0 < (4*E)*(2*I)^2)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (le_div_iff₀' (by positivity : 0 < 1+4*I)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP (i : X) : (P i).s0 = (O i).shell.dStar := (hO i).1.symm
  have hy (i : X) : physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val := by
    rw [congrArg Subtype.val (hO i).1]
    exact i.val.2.2.1.property.trans (mul_le_of_le_one_left i.val.2.1.s₀.property.le
      (i.val.2.1.bStar_small.trans (dressedSourceFastScale_spec i.val.2.1.source).2.2.2.2))
  have hχ (i : X) : (O i).shell.chi = honeycombShellCutoff := by
    rw [funext (hO i).2.2.2.2.2]
    change i.val.2.1.source.chart.chi = _
    rw [i.property.1]
    rfl
  have hseam (i : X) : Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi := by
    rw [hscale', ← hscale i]
    have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hnn : 0 ≤ (O i).shell.dStar.val * (2*I) :=
      mul_nonneg (O i).shell.dStar.property.le (mul_nonneg (by norm_num) hI.le)
    have hq := mul_le_mul_of_nonneg_right hsq hnn
    nlinarith [Real.pi_gt_three, (hsmall i).2.2, (O i).shell.dStar.property]
  have hctrl (i : X) (j w : Fin 2) :=
    physicalTorusUVLocalCorrection_control_of_chartBounds (P i) (O i) (hP i) (hy i)
      I (4*E) hI (by positivity) (hi i) (h2 i) (hsmall i).2.1 (hsmall i).2.2 j w
  have hloc (j : Fin 2) : ∀ i w,
      let R := Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I))
      let g := physicalTorusUVLocalCorrection (P i) (O i) j w
      R < Real.pi ∧ Continuous g ∧ (∀ q, R < momentumNorm q → g q = 0) ∧
        Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation g (x.1,x.2)‖) := by
    obtain ⟨A,R,hA,hR,hjet⟩ :=
      physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives O P honeycombShellCutoff
        honeycombShellCutoff_gevreyTwo hχ honeycombShellCutoff_zero hI hM₁ hE hQ hi hm hP hy hsmall hD j
    obtain ⟨L,a,hL,ha,hlattice⟩ :=
      physicalVacuumLocalCorrection_latticeData_of_rescaledJets O P j I A R hI hA hR hi
        (fun i => by simpa [infraredScale] using (hsmall i).1) hseam
        (fun i w => ⟨(hctrl i j w).1, fun q hq => by
          simpa only [hscale' i,hscale i] using ((hctrl i j w).2.1 hq).2⟩) hjet
    intro i w R₀ g
    have h := hlattice i w
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  intro F z O' w hW hB' hFs hO' P' R
  let i : X := ⟨⟨w,F,z,O'⟩,hW,hB',hFs,hO'⟩
  have hR : Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) = R := by rw [hscale' i]
  refine ⟨hi i,h2 i,(hsmall i).2.1,(hsmall i).2.2,hR ▸ hseam i,?_⟩
  intro j w g
  have h := (hloc j i w).2
  rw [hR] at h
  exact h

/-- A common seam margin and scale cap give the short rows their small
principal planar stencil remainder at both absorbed cutoffs. -/
theorem physicalVacuumPlanarStencil_selectCap_of_supportBound
    {B η seam : ℝ} (hB : 0 < B) (hη : 0 < η) (hseam : 0 < seam) :
    ∃ cap > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∀ {T : RGTorusShape} (y : Fin 3 → ℂ) (S : LastModeMovingCoordinates T y)
        (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights),
        S.family.source.chart = kasteleynFamilyChart w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol w →
        firstStepFamilyMovingSupportConstant S.family.source ≤ B →
        S.family.s₀ = s → S2PhysicalChart S.family S.member O →
        max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ + seam ≤ Real.pi →
        y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ j : Fin 2, ∃ U W : HexCoord → MeasureTheory.Lp ℂ 2 fatPatternMomentumMeasure,
          (∀ x, ‖U x‖ ≤ η/4) ∧ (∀ x, ‖W x‖ ≤ η/4) ∧
          ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight w d * y d *
            physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
            (if x = z then 1 else 0) + ⟪U x,W z⟫_ℂ := by
  obtain ⟨cap₀,I,E,hcap₀,hI,hE,hdata⟩ := physicalVacuumLocalCorrection_data_of_supportBound B hB
  let D := Real.sqrt 2 * (I+B)
  have hD : 0 < D := by unfold D; positivity
  let cap := min cap₀ (min (Real.pi/(2*B)) (min (seam / (2*(B+D))) (η*Real.pi/(8*D))))
  have hcap : 0 < cap := lt_min hcap₀ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨cap,hcap,?_⟩
  intro s hs T y S O w hw hmu hB' hFs hO hbare hy₀ hy₁ hy₂ j
  obtain ⟨hmap,hderiv,hDcap,hJcap,hRzero,hlocal⟩ :=
    hdata s (hs.trans (min_le_left _ _)) S.family S.member O w hw hB' hFs hO
  let R := D*s.val
  have hR : 0 < R := mul_pos hD s.property
  have hsO : O.shell.dStar.val = s.val := congrArg Subtype.val (hO.1.trans hFs)
  have hsmall : B*s.val < Real.pi := by
    have hx := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [Real.pi_pos]
  have hBscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ B*s.val := by
    rw [hFs]
    exact mul_le_mul_of_nonneg_right hB' s.property.le
  have hroots (fl : Fin 2) :
      momentumNorm (physicalTorusChartDifference (if fl = 0 then liquidRootPlus w else liquidRootMinus w)
        (O.shell.p fl)) ≤ R := by
    refine (physicalVacuumFirstChange_bareZeroDisplacement_le S.family S.member O hO
      w hw (B*s.val) hsmall hBscale fl).trans ?_
    change Real.sqrt 2 * (B*s.val) ≤ Real.sqrt 2 * (I+B)*s.val
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hI.le) s.property.le) (Real.sqrt_nonneg _)
  have hsize : Real.sqrt 2 * I * O.shell.dStar.val ≤ R := by
    rw [hsO]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB.le)
      (Real.sqrt_nonneg _)) s.property.le
  let P := sourceFastSetup S.family S.member
  have hzero : physicalDispersionAdaptedCutoff P 0 ≠ 0 := by
    have h := S.family.toSmall.plusCutoff_one_nearCenter S.member (0 : ℝ × ℝ)
      (by rw [show momentumNorm (0 : ℝ × ℝ) = 0 by norm_num [momentumNorm]]
          exact le_min zero_le_one (div_nonneg S.family.s₀.property.le
            (mul_nonneg (by norm_num) (dressedSourceChartControl S.family.source).matrixBound_pos.le)))
    change physicalDispersionAdaptedCutoff P 0 = 1 at h
    rw [h]
    exact one_ne_zero
  have hinside (fl : Fin 2) : ‖O.shell.p fl‖ + R < Real.pi := by
    let root := if fl = 0 then liquidRootPlus w else liquidRootMinus w
    have hp : Complex.equivRealProd (S.family.source.chart.p fl) = root := by
      rw [hw]
      dsimp only [kasteleynFamilyChart,kasteleynFamilyPoint,root]
      split <;> ext <;> simp [Complex.equivRealProd,physicalPlaneToComplex]
    have hm := movingPoint_add_mem_staticBall S.family S.member fl 0 hzero
    rw [add_zero,hp,(congrFun hO.2.1 fl).symm] at hm
    have hmove := hm.trans hBscale
    have hroot : ‖root‖ ≤ max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ := by
      unfold root
      split <;> first | exact le_max_left _ _ | exact le_max_right _ _
    have hn : ‖O.shell.p fl‖ ≤ B*s.val + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ :=
      (norm_le_norm_sub_add _ root).trans (add_le_add hmove hroot)
    have hb := (le_div_iff₀ (show 0 < 2*(B+D) by positivity)).mp
      (hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    dsimp only [R] at *
    nlinarith only [hn,hb,hbare,hseam]
  have hmass : Real.sqrt (16*R^2/(2*Real.pi)^2) ≤ η/4 := by
    have h := (le_div_iff₀ (show 0 < 8*D by positivity)).mp
      (hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [show 16*R^2/(2*Real.pi)^2 = (2*R/Real.pi)^2 by ring,
      Real.sqrt_sq (by positivity)]
    apply (div_le_iff₀ Real.pi_pos).mpr
    dsimp only [R]
    nlinarith only [h]
  obtain ⟨U,W,hU,hW,heq⟩ := physicalVacuumFirstChange_planarLeftStencil_gram_of_chartBounds
    S O hO j w hy₀ hy₁ hy₂ hmu hRzero (fun i => (hlocal j i).1)
    (fun i => (hlocal j i).2.1) (fun i => (hlocal j i).2.2)
    I E R hI hE.le hR.le hmap hderiv hDcap hJcap hsize
    (by simpa using hroots 0) (by simpa using hroots 1) hinside
  exact ⟨U,W,fun x => (hU x).trans hmass,fun x => (hW x).trans hmass,heq⟩

end TiltedIsing.Impl.RG.Packet3


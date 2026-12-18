-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumLineMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalJets
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # The absorbed line and Fourier mass caps on a common moving chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal ContDiff

/-- A single small outer scale gives the pressure-small Fourier mass
and the spatial line cap for the two absorbed covariances. The line cap
is independent of the torus, twist and source images. -/
theorem vacuumPlanarAbsorbedChartMass_of_supportBound
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ m G : ℝ, 0 ≤ m ∧ m ≤ p/320 ∧ 0 ≤ G ∧
      ∀ (weight : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
        (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C),
        F.source.chart = kasteleynFamilyChart weight →
        firstStepFamilyMovingSupportConstant F.source ≤ B →
        F.s₀ = s → S2PhysicalChart F z O →
        (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
        (∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w)
          (volume.prod volume)) ∧
        (∀ j w, ((2*Real.pi)^2)⁻¹ *
          (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w q‖
            ∂(volume.prod volume)) ≤ m) ∧
        (∀ j x, (∑' y, vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow F z O j)
          x y) ≤ ENNReal.ofReal G) := by
  obtain ⟨I,A,sCap,_,_,E,Q,hI,hA,hsCap,_,_,hE,hQ,hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ)/((4*E)*(2*I)^2)
  let capJ := (1/16 : ℝ)/(1+4*I)
  let capM := (p/320)/(256*I^2)
  let cap := min (min sCap 1) (min capD (min capJ capM))
  have hcap : 0 < cap := lt_min (lt_min hsCap one_pos)
    (lt_min (by dsimp [capD]; positivity) (lt_min (by dsimp [capJ]; positivity)
      (by dsimp [capM]; positivity)))
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  let X := {x : (weight : LiquidHoneycombWeights) × (F : DressedDispersionSourceFastFamily) ×
      (z : DressedSourceParameter F.s₀.val F.bStar) × AdaptedInfraredCutoffData ×
        FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧ x.2.1.s₀ = s ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2.1 ∧
    ∀ t, x.2.2.2.2.covariance.kernel x.2.2.1 t = dressedSourceFastSpatialMatrixElement x.2.1 x.2.2.1 t}
  let F (i : X) := i.val.2.1
  let z (i : X) := i.val.2.2.1
  let P (i : X) := sourceFastSetup (F i) (z i)
  let O (i : X) := i.val.2.2.2.1
  let K (i : X) := i.val.2.2.2.2
  have hsCap' := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs₁ := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hO (i : X) : S2PhysicalChart (F i) (z i) (O i) := i.property.2.2.2.1
  have hscale (i : X) : (O i).shell.dStar = s := (hO i).1.trans i.property.2.2.1
  have hscale' (i : X) : infraredScale (O i).shell 0 = s.val := by simp [infraredScale,hscale i]
  have hbase (i : X) := hcharts i.val.1 (F i) i.property.1 i.property.2.1
    (by change (F i).s₀.val ≤ sCap; rw [i.property.2.2.1]; exact hsCap') (z i) (O i) (hO i)
  have hI' (i : X) : ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I := (hbase i).1
  have hD (i : X) (n : ℕ) (q : ℝ × ℝ) := (hbase i).2.2.1 n q
  have hD₂ (i : X) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 (O i).shell.D q‖ ≤ 4*E := by
    have h := hD i 0 q
    norm_num at h ⊢
    linarith
  have hsmall (i : X) : (O i).shell.dStar.val ≤ 1 ∧
      (4*E)*(2*I)^2*(O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I)*(O i).shell.dStar.val ≤ 1/16 := by
    rw [hscale i]
    refine ⟨hs₁, (le_div_iff₀' (by positivity : 0 < (4*E)*(2*I)^2)).mp
      (hs.trans ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    exact (le_div_iff₀' (by positivity : 0 < 1+4*I)).mp
      (hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hP (i : X) : (P i).s0 = (O i).shell.dStar := (hO i).1.symm
  have hz (i : X) : physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val := by
    rw [congrArg Subtype.val (hO i).1]
    exact (z i).property.trans (mul_le_of_le_one_left (F i).s₀.property.le
      ((F i).bStar_small.trans (dressedSourceFastScale_spec (F i).source).2.2.2.2))
  have hχ (i : X) : (O i).shell.chi = honeycombShellCutoff := by
    rw [funext (hO i).2.2.2.2.2]
    change (F i).source.chart.chi = _
    rw [i.property.1]
    rfl
  have hctrl (i : X) (j w : Fin 2) :=
    physicalTorusUVLocalCorrection_control_of_chartBounds (P i) (O i) (hP i) (hz i)
      I (4*E) hI (by positivity) (hI' i) (hD₂ i) (hsmall i).2.1 (hsmall i).2.2 j w
  have hline (j : Fin 2) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (i : X) (x : HexVertex),
      let f := physicalVacuumNativeLatticeRow (F i) (z i) (O i) j
      Summable (fun y => ‖f y‖) ∧ (∑' y, vacuumPlanarAbsorbedLine f x y) ≤ ENNReal.ofReal G := by
    obtain ⟨A',B',hA',hB',hjet⟩ :=
      physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives O P honeycombShellCutoff
        honeycombShellCutoff_gevreyTwo hχ honeycombShellCutoff_zero hI hA hE hQ hI'
        (fun i => (hbase i).2.1) hP hz hsmall hD j
    exact vacuumPlanarAbsorbedLine_mass_of_rescaledJets F z O s.val s.property hs₁ hscale'
      K (fun i => i.property.2.2.2.2) j I A' B' hI hA' hB' hI'
      (fun i w => ⟨(hctrl i j w).1, fun q hq => by
        simpa only [infraredScale, pow_zero, div_one] using ((hctrl i j w).2.1 hq).2⟩) hjet
  obtain ⟨G₀,hG₀,hrow₀⟩ := hline 0
  obtain ⟨G₁,hG₁,hrow₁⟩ := hline 1
  let m := 256*I^2*s.val
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg I)) s.property.le
  refine ⟨m,max G₀ G₁,hm,?_,hG₀.trans (le_max_left _ _),?_⟩
  · exact (le_div_iff₀' (by positivity : 0 < 256*I^2)).mp
      (hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  · intro weight F' z' O' K' hc hB' hFs hs2 hK
    let i : X := ⟨⟨weight,F',z',O',K'⟩,hc,hB',hFs,hs2,hK⟩
    have hmass (j w : Fin 2) := vacuumPlanar_localCorrection_mass_le_of_chartBounds
      (P i) (O i) (hP i) (hz i) I (4*E) hI (by positivity) (hI' i) (hD₂ i)
      (hsmall i).2.1 (hsmall i).2.2 j w
    refine ⟨fun j w => (hmass j w).1, ?_, ?_⟩
    · intro j w
      have hi : ((2*Real.pi)^2)⁻¹ ≤ (1 : ℝ) := by
        apply inv_le_one_of_one_le₀
        nlinarith [Real.pi_gt_three]
      refine (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hi).trans ?_
      simpa only [hscale i] using (hmass j w).2
    · intro j x
      fin_cases j
      · exact (hrow₀ i x).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · exact (hrow₁ i x).2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end TiltedIsing.Impl.RG.Packet3


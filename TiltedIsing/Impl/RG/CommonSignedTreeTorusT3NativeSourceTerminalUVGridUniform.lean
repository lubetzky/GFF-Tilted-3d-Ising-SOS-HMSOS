-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVGridMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
import Mathlib.Tactic

/-! # Common smooth terminal receiving budget on physical members -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51
open scoped ContDiff

/-- One receiving mass and rate work at every sufficiently small member
scale. The scale is included in the chart family used for the uniform jet
bounds, so the receiving mass can enter the scale selection. -/
theorem physicalT3_terminalUVSmooth_gridRow_uniform_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ cap L a : ℝ, 0 < cap ∧ 0 < L ∧ 0 < a ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ cap →
        S2PhysicalChart F z O →
        ∀ flavor (T : RGTorusShape) y a', 0 ≤ a' → a' ≤ a * Real.sqrt F.s₀.val →
          firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a'
            (torusFirstStepMovingPeriodicRow T y (fun k =>
              let q := physicalTorusChartDifference k (O.shell.p flavor)
              (adaptedInfraredCutoff O 0 q : ℂ) /
                (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup F z) flavor q))) ≤ L := by
  obtain ⟨I, M₁, S, _, _, E, Q, hI, hM₁, hS, _, _, hE, hQ, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E)*(2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  let cap := min (min S 1) (min capD capJ)
  have hcap : 0 < cap := lt_min (lt_min hS one_pos) (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity))
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
      x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧
      x.2.1.s₀.val ≤ cap ∧ S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : X) := i.val.2.2.2
  let P (i : X) := sourceFastSetup i.val.2.1 i.val.2.2.1
  have hO (i : X) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (O i) := i.property.2.2.2
  have hscale (i : X) : (O i).shell.dStar = i.val.2.1.s₀ := (hO i).1
  have hscale' (i : X) : infraredScale (O i).shell 0 = i.val.2.1.s₀.val := by
    simp [infraredScale,hscale i]
  have hbase (i : X) := hcharts i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (i.property.2.2.1.trans ((min_le_left _ _).trans (min_le_left _ _)))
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
    have hs := i.property.2.2.1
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
  have hJet (i : X) := physicalT3_nativeUVJetCorrection_le_of_chartBounds (O i) (P i)
    (hP i) I (4 * E) hI (by positivity) (hi i) (h2 i) (hsmall i).2.1 (hsmall i).2.2 (hy i)
  obtain ⟨L,a,hL,ha,hrow⟩ :=
    physicalT3_terminalUVSmooth_gridRow_of_scaledHigherDerivatives O P honeycombShellCutoff
      honeycombShellCutoff_gevreyTwo hχ honeycombShellCutoff_zero
      hI hM₁ hE hQ hi hm hP hy hsmall hD hseam hJet
  refine ⟨cap,L,a,hcap,hL,ha,?_⟩
  intro w F z O₀ hchart hsupport hF hPhysical flavor T y a' ha' haRate
  let i : X := ⟨⟨w, F, z, O₀⟩, hchart, hsupport, hF, hPhysical⟩
  exact hrow i flavor T y a' ha' (by rw [hscale' i]; exact haRate)

/-- A prescribed restart degree fits the smooth UV receiving budget once
the scale is selected below a cap computed from the exterior
mass ceiling and the common receiving mass. -/
theorem physicalT3_terminalUVSmooth_gridRow_restart_of_supportBound
    {W : CoefficientRgCompactLiquidWeightSet} {support extBound ρ p : ℝ}
    (hSupport : 0 < support) (hExt : 0 < extBound) (hρ : 0 < ρ) (hp : 0 < p) :
    ∃ cap L a : ℝ, 0 < cap ∧ 0 < L ∧ 0 < a ∧
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → P.C.externalMass ≤ extBound →
        32 * L * P.C.externalMass * ρ * Real.sqrt s.val * (4 * Real.exp 4) ≤ p ∧
        ∀ (i : W.weights) (z : DressedSourceParameter s.val b) flavor (T : RGTorusShape) y a',
          0 ≤ a' → a' ≤ a * Real.sqrt s.val →
          firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a'
            (torusFirstStepMovingPeriodicRow T y (fun k =>
              let q := physicalTorusChartDifference k ((P.O i z).shell.p flavor)
              (adaptedInfraredCutoff (P.O i z) 0 q : ℂ) /
                (1 + physicalT3NativeUVJetCorrection (P.O i z)
                  (sourceFastSetup (P.fast i) z) flavor q))) ≤ L := by
  obtain ⟨c, L, a, hc, hL, ha, hRow⟩ :=
    physicalT3_terminalUVSmooth_gridRow_uniform_of_supportBound support hSupport
  let M := 32 * L * extBound * ρ * (4 * Real.exp 4)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min c ((p / M)^2), L, a, lt_min hc (by positivity), hL, ha, ?_⟩
  intro s b P hs hext
  have hsqrt : Real.sqrt s.val ≤ p / M :=
    (Real.sqrt_le_iff).2 ⟨(div_pos hp hM).le, hs.trans (min_le_right _ _)⟩
  constructor
  · calc
      _ ≤ 32 * L * extBound * ρ * Real.sqrt s.val * (4 * Real.exp 4) := by
        gcongr
      _ = Real.sqrt s.val * M := by dsimp only [M]; ring
      _ ≤ p := (le_div_iff₀ hM).mp hsqrt
  · intro i z flavor T y a' ha' hRate
    exact hRow i.val (P.fast i) z (P.O i z) rfl (P.support_eq i).le
      (hs.trans (min_le_left _ _)) (P.chart i z) flavor T y a' ha' hRate

end TiltedIsing.Impl.RG.Packet3

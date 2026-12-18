-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Shell
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerUniformShell
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgSmallOuterComplexShellJets
import TiltedIsing.Impl.RG.CriticalFlowComplexCurvature
import all TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterComplexShell
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Pointwise bounds for the physical running marked lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ContDiff

/-- The same full complex-history multiplier supplies the pointwise
line reserve used by the native source merger. -/
theorem physicalT2_runningPairingBudgets_of_supportBound
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ cap η κ Ci Cg Cp : ℝ,
      0 < cap ∧ 0 < η ∧ 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ bound → F.s₀.val ≤ cap →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          ∀ j (h : Hist j), (∀ k, ‖(h k).2‖ ≤ η) →
            let D := physicalKernelChart (movingNativeChart O) false
            let s := infraredScale D.shell j
            let g := D.pair h
            SourceRGShellBounds (physicalNativeShellChart (movingNativeChart O)) j κ Ci Cg
              (D.mult j h) ∧
            (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
              Cp * s^(1 + (a.1.2.order + b.1.2.order))) := by
  obtain ⟨I,J,S,_,_,E,Q,hI,hJ,hS,_,_,hE,hQ,hPhysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound bound hbound
  let Index := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ bound ∧ x.2.1.s₀.val ≤ S ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let D (i : Index) := physicalNativeShellChart (movingNativeChart i.val.2.2.2)
  have hChart (i : Index) := hPhysical i.val.1 i.val.2.1 i.property.1 i.property.2.1
    i.property.2.2.1 i.val.2.2.1 i.val.2.2.2 i.property.2.2.2
  have hScale (i : Index) : (D i).shell.dStar.val = i.val.2.2.2.shell.dStar.val/2 := rfl
  have hDeriv (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n+2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2 := by
    refine ((hChart i).2.2.1 n q).trans ?_
    rw [hScale]
    have hs := i.val.2.2.2.shell.dStar.property
    gcongr
    linarith
  obtain ⟨Er,Qr,hEr,hQr,hRem⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (D i).shell) hE hQ (by positivity : 0 ≤ 2*max I 1) hDeriv
  obtain ⟨α,t,A,B,hα,hαquarter,ht,hA,hB,hJets⟩ := coefficientRgSmallOuterComplexShell_uniformJets
    D TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
    hJ hI hEr hQr (fun i => (hChart i).2.1) (fun i => (hChart i).1) hRem
  obtain ⟨κ,Ci,Cg,Cp,hκ,hCi,hCg,hCp,hPair⟩ :=
    sourceRGShellPairing_mergerBounds_of_rescaledJets I A B hI hA hB
  let cap := min S (min t 1)
  have hcap : 0 < cap := lt_min hS (lt_min ht one_pos)
  refine ⟨cap,α,κ,Ci,Cg,Cp,hcap,hα,hκ,hCi,hCg,hCp,?_⟩
  intro w F hw hF hcapF z O hO j hist hHist D₀ s g
  let i : Index := ⟨⟨w,F,z,O⟩,hw,hF,hcapF.trans (min_le_left _ _),hO⟩
  let ratios := physicalShellRatio hist
  let g₀ := criticalComplexShells (D i) ratios false j
  have hs : 0 < s := div_pos (D i).shell.dStar.property (by positivity)
  have hsf : (D i).shell.dStar.val = F.s₀.val/2 := by
    rw [hScale i, hO.1]
  have hst : (D i).shell.dStar.val ≤ min t 1 := by
    rw [hsf]
    exact (show F.s₀.val/2 ≤ F.s₀.val by linarith [F.s₀.property]).trans
      (hcapF.trans (min_le_right _ _))
  have hRat (k : ℕ) : ‖ratios k‖ ≤ α := by
    by_cases hk : k ≤ j
    · simpa only [ratios,physicalShellRatio,dite_eq_left hk] using
        (hHist ⟨k,Nat.lt_succ_of_le hk⟩)
    · simp [ratios,physicalShellRatio,hk,hα.le]
  have hμ : ‖(s : ℂ) / criticalComplexCumulativeNormalization ratios (j-1)‖ ≤ t := by
    obtain ⟨_,h⟩ := criticalComplexShell_ratio_le_gain (D i) ratios (ε := 1/4)
      (by norm_num) (by norm_num) (fun k => (hRat k).trans hαquarter) j
    have hr : runningCurvatureGain (D i).shell 0 (1/4) j =
        (D i).shell.dStar.val * (2/3 : ℝ)^j := by
      unfold runningCurvatureGain
      rw [← runningCurvatureRatio_eq_rpow (by norm_num : (1/4 : ℝ) < 1)]
      norm_num [runningCurvatureRatio,infraredScale]
      rw [div_eq_mul_inv,← inv_pow]
      norm_num
    rw [hr] at h
    exact h.trans ((mul_le_of_le_one_right (D i).shell.dStar.property.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (hst.trans (min_le_left _ _)))
  have hjet (w : Fin 2) : ContDiff ℝ ∞ (shellRescaledMultiplier (g₀ w) s) ∧
      ShellRescaledGevreyJets (g₀ w) s A B := by
    unfold ShellRescaledGevreyJets
    have hh := (hJets i j w (ratios j) _ (hRat j) hμ).1
    have hfull := coefficientRgComplexShells_rescaled (D i) ratios false j w
    dsimp only [Bool.false_eq_true,ite_false] at hfull
    change shellRescaledMultiplier (g₀ w) s = _ at hfull
    rw [hfull]
    exact hh
  have hsupp (w : Fin 2) : Function.support (g₀ w) ⊆ adaptedInfraredMomentumAnnulus (D i) j :=
    jetWickAdaptedRunningMultiplier_support (D i) j w _ _ _ false
  obtain ⟨hBounds,hpoint⟩ := hPair (D i) j g₀ (hChart i).1
    ((infraredScale_le_dStar _ _).trans (hst.trans (min_le_right _ _))) (fun w => contDiff_of_shellRescaledMultiplier hs (hjet w).1)
    hsupp (fun w => (hjet w).2)
  exact ⟨hBounds,hpoint⟩

end TiltedIsing.Impl.RG.Packet3

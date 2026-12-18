-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterComplexShell
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Uniform shell control of the physical native running covariance

The native chart carries the full dressed multiplier. Moving to half
the outer scale preserves the scaled dispersion-derivative majorant.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

/-- The physical native shell satisfies the primitive lattice bounds
on a complex history ball. The radius, cutoff ceiling, Gram and line
constants precede the weights, charts, parameters and history length. -/
theorem physicalNativeRunningShells_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ I S η κ c₁ cΓ : ℝ,
      0 < I ∧ 0 < S ∧ 0 < η ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          ∀ j (h : ConditionalRenormalizedTreesHistoryCoordinates j),
            (∀ k, ‖(h k).2‖ ≤ η) →
            let D := physicalNativeShellChart (movingNativeChart O)
            ‖jetAdaptedMomentumInverse D‖ ≤ 2*I ∧
            ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi ∧
            SourceRGShellBounds D j κ c₁ cΓ (criticalComplexShells D (physicalShellRatio h) false j) := by
  obtain ⟨I, M, S, _, _, E, Q, hI, hM, hS, _, _, hE, hQ, hphysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let Index := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧ x.2.1.s₀.val ≤ S ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : Index) := i.val.2.2.2
  let D (i : Index) := physicalNativeShellChart (movingNativeChart (O i))
  have hchart (i : Index) := hphysical i.val.1 i.val.2.1 i.property.1 i.property.2.1
    i.property.2.2.1 i.val.2.2.1 (O i) i.property.2.2.2
  have hscale (i : Index) : (D i).shell.dStar.val = (O i).shell.dStar.val / 2 := rfl
  have hDisp (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n+2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2 := by
    have hs := (O i).shell.dStar.property
    refine ((hchart i).2.2.1 n q).trans ?_
    rw [hscale]
    gcongr
    linarith
  obtain ⟨η, S₁, κ, c₁, cΓ, _, hη, hS₁, hκ, hc₁, hcΓ, _, hbounds⟩ :=
    coefficientRgSmallOuterComplexShells_uniform_of_scaledHigherDerivatives D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
      hM hI hE hQ (fun i => (hchart i).2.1) (fun i => (hchart i).1) hDisp
  let S₂ := Real.pi / (8 * I)
  have hS₂ : 0 < S₂ := div_pos Real.pi_pos (by positivity)
  refine ⟨I, min S (min S₁ S₂), η, κ, c₁, cΓ,
    hI, lt_min hS (lt_min hS₁ hS₂), hη, hκ, hc₁, hcΓ, ?_⟩
  intro w F hw hsupport hs z O' hO j h hhist
  let i : Index := ⟨⟨w, F, z, O'⟩, hw, hsupport, hs.trans (min_le_left _ _), hO⟩
  have houter : (O i).shell.dStar.val = F.s₀.val := congrArg Subtype.val hO.1
  have hs₁ : (D i).shell.dStar.val ≤ S₁ := by
    rw [hscale, houter]
    exact (show F.s₀.val / 2 ≤ F.s₀.val by linarith [F.s₀.property]).trans
      (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hInv := (jetAdaptedMomentumInverse_norm_le (D i)).trans
    (mul_le_mul_of_nonneg_left (hchart i).1 (by norm_num))
  have hs₂ := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hπ : (2 * I) * (4 * infraredScale (D i).shell j) < Real.pi := by
    have ht := infraredScale_le_dStar (D i).shell j
    rw [hscale, houter] at ht
    have h := (le_div_iff₀ (show 0 < 8*I by positivity)).mp hs₂
    have hprod := mul_le_mul_of_nonneg_left ht hI.le
    nlinarith [Real.pi_pos]
  have hsmall (k : ℕ) : ‖physicalShellRatio h k‖ ≤ η := by
    by_cases hk : k ≤ j
    · simpa only [physicalShellRatio, dite_eq_left hk] using hhist ⟨k,Nat.lt_succ_of_le hk⟩
    · simp [physicalShellRatio, hk, hη.le]
  have hmargin := (mul_le_mul_of_nonneg_right hInv (by
    have hpos := div_pos (D i).shell.dStar.property (by positivity : 0 < (2 : ℝ)^j)
    exact mul_nonneg (by norm_num) hpos.le)).trans_lt hπ
  exact ⟨hInv, hmargin, (hbounds i hs₁ (physicalShellRatio h) hsmall j).1⟩

end TiltedIsing.Impl.RG.Packet3


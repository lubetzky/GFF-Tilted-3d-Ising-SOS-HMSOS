-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCurvatureShells
public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
public import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterComplexShell
import TiltedIsing.Impl.RG.CoefficientRgComplexReferencePrefix
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Full and linear covariances on resized charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

/-- The native full, linear, and curvature covariances have common primitive
shell reserves. The curvature carries the native scale and a geometric
gain. The same reserves give quadratic smallness of the canonical reference
ratios. All constants are chosen before the member and depth
(§5.4.2 [`sec:critical-flow`]). -/
theorem physicalPacketFour_curvatureShells_on_resizes (support : ℝ) (hsupport : 0 < support) :
    ∃ a S κ c₁ cΓ γ r B : ℝ,
      0 < a ∧ 0 < S ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < γ ∧ 0 < r ∧ 0 < B ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          (∀ (l : ℕ → ℂ) (e : ℝ), 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ j, ‖criticalComplexScalarHistory D l j‖ ≤ B * e ^ 2) ∧
          ∀ (z : ℕ → ℂ), (∀ k, ‖z k‖ ≤ a) → ∀ j,
            let g := criticalComplexShells D z false j
            let g₀ := criticalComplexShells D z true j
            let μ := (infraredScale D.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)
            SourceRGShellBounds D j κ c₁ cΓ g ∧
            SourceRGShellBounds D j κ c₁ cΓ g₀ ∧
            SourceRGShellBounds D j κ c₁ γ (fun w q => (‖μ‖ : ℂ)⁻¹ * (g w q - g₀ w q)) ∧
            0 < ‖μ‖ ∧ ‖μ‖ ≤ D.shell.dStar.val * (2 / 3 : ℝ) ^ j := by
  obtain ⟨I, M, T, _, _, E, Q, hI, hM, hT, _, _, hE, hQ, hphysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let base (O : AdaptedInfraredCutoffData) := physicalNativeShellChart (movingNativeChart O)
  let Index := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × (O : AdaptedInfraredCutoffData) ×
        {cut : {x : ℝ // 0 < x} // cut.val ≤ (base O).shell.dStar.val} //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ support ∧ x.2.1.s₀.val ≤ T ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2.1}
  let O (i : Index) := i.val.2.2.2.1
  let cut (i : Index) := i.val.2.2.2.2
  let D (i : Index) := criticalResizeCutoff (base (O i)) (cut i).val (cut i).property
  have hchart (i : Index) := hphysical i.val.1 i.val.2.1 i.property.1 i.property.2.1
    i.property.2.2.1 i.val.2.2.1 (O i) i.property.2.2.2
  have hScale (i : Index) : (D i).shell.dStar.val ≤ (O i).shell.dStar.val :=
    (cut i).property.trans (show (O i).shell.dStar.val / 2 ≤ (O i).shell.dStar.val by
      linarith only [(O i).shell.dStar.property])
  have hDisp (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n + 2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n + 2) : ℝ)^2 := by
    refine ((hchart i).2.2.1 n q).trans ?_
    have hRatio := div_le_div_of_nonneg_left hQ.le (D i).shell.dStar.property (hScale i)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hQ.le (O i).shell.dStar.property.le) hRatio n) hE.le)
      (sq_nonneg _)
  obtain ⟨a, U, κ, c₁, cΓ, γ, ha, hU, hκ, hc₁, hcΓ, hγ, hshell⟩ :=
    coefficientRgSmallOuterComplexShells_uniform_of_scaledHigherDerivatives D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
      hM hI hE hQ (fun i => (hchart i).2.1) (fun i => (hchart i).1) hDisp
  have hden (i : Index) : I⁻¹ ≤ ‖linearDispersion (D i).shell 0 (jetMomentumBasis 0)‖ := by
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by norm_num [q, jetMomentumBasis, Prod.norm_def]
    have h := (D i).A.symm.toContinuousLinearMap.le_opNorm ((D i).A q)
    change ‖(D i).A.symm ((D i).A q)‖ ≤ ‖(D i).A.symm.toContinuousLinearMap‖ * ‖(D i).A q‖ at h
    rw [(D i).A.symm_apply_apply, hq] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hI, mul_comm _ I]
    exact h.trans (mul_le_mul (hchart i).1 (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  let Small := {i : Index // (D i).shell.dStar.val ≤ U}
  obtain ⟨r, B, hr, hB, hScalar⟩ :=
    coefficientRgComplexScalarHistory_small_of_referenceShells (fun i : Small => D i.val)
      ha hκ hc₁ hcΓ (inv_pos.mpr hI) (fun i => hden i.val)
      (fun i z hz j => (hshell i.val i.property z hz j).2.1)
  refine ⟨a, min T U, κ, c₁, cΓ, γ, r, B, ha, lt_min hT hU, hκ, hc₁, hcΓ, hγ, hr, hB, ?_⟩
  intro W s b P hs i y base' cut' hcut D'
  have hy := P.chart i y
  let ind : Index := ⟨⟨i.val, P.fast i, y, P.O i y, ⟨cut', hcut⟩⟩, rfl, (P.support_eq i).le,
    hs.trans (min_le_left _ _), hy⟩
  have hd : (D ind).shell.dStar.val ≤ U := (hScale ind).trans
    (show (P.O i y).shell.dStar.val ≤ U from hy.1.symm ▸ hs.trans (min_le_right _ _))
  exact ⟨hScalar ⟨ind, hd⟩, hshell ind hd⟩

end TiltedIsing.Impl.RG.Packet3

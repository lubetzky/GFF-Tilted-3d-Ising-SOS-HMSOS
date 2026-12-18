-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledUniformSmallOuterShells
public import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterComplexShell
import TiltedIsing.Impl.RG.CoefficientRgComplexReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgScaledDressedSymbol
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-! # Common complex shell bounds on the selected compact physical charts -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

set_option backward.isDefEq.respectTransparency false in
/-- A common moving support bound gives one complex radius, one cutoff
ceiling, and the ordinary, reference and normalized curvature shell
bounds before the weight and chart parameter. The proof uses the
rescaled jets of the actual dressed symbols (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; Lemma 5.27 [`lem:moving-first-integration`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgSampledCompactComplexShells_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ I M η S κ c₁ cΓ γ r C E : ℝ, 0 < I ∧ 0 < M ∧ 0 < η ∧ 0 < S ∧
      0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < γ ∧ 0 < r ∧ 0 < C ∧ 0 < E ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖D.A.toContinuousLinearMap‖ ≤ M ∧
          E * D.shell.dStar.val ≤ 1 / 8 ∧
          (∀ k w q, q ∈ adaptedInfraredMomentumAnnulus D k →
            ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
              E * infraredScale D.shell k ^ 2) ∧
          (∀ l : ℕ → ℂ, ∀ e : ℝ, 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ j, ‖criticalComplexScalarHistory D l j‖ ≤ C * e ^ 2) ∧
          ∀ (z : ℕ → ℂ), (∀ k, ‖z k‖ ≤ η) → ∀ j,
            let g := criticalComplexShells D z false j
            let g₀ := criticalComplexShells D z true j
            let μ := (infraredScale D.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)
            SourceRGShellBounds D j κ c₁ cΓ g ∧
            SourceRGShellBounds D j κ c₁ cΓ g₀ ∧
            SourceRGShellBounds D j κ c₁ γ (fun w q => (‖μ‖ : ℂ)⁻¹ * (g w q - g₀ w q)) ∧
            0 < ‖μ‖ ∧ ‖μ‖ ≤ D.shell.dStar.val * (2 / 3 : ℝ) ^ j := by
  obtain ⟨I, M, _, S₀, _, _, _, hI, hM, _, hS₀, _, _, _, hcharts⟩ :=
    coefficientRgSampledPhysicalShells_of_supportBound B hB
  let T := min S₀ (min 1 (Real.pi / (8 * I)))
  have hT : 0 < T := lt_min hS₀ (lt_min one_pos (div_pos Real.pi_pos (by positivity)))
  let Index := {i : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    i.2.1.source.chart = kasteleynFamilyChart i.1 ∧
    firstStepFamilyMovingSupportConstant i.2.1.source ≤ B ∧ i.2.1.s₀.val ≤ T ∧
    S2PhysicalChart i.2.1 i.2.2.1 i.2.2.2}
  let P (i : Index) := sourceFastSetup i.val.2.1 i.val.2.2.1
  let D (i : Index) := i.val.2.2.2
  have hPhysical (i : Index) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (D i) := i.property.2.2.2
  have hNorm (i : Index) := hcharts i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (i.property.2.2.1.trans (min_le_left _ _)) i.val.2.2.1 (D i) (hPhysical i)
  have hforward (i : Index) : ‖(D i).A.toContinuousLinearMap‖ ≤ M := (hNorm i).2.1
  have hinverse (i : Index) : ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I := (hNorm i).1
  have hprofile (i : Index) : (P i).chi = honeycombShellCutoff := by
    change i.val.2.1.source.chart.chi = _
    rw [i.property.1]
    rfl
  have hbare (i : Index) : (P i).mu = kasteleynSymbol i.val.1 := by
    funext q
    change i.val.2.1.source.chart.D.μ (physicalPlaneToComplex q) = _
    simpa only [i.property.1, kasteleynFamilyChart] using kasteleynBareDispersion_plane i.val.1 q
  have hsmall (i : Index) : (P i).s0.val ≤ 1 ∧ 4 * I * (P i).s0.val < Real.pi := by
    have ht : (P i).s0.val ≤ Real.pi / (8 * I) :=
      i.property.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨i.property.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * I)).mp ht, Real.pi_pos]
  have hparam (i : Index) : physicalChartParameterNorm (P i).y ≤ (P i).s0.val := by
    change physicalChartParameterNorm i.val.2.2.1.val ≤ i.val.2.1.s₀.val
    exact i.val.2.2.1.property.trans (mul_le_of_le_one_left i.val.2.1.s₀.property.le
      (i.val.2.1.bStar_small.trans (dressedSourceFastScale_spec i.val.2.1.source).2.2.2.2))
  obtain ⟨Bμ, Rμ, hBμ, hRμ, jets⟩ := kasteleynSymbol_gevrey_uniform
  obtain ⟨E, R, hE, hR, hjets⟩ := coefficientRgDressedSymbol_scaledHigherDerivatives P
    honeycombShellCutoff honeycombShellCutoff_gevreyTwo
    (fun q hq => honeycombShellCutoff_zero q hq.le) hprofile (fun i => (D i).A)
    hM hI hBμ hRμ hforward hinverse
    (fun i => i.val.2.1.source.bareMomentumGevreyTwo.1)
    (fun i n q => by rw [hbare i]; exact jets i.val.1 n q)
    (fun i q => ((hPhysical i).2.2.2.2.1 q).symm) hsmall hparam
  obtain ⟨η, S, κ, c₁, cΓ, γ, hη, hS, hκ, hc₁, hcΓ, hγ, hshell⟩ :=
    coefficientRgSmallOuterComplexShells_uniform_of_scaledHigherDerivatives D
      honeycombShellCutoff honeycombShellCutoff_gevreyTwo
      (fun i => (funext (hPhysical i).2.2.2.2.2).trans (hprofile i))
      hM hI hE hR hforward hinverse (fun i n q => by
        rw [show (D i).shell.D = _ from funext (hPhysical i).2.2.1,
          show (D i).shell.dStar = i.val.2.1.s₀ from (hPhysical i).1]
        exact hjets i n q)
  let Small := {i : Index // (D i).shell.dStar.val ≤ S}
  have hLinear (i : Small) : I⁻¹ ≤ ‖linearDispersion (D i.val).shell 0 (jetMomentumBasis 0)‖ := by
    let A := (D i.val).A
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by simp [q, jetMomentumBasis, Prod.norm_def]
    have h := A.symm.toContinuousLinearMap.le_opNorm (A q)
    change ‖A.symm (A q)‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A q‖ at h
    rw [A.symm_apply_apply, hq] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hI, mul_comm _ I]
    exact h.trans (mul_le_mul (hinverse i.val) (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  obtain ⟨r, C, hr, hC, hScalar⟩ := coefficientRgComplexScalarHistory_small_of_referenceShells
    (fun i : Small => D i.val) hη hκ hc₁ hcΓ (inv_pos.mpr hI) hLinear
    (fun i z hz j => (hshell i.val i.property z hz j).2.1)
  let E₀ := (4 * E) * (2 * I) ^ 2
  have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
  refine ⟨I, M, η, min T (min S ((1 / 8) / E₀)), κ, c₁, cΓ, γ, r, C, E₀,
    hI, hM, hη, lt_min hT (lt_min hS (by positivity)), hκ, hc₁, hcΓ, hγ, hr, hC, hE₀, ?_⟩
  intro w F hw hF hScale y D' hD
  let i : Index := ⟨⟨w, F, y, D'⟩, hw, hF, hScale.trans (min_le_left _ _), hD⟩
  have hDScale : (D i).shell.dStar.val ≤ S := by
    change D'.shell.dStar.val ≤ S
    rw [hD.1]
    exact hScale.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hDCap : E₀ * D'.shell.dStar.val ≤ 1 / 8 := by
    rw [hD.1, mul_comm]
    exact (le_div_iff₀ hE₀).mp (hScale.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hinverse i, hforward i, hDCap, ?_, hScalar ⟨i, hDScale⟩, hshell i hDScale⟩
  intro k ν q hq
  have hDD (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D'.shell.D x‖ ≤ 4 * E := by
    have h := hjets i 0 x
    rw [← (funext (hPhysical i).2.2.1)] at h
    norm_num [Nat.factorial] at h
    linarith
  have hq' : ‖q‖ ≤ (2 * I) * infraredScale D'.shell k := by
    calc
      ‖q‖ = ‖D'.A.symm (D'.A q)‖ := by rw [D'.A.symm_apply_apply]
      _ ≤ ‖D'.A.symm.toContinuousLinearMap‖ * ‖D'.A q‖ := D'.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ I * (2 * infraredScale D'.shell k) :=
        mul_le_mul (hinverse i) ((momentumProductNorm_le _).trans hq.2) (norm_nonneg _) hI.le
      _ = _ := by ring
  have ht := infrared_quadratic_taylor_bound D'.shell.D_gevreyTwo.1 (4 * E) (by positivity)
    hDD (D'.shell.p ν) q
  rw [D'.shell.zero, sub_zero, (D'.shell.hasDifferential ν).fderiv] at ht
  refine ht.trans ?_
  calc
    _ ≤ (4 * E) * ((2 * I) * infraredScale D'.shell k) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq' 2) (by positivity)
    _ = _ := by dsimp [E₀]; ring

end TiltedIsing.Impl.RG

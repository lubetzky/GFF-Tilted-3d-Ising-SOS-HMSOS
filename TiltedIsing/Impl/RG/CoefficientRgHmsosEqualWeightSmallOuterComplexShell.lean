-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightWitnessedChart
public import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterComplexShell
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers
public import TiltedIsing.Impl.RG.CoefficientRgCurvaturePencilControl
import TiltedIsing.Impl.RG.CoefficientRgScaledDressedSymbol
import TiltedIsing.Impl.RG.CoefficientRgComplexReferencePrefix
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial
import Mathlib.Tactic

/-! # Complex shell estimates on the physical equal-weight HMSOS chart -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped ContDiff

/-- The complex ordinary causal shell and its signed curvature difference
have common spatial constants on the equal-weight HMSOS moving
charts from one fixed witness. The constants are chosen before the
outer cutoff, chart point and history. The actual chart from
`hmsosEqualWeightMovingOuterChart_of_witness_and_cutoffCeiling`
has the required symbol and cutoff identities. The sampled causal
reference scalar stays quadratically small on a fixed complex history
ball (§5.4.3 [`sec:physical-matching`]; §5.4.2 [`sec:critical-flow`]). -/
theorem hmsosEqualWeight_smallOuterComplexShells_of_witness
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights)) :
    ∃ a S κ c₁ cΓ γ e₀ Cscalar : ℝ,
      0 < a ∧ 0 < S ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < γ ∧ 0 < e₀ ∧ 0 < Cscalar ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          (∀ (l : ℕ → ℂ) (e : ℝ), 0 ≤ e → e ≤ e₀ → (∀ k, ‖l k‖ ≤ e) →
            ∀ j, ‖criticalComplexScalarHistory D l j‖ ≤ Cscalar * e ^ 2) ∧
          ∀ z : ℕ → ℂ, (∀ k, ‖z k‖ ≤ a) → ∀ j,
            let g := criticalComplexShells D z false j
            let g₀ := criticalComplexShells D z true j
            let μ := (infraredScale D.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)
            SourceRGShellBounds D j κ c₁ cΓ g ∧
            SourceRGShellBounds D j κ c₁ cΓ g₀ ∧
            SourceRGShellBounds D j κ c₁ γ (fun w q => (‖μ‖ : ℂ)⁻¹ * (g w q - g₀ w q)) ∧
            0 < ‖μ‖ ∧ ‖μ‖ ≤ A.s.val * (2 / 3 : ℝ) ^ j := by
  let B := kasteleynDressedDispersionSourceWith honeycombUnitWeights W
  let K := (dressedSourceChartControl B).matrixBound
  let M := 2 * K
  let I := 8 * K
  have hK : 0 < K := (dressedSourceChartControl B).matrixBound_pos
  have hM : 0 < M := by dsimp [M]; positivity
  have hI : 0 < I := by dsimp [I]; positivity
  let T := min 1 (Real.pi / (8 * I))
  have hT : 0 < T := lt_min one_pos (div_pos Real.pi_pos (by positivity))
  let F := {F : DressedDispersionSourceFastFamily // F.source = B ∧ F.s₀.val ≤ T ∧ F.bStar ≤ 1}
  let Y := (F₀ : F) × DressedSourceParameter F₀.val.s₀.val F₀.val.bStar
  let P (i : Y) := sourceFastSetup i.1.val i.2
  let L (i : Y) := dressedSourceAdaptedCoordinateEquiv i.1.val.toSmall i.2
  have hL (i : Y) : ‖(L i).toContinuousLinearMap‖ ≤ M := by
    have h := i.1.val.toSmall.adaptedCoordinateEquiv_norm_le i.2
    change ‖(L i).toContinuousLinearMap‖ ≤ 2 * (dressedSourceChartControl i.1.val.source).matrixBound at h
    rwa [i.1.property.1] at h
  have hLi (i : Y) : ‖(L i).symm.toContinuousLinearMap‖ ≤ I := by
    have h := dressedSourceAdaptedCoordinateEquiv_inverse_norm_le i.1.val.toSmall i.2
    refine h.trans_eq ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * (dressedSourceChartControl i.1.val.source).matrixBound) = I
    rw [i.1.property.1]
    dsimp [I, K]
    ring
  have hcoord (i : Y) q : physicalDispersionCoordinateMap (P i) q = L i q := by
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup i.1.val.toSmall.toSourceFamily
          (i.1.val.toSmall.sourceParameter i.2)) q =
      dressedSourceAdaptedCoordinateMap i.1.val.toSmall i.2 q
    rw [show i.1.val.toSmall.sourceParameter i.2 = i.2 from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hprofile (i : Y) : (P i).chi = B.chart.chi := by
    change i.1.val.source.chart.chi = B.chart.chi
    rw [i.1.property.1]
  have hχout q (hq : 2 < momentumNorm q) : B.chart.chi q = 0 :=
    B.chart.chi_zero q hq.le
  have hbare (i : Y) : (P i).mu = fun q => B.chart.D.μ (physicalPlaneToComplex q) := by
    change (fun q => i.1.val.source.chart.D.μ (physicalPlaneToComplex q)) = _
    rw [i.1.property.1]
  have hSmall (i : Y) : (P i).s0.val ≤ 1 ∧ 4 * I * (P i).s0.val < Real.pi := by
    have hi : i.1.val.s₀.val ≤ Real.pi / (8 * I) := i.1.property.2.1.trans (min_le_right _ _)
    change i.1.val.s₀.val ≤ 1 ∧ 4 * I * i.1.val.s₀.val < Real.pi
    refine ⟨i.1.property.2.1.trans (min_le_left _ _), ?_⟩
    have hi' := (le_div_iff₀ (by positivity : 0 < 8 * I)).mp hi
    linarith [Real.pi_pos]
  have hParam (i : Y) : physicalChartParameterNorm (P i).y ≤ (P i).s0.val := by
    change physicalChartParameterNorm i.2.val ≤ i.1.val.s₀.val
    exact i.2.property.trans (mul_le_of_le_one_left i.1.val.s₀.property.le i.1.property.2.2)
  obtain ⟨Bm, Rm, hBm, hRm, hjet⟩ := coefficientRgDressedSymbol_scaledHigherDerivatives
    P B.chart.chi B.cutoffGevreyTwo hχout hprofile L hM hI
    (dressedSourceBareGevreyAmplitude_pos B) (dressedSourceBareGevreyRadius_pos B) hL hLi
    (fun i => (hbare i).symm ▸ B.bareMomentumGevreyTwo.1)
    (fun i n q => by rw [hbare i]; exact dressedSourceBareGevrey_bound B n q)
    hcoord hSmall hParam
  let J := {p : Y × AdaptedInfraredCutoffData //
    p.2.shell.dStar = (P p.1).s0 ∧
    p.2.shell.D = physicalDressedDispersion (P p.1) ∧
    p.2.A = L p.1 ∧ p.2.shell.chi = B.chart.chi}
  let D₀ (i : J) := i.val.2
  have hm (i : J) : ‖(D₀ i).A.toContinuousLinearMap‖ ≤ M := by
    change ‖i.val.2.A.toContinuousLinearMap‖ ≤ M
    rw [i.property.2.2.1]
    exact hL _
  have hi (i : J) : ‖(D₀ i).A.symm.toContinuousLinearMap‖ ≤ I := by
    change ‖i.val.2.A.symm.toContinuousLinearMap‖ ≤ I
    rw [i.property.2.2.1]
    exact hLi _
  have hj (i : J) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n + 2) (D₀ i).shell.D q‖ ≤
        Bm * (Rm / (D₀ i).shell.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
    change ‖iteratedFDeriv ℝ (n + 2) i.val.2.shell.D q‖ ≤
      Bm * (Rm / i.val.2.shell.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2
    rw [i.property.1, i.property.2.1]
    exact hjet i.val.1 n q
  obtain ⟨a, S, κ, C, cΓ, γ, ha, hS, hκ, hC, hcΓ, hγ, hshell⟩ :=
    coefficientRgSmallOuterComplexShells_uniform_of_scaledHigherDerivatives D₀ B.chart.chi
      B.cutoffGevreyTwo (fun i => i.property.2.2.2) hM hI hBm hRm hm hi hj
  let Jsmall := {i : J // (D₀ i).shell.dStar.val ≤ S}
  have hlin (i : Jsmall) : I⁻¹ ≤ ‖linearDispersion (D₀ i.val).shell 0 (jetMomentumBasis 0)‖ := by
    let E := D₀ i.val
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by norm_num [q, jetMomentumBasis, Prod.norm_def]
    have h := E.A.symm.toContinuousLinearMap.le_opNorm (E.A q)
    change ‖E.A.symm (E.A q)‖ ≤ ‖E.A.symm.toContinuousLinearMap‖ * ‖E.A q‖ at h
    rw [E.A.symm_apply_apply, hq] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hI, mul_comm _ I]
    exact h.trans (mul_le_mul (hi i.val) (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  obtain ⟨e₀, Cscalar, he₀, hCscalar, hscalar⟩ :=
    coefficientRgComplexScalarHistory_small_of_referenceShells (fun i : Jsmall => D₀ i.val)
      ha hκ hC hcΓ (inv_pos.mpr hI) hlin
      (fun i z hz j => (hshell i.val i.property z hz j).2.1)
  refine ⟨a, min S T, κ, C, cΓ, γ, e₀, Cscalar, ha, lt_min hS hT, hκ, hC, hcΓ, hγ,
    he₀, hCscalar, ?_⟩
  intro c A hw hb hs y D py hs' hsym hmap hχ
  have hAB : A.fastFamily.source = B := by
    change kasteleynDressedDispersionSourceWith honeycombUnitWeights A.witness = B
    rw [hw]
  let f : F := ⟨A.fastFamily, hAB, hs.trans (min_le_right _ _), hb⟩
  let i : Y := ⟨f, y⟩
  have hA : D.A = L i := by
    apply ContinuousLinearEquiv.ext
    funext q
    exact (hmap q).trans (hcoord i q)
  let d : J := ⟨(i, D), hs', funext hsym, hA, (funext hχ).trans (hprofile i)⟩
  have hd : (D₀ d).shell.dStar.val ≤ S := by
    change D.shell.dStar.val ≤ S
    rw [hs']
    exact hs.trans (min_le_left _ _)
  refine ⟨hscalar ⟨d, hd⟩, fun z hz j => ?_⟩
  have h := hshell d hd z hz j
  dsimp only [D₀, d] at h
  rw [hs'] at h
  exact h

/-- At the equal physical weight, choose the complex ordinary shell constants,
the curvature-difference shell constants and the exterior degree weight
before shrinking the outer cutoff. The same chart supports both shell
bounds and the moving first integration. This provides the shell inputs
to the ordinary tree estimate and the curvature interpolation for the
sampled scalar history (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.20 [`lem:running-curvature`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem hmsosEqualWeight_jointSmallOuterComplexDegreeReserve_of_witness
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights)) :
    ∃ (ε : ConditionalRGDegreeParameter) (ρ a κ c₁ cΓ γ e₀ Cscalar : ℝ),
      1 ≤ ρ ∧ ρ ≤ ε.val⁻¹ ∧ ρ * (Real.sqrt 2 * ε.val) < 1 ∧
      0 < a ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < γ ∧ 0 < e₀ ∧ 0 < Cscalar ∧
      4 * (Real.sqrt cΓ / ρ) ≤ 1 / 4 ∧
      4 * (Real.sqrt (2 * max cΓ γ) / ρ) ≤ 1 / 4 ∧
      ∀ S : ℝ, 0 < S →
        ∃ (A : HmsosEqualWeightMovingSourceClass (4 / ε.val))
          (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
          (r : {u : ℝ // 0 < u}),
        A.witness = W ∧ A.s.val ≤ S ∧
        (∀ y, let P := sourceFastSetup A.fastFamily y
          (D y).shell.dStar = A.s ∧
          movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p ∧
          (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
          (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
          (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
          (∀ q, (D y).shell.chi q = P.chi q) ∧
          ∀ w w', w ≠ w' → 2 * r.val < momentumTorusDistance ((D y).shell.p w) ((D y).shell.p w')) ∧
        (∀ y (l : ℕ → ℂ) e, 0 ≤ e → e ≤ e₀ → (∀ k, ‖l k‖ ≤ e) →
          ∀ j, ‖criticalComplexScalarHistory (D y) l j‖ ≤ Cscalar * e ^ 2 ∧
            ‖criticalComplexScalarHistory (D y) l j‖ ≤ a) ∧
        ∀ y (z : ℕ → ℂ), (∀ k, ‖z k‖ ≤ a) → ∀ j,
          let E := D y
          let g := criticalComplexShells E z false j
          let g₀ := criticalComplexShells E z true j
          let μ := (infraredScale E.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)
          let Γ := max cΓ γ
          let Δ := fun w q => g w q - g₀ w q
          SourceRGShellBounds E j κ c₁ Γ g ∧
          SourceRGShellBounds E j κ c₁ Γ g₀ ∧
          SourceRGShellBounds E j κ (‖μ‖ * c₁) (‖μ‖ * Γ) Δ ∧
          sourceRGShellPairing E g =
            (sourceRGShellPairing E g₀).perturb (sourceRGShellPairing E Δ) 1 ∧
          0 < ‖μ‖ ∧ ‖μ‖ ≤ A.s.val * (2 / 3 : ℝ) ^ j ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℂ, ‖θ‖ ≤ (2 * ‖μ‖)⁻¹ →
            Nonempty (JetKernelTreeShellControl
              (jetPropagatorMarkConvex (sourceRGShellPairing E g₀) (sourceRGShellPairing E g)
                ((t : ℂ) + θ)) κ (infraredScale E.shell j) (2 * c₁) (2 * Γ)) := by
  obtain ⟨a, S₀, κ, c₁, cΓ, γ, e₀, Cscalar, ha, hS₀, hκ, hc₁, hcΓ, hγ, he₀, hCscalar, hshell⟩ :=
    hmsosEqualWeight_smallOuterComplexShells_of_witness W
  let Γ := max cΓ γ
  let ρ := max 1 (16 * Real.sqrt (2 * Γ))
  have hρ : 1 ≤ ρ := le_max_left _ _
  have hρpos := zero_lt_one.trans_le hρ
  have hΓ : 4 * (Real.sqrt (2 * Γ) / ρ) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hρpos]
    linarith [le_max_right (1 : ℝ) (16 * Real.sqrt (2 * Γ))]
  have hcΓle : cΓ ≤ 2 * Γ := by
    have h := le_max_left cΓ γ
    dsimp [Γ]
    linarith
  have hOrdinary : 4 * (Real.sqrt cΓ / ρ) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hcΓle) hρpos.le) (by norm_num)).trans hΓ
  let ε : ConditionalRGDegreeParameter := ⟨(2 * (ρ + 1))⁻¹, by
    refine ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ ?_⟩
    linarith⟩
  have hρε : ρ ≤ ε.val⁻¹ := by
    change ρ ≤ ((2 * (ρ + 1))⁻¹)⁻¹
    rw [inv_inv]
    linarith
  have hdegree : ρ * (Real.sqrt 2 * ε.val) < 1 := by
    have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    change ρ * (Real.sqrt 2 * (2 * (ρ + 1))⁻¹) < 1
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hsqrt hρpos.le]
  let rscalar := min e₀ (Real.sqrt (a / Cscalar))
  have hrscalar : 0 < rscalar := lt_min he₀ (Real.sqrt_pos.mpr (div_pos ha hCscalar))
  refine ⟨ε, ρ, a, κ, c₁, cΓ, γ, rscalar, Cscalar, hρ, hρε, hdegree, ha, hκ, hc₁, hcΓ, hγ,
    hrscalar, hCscalar, hOrdinary, hΓ, fun S hS => ?_⟩
  have hc : 1 ≤ 4 / ε.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨A, D, r, hW, hb, hs, hg⟩ :=
    hmsosEqualWeightMovingOuterChart_of_witness_and_cutoffCeiling W hc (lt_min hS (lt_min hS₀ (by norm_num : (0 : ℝ) < 1 / 2)))
  have hb₁ : A.b ≤ 1 := hb ▸ A.s_le_one
  have hh y := hshell A hW hb₁ (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) y (D y)
    (hg y).1 (hg y).2.2.1 (hg y).2.2.2.2.1 (hg y).2.2.2.2.2.1
  refine ⟨A, D, r, hW, hs.trans (min_le_left _ _), hg, ?_, ?_⟩
  · intro y l e he her hl j
    have hb := (hh y).1 l e he (her.trans (min_le_left _ _)) hl j
    refine ⟨hb, hb.trans ?_⟩
    have hs := pow_le_pow_left₀ he (her.trans (min_le_right _ _ : rscalar ≤ _)) 2
    rw [Real.sq_sqrt (div_nonneg ha.le hCscalar.le)] at hs
    exact (mul_le_mul_of_nonneg_left hs hCscalar.le).trans_eq (by field_simp)
  · intro y z hz j
    obtain ⟨hfull, href, hmark, hμ, hdecay⟩ := (hh y).2 z hz j
    obtain ⟨hf, hr, hd, he⟩ :=
      sourceRGShellPairing_curvatureMarkInput_of_normalizedCurvature hμ _ _ hfull href hmark
    refine ⟨hf, hr, hd, he, hμ, hdecay, ?_⟩
    have hμsmall := hdecay.trans ((mul_le_of_le_one_right A.s.property.le
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num))).trans
      (hs.trans ((min_le_right _ _).trans (min_le_right _ _))))
    exact sourceRGShellPairing_curvaturePencil_control_of_signedBounds hμ hμsmall hr hd

end TiltedIsing.Impl.RG

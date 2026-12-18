-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
public import TiltedIsing.Impl.RG.CoefficientRgReferencePrefixPhases
import all TiltedIsing.Impl.RG.CoefficientRgComplexReferenceWickSymmetry
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceRatios
import Mathlib.Tactic

/-! # The kinetic identity along the physical base chart for S2 -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem referenceQuarterTurn_momentum (D : AdaptedInfraredCutoffData) (p : ℝ × ℝ) :
    ReferenceShellSymmetry.quarterTurn.momentum D (D.A.symm p) = D.A.symm (-p.2, p.1) := by
  simp only [ReferenceShellSymmetry.momentum, ReferenceShellSymmetry.quarterTurn,
    ContinuousLinearEquiv.trans_apply, D.A.apply_symm_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, referenceSamplingQuarterTurn_coordinates,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem referenceReflection_momentum (D : AdaptedInfraredCutoffData) (p : ℝ × ℝ) :
    ReferenceShellSymmetry.reflection.momentum D (D.A.symm p) = D.A.symm (p.1, -p.2) := by
  simp only [ReferenceShellSymmetry.momentum, ReferenceShellSymmetry.reflection,
    ContinuousLinearEquiv.trans_apply, D.A.apply_symm_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, referenceSamplingFlavorReflection_coordinates,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The rotation and flavor reflection of the actual reference
symbols determine one kinetic scalar for both flavors.
The derivative is taken at zero in the same physical chart
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem JetKernel.FiniteAt.referenceCommonSlope_of_symbolPhases
    {D : AdaptedInfraredCutoffData} {j : ℕ} {K : JetKernel D.shell.p} {κ ρ : ℝ}
    (hf : K.FiniteAt κ ρ (infraredScale D.shell (j + 1))) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hrot : K.ReferenceSymbolPhaseAt .quarterTurn D j)
    (hreflect : K.ReferenceSymbolPhaseAt .reflection D j) :
    ∃ c : ℂ, ∀ w i, (K.localReadout (infraredScale D.shell (j + 1))).slope w i =
      c * linearDispersion D.shell w (jetMomentumBasis i) := by
  let s := infraredScale D.shell (j + 1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let A (w : Fin 2) := (K.localReadout s).slope w
  let F (w : Fin 2) : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    (((LinearMap.fst ℝ ℝ ℝ).smulRight (A w 0)) +
      ((LinearMap.snd ℝ ℝ ℝ).smulRight (A w 1))).comp D.A.symm.toLinearMap
  let G (w : Fin 2) (p : ℝ × ℝ) (t : ℝ) :=
    K.symbol 1 (jetQuadraticLabels w) (fun _ => t • D.A.symm p)
  have hD (w : Fin 2) (p : ℝ × ℝ) : deriv (G w p) 0 = F w p := by
    rw [show G w p = _ from rfl, hf.quadratic_symbolLine_deriv_eq_slope hκ hρ hs]
    rfl
  have hL (p : ℝ × ℝ) :
      ∀ᶠ t : ℝ in 𝓝 0, momentumNorm (D.A (t • D.A.symm p)) < 2 * infraredScale D.shell j := by
    have hc : Continuous (fun t : ℝ => t • D.A.symm p) := continuous_id.smul continuous_const
    have ht : Tendsto (fun t : ℝ => t • D.A.symm p) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (hc.continuousAt (x := 0)).tendsto
    exact ht.eventually (referenceAdaptedNorm_eventually_lt D j)
  have hrot' (p : ℝ × ℝ) : F 0 (-p.2, p.1) = Complex.I * F 0 p := by
    have he : G 0 (-p.2, p.1) =ᶠ[𝓝 0] fun t => Complex.I * G 0 p t := by
      filter_upwards [hL p] with t ht
      have h := hrot 0 (jetQuadraticLabels 0) (fun _ => t • D.A.symm p) (fun _ => ht)
        (referenceQuadratic_physicalMomentum_eq_zero D 0 _)
      rw [ReferenceShellSymmetry.quadraticLabels] at h
      have hq : ReferenceShellSymmetry.quarterTurn.momentum D ∘ (fun _ : Fin 2 => t • D.A.symm p) =
          fun _ => t • D.A.symm (-p.2, p.1) := by
        funext i
        simp only [Function.comp_apply, map_smul, referenceQuarterTurn_momentum]
      rw [hq] at h
      simpa only [ReferenceShellSymmetry.quarterTurn, Equiv.refl_apply,
        coefficientRgReferenceQuadraticWord_adaptedPhases.1, G] using h
    rw [← hD, ← hD, he.deriv_eq]
    exact deriv_const_mul _ (hf.symbolLine_differentiableAt_zero hκ hρ hs 0 _ _)
  have hreflect' (p : ℝ × ℝ) : F 1 (p.1, -p.2) = -F 0 p := by
    have he : G 1 (p.1, -p.2) =ᶠ[𝓝 0] fun t => -G 0 p t := by
      filter_upwards [hL p] with t ht
      have h := hreflect 0 (jetQuadraticLabels 0) (fun _ => t • D.A.symm p) (fun _ => ht)
        (referenceQuadratic_physicalMomentum_eq_zero D 0 _)
      rw [ReferenceShellSymmetry.quadraticLabels] at h
      have hswap : ReferenceShellSymmetry.reflection.flavor 0 = 1 := by decide
      rw [hswap] at h
      have hq : ReferenceShellSymmetry.reflection.momentum D ∘ (fun _ : Fin 2 => t • D.A.symm p) =
          fun _ => t • D.A.symm (p.1, -p.2) := by
        funext i
        simp only [Function.comp_apply, map_smul, referenceReflection_momentum]
      rw [hq] at h
      simpa only [ReferenceShellSymmetry.reflection, coefficientRgReferenceQuadraticWord_adaptedPhases.2,
        neg_one_mul, G] using h
    rw [← hD, ← hD, he.deriv_eq]
    exact deriv.neg
  obtain ⟨c, hc⟩ := referenceComplexSlope_eq_common_scalar_of_rotation F hrot' hreflect'
  refine ⟨c, fun w i => ?_⟩
  have he : F w (D.A (jetMomentumBasis i)) = (K.localReadout s).slope w i := by
    fin_cases i <;> simp [F, A, jetMomentumBasis]
  have hdisp (q : ℝ × ℝ) : linearDispersion D.shell w q =
      (if w = 0 then ((D.A q).1 : ℂ) else -((D.A q).1 : ℂ)) + Complex.I * (D.A q).2 := by
    fin_cases w
    · simpa using D.linear_plus_coordinates q
    · change linearDispersion D.shell 1 q =
        (if (1 : Fin 2) = 0 then ((D.A q).1 : ℂ) else -((D.A q).1 : ℂ)) + Complex.I * (D.A q).2
      rw [D.linear_minus_reflection, D.linear_plus_coordinates]
      simp [Complex.conj_I]
      ring
  rw [← he, hc, hdisp]

/-- Small constant histories on the physical base chart have the
kinetic slope identity along the actual real normalization recursion.
The smallness threshold is fixed before the shell index
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgCanonicalReferenceBaseSlope_of_shellBounds
    (D : AdaptedInfraredCutoffData) {κ₀ c₁ cΓ : ℝ}
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hS : ∀ (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds D k κ₀ c₁ cΓ (criticalComplexShells D z true k)) :
    ∃ r₀ > 0, ∀ t : ℝ, |t| ≤ r₀ → ∀ j,
      let l : ℕ → ℝ := fun _ => t
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
      let U := criticalCanonicalReferenceUnrescaled D l R.z j
      ∃ c : ℂ, ∀ w k, (U.localReadout (infraredScale D.shell (j + 1))).slope w k =
        c * linearDispersion D.shell w (jetMomentumBasis k) := by
  have hden : 0 < ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
    apply norm_pos_iff.mpr
    intro he
    change D.shell.differential 0 (jetMomentumBasis 0) = 0 at he
    have hb := (D.shell.differential_bijective 0).1 (he.trans (map_zero _).symm)
    simp [jetMomentumBasis] at hb
  obtain ⟨rR, C, hrR, hC, hR⟩ :=
    coefficientRgCanonicalReferenceRatios_of_shellControl (fun (_ : Unit) => D)
      (1 / 96) κ₀ c₁ cΓ _ (by norm_num) hκ₀ hc₁ hcΓ hden (fun _ => le_rfl) (by
        intro _ z k hz hzk
        rw [criticalCanonicalReferencePairing_eq_complex _ z hz k]
        exact (hS (fun i => (z i : ℂ)) k (by simpa [Real.norm_eq_abs] using hzk)).1.2)
  obtain ⟨κ, ρ, r, hκ, hρ, hr, hp⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases hκ₀ hc₁ hcΓ
  refine ⟨min r (min rR (Real.sqrt ((1 / 96) / C))),
    lt_min hr (lt_min hrR (Real.sqrt_pos.mpr (div_pos (by norm_num) hC))), ?_⟩
  intro t ht j l R U
  obtain ⟨htr, htR, htRatio⟩ :
      |t| ≤ r ∧ |t| ≤ rR ∧ |t| ≤ Real.sqrt ((1 / 96) / C) := by
    simpa only [le_min_iff] using ht
  have hsmall : C * |t| ^ 2 ≤ 1 / 96 := by
    have hh := pow_le_pow_left₀ (abs_nonneg t) htRatio 2
    rw [Real.sq_sqrt (by positivity)] at hh
    simpa only [mul_comm (|t| ^ 2) C] using (le_div_iff₀ hC).mp hh
  obtain ⟨hZ, hratio⟩ := hR () l |t| (abs_nonneg t) htR (fun _ => le_rfl)
  have hz (k : ℕ) : ‖(R.z k : ℂ)‖ ≤ 1 / 96 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    cases k with
    | zero => simp [R.z_zero]
    | succ k =>
      have h := hratio k
      change |R.Z (k + 1) / R.Z k - 1| ≤ _ at h
      rw [(R.step k).2, mul_comm, mul_div_cancel_right₀ _ (hZ k).ne', add_sub_cancel_left] at h
      exact h.trans hsmall
  obtain ⟨hf, hrot, hreflect⟩ := hp D (fun _ => (t : ℂ)) (fun k => (R.z k : ℂ)) j |t|
    (abs_nonneg t) htr (fun _ _ => by simp [Real.norm_eq_abs]) (fun k _ => hz k)
    (fun k _ => hS _ k (hz k))
  rw [show U = _ from criticalCanonicalReferenceUnrescaled_eq_complex D l R.z R.z_zero j]
  exact hf.referenceCommonSlope_of_symbolPhases hκ hρ hrot hreflect

/-- Uniform cancellation on the physical chart family from the exact
accepted assumption S2 and the common shell bounds. The kinetic
identity used to compare with the base chart is derived from its
actual signed recursion (eq. (5.17) [`eq:reference-constant-history`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_shellBounds
    (hS2 : S2) {X : Type*} (D : X → AdaptedInfraredCutoffData) (i₀ : X)
    (w₀ : LiquidHoneycombWeights) (F₀ : DressedDispersionSourceFastFamily)
    (y₀ : DressedSourceParameter F₀.s₀.val F₀.bStar)
    (hsource : F₀.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w₀)
    (hchart : S2PhysicalChart F₀ y₀ (D i₀))
    (hscale : ∀ i, (D i).shell.dStar = (D i₀).shell.dStar)
    (hprofile : ∀ i, (D i).shell.chi = (D i₀).shell.chi)
    {m M κ₀ c₁ cΓ : ℝ} (hm : 0 < m) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hdet : ∀ i, m ≤ |LinearMap.det (D i).A.toLinearEquiv.toLinearMap|)
    (hdet' : ∀ i, |LinearMap.det (D i).A.toLinearEquiv.toLinearMap| ≤ M)
    (hS : ∀ i (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D i) k κ₀ c₁ cΓ (criticalComplexShells (D i) z true k)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i t, |t| ≤ ε → ∀ j,
      |normalizedPureReferenceBeta (D i) (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  obtain ⟨r, hr, hb⟩ :=
    coefficientRgCanonicalReferenceBaseSlope_of_shellBounds (D i₀) hκ₀ hc₁ hcΓ (hS i₀)
  exact coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_baseSlope hS2 D i₀ w₀ F₀ y₀
    hsource hchart hscale hprofile hm hκ₀ hc₁ hcΓ hr hdet hdet' hS
    (fun t ht j => by
      obtain ⟨c, hc⟩ := hb t ht j
      exact ⟨c, hc 0⟩)

end TiltedIsing.Impl.RG

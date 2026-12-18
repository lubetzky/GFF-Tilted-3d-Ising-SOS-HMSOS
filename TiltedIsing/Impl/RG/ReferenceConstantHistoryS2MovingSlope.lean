-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import Mathlib.Tactic

/-! # Scalar readout transport from the adapted quarter-turn -/

public section

open scoped Topology

namespace TiltedIsing.Impl.RG

/-- For the plus-flavor symbol, the adapted quarter-turn fixes the form
of the first derivative at zero (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). The proportionality
coefficient can be complex. -/
theorem referenceComplexSlope_of_quarterTurn
    (D : AdaptedInfraredCutoffData) (K : JetKernel D.shell.p)
    (hd : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => q)) 0)
    (hrot :
      let f := fun p : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => D.A.symm p)
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (-p.2, p.1) = Complex.I * f p) :
    ∃ c : ℂ, HasFDerivAt
      (fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      (c • D.shell.differential 0) 0 := by
  let g := fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => q)
  let f := g ∘ D.A.symm
  let L := (fderiv ℝ g 0).comp D.A.symm.toContinuousLinearMap
  let J := (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hj (p : ℝ × ℝ) : J p = (-p.2, p.1) := rfl
  have hd₀ : HasFDerivAt g (fderiv ℝ g 0) (D.A.symm 0) := by
    rw [map_zero]
    exact hd.hasFDerivAt
  have hf : HasFDerivAt f L 0 :=
    hd₀.comp 0 D.A.symm.toContinuousLinearMap.hasFDerivAt
  have hf₀ : HasFDerivAt f L (J 0) := by simpa only [map_zero] using hf
  have he : L.comp J = Complex.I • L := by
    have h := (hf.const_mul Complex.I).congr_of_eventuallyEq hrot
    exact (hf₀.comp 0 J.hasFDerivAt).unique h
  let c := L (1, 0)
  have he₂ : L (0, 1) = Complex.I * c := by
    have h := DFunLike.congr_fun he (1, 0)
    simpa only [ContinuousLinearMap.comp_apply, hj, smul_apply,
      smul_eq_mul, neg_zero, c] using h
  have hL (p : ℝ × ℝ) : L p = c * ((p.1 : ℂ) + Complex.I * p.2) := by
    have hp : p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) = p := by
      ext <;> simp
    nth_rw 1 [← hp]
    rw [map_add, map_smul, map_smul, he₂]
    simp only [Complex.real_smul, c]
    ring
  have hder : fderiv ℝ g 0 = c • D.shell.differential 0 := by
    apply ContinuousLinearMap.ext
    intro q
    have h : L (D.A q) = fderiv ℝ g 0 q := by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [← h, hL]
    exact congrArg (c * ·) (D.linear_plus_coordinates q).symm
  exact ⟨c, hder ▸ hd.hasFDerivAt⟩

private theorem referenceScalarReadout_eq_re_of_complexSlope
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : JetKernel D.shell.p) (c : ℂ)
    (h : HasFDerivAt (fun q : ℝ × ℝ => U.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      (c • D.shell.differential 0) 0) :
    criticalReferenceScalarReadout D j U = c.re := by
  let e := jetMomentumBasis 0
  have hline : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
  have hs : (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 =
      c * linearDispersion D.shell 0 e :=
    (h.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ e).symm).deriv
  have hn : linearDispersion D.shell 0 e ≠ 0 := by
    intro hz
    have hz' : D.shell.differential 0 e = D.shell.differential 0 0 := by
      rw [map_zero]
      exact hz
    have := (D.shell.differential_bijective 0).1 hz'
    simp [e, jetMomentumBasis] at this
  rw [criticalReferenceScalarReadout, hs, mul_div_cancel_right₀ _ hn]

/-- Transport of the plus-flavor quadratic germ gives equality of
the actual real scalar readouts when the base chart has a complex
Dirac derivative (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalReferenceScalarReadout_eq_of_transported_complexGerm
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ)
    (U : JetKernel D.shell.p) (U₀ : JetKernel D₀.shell.p) (c : ℂ)
    (hc : HasFDerivAt (fun q : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      (c • D₀.shell.differential 0) 0)
    (hgerm : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      U.symbol 1 (jetQuadraticLabels 0) (fun _ => q) =
        U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => D₀.A.symm (D.A q))) :
    criticalReferenceScalarReadout D j U = criticalReferenceScalarReadout D₀ j U₀ := by
  let T := D.A.trans D₀.A.symm
  have hT : (c • D₀.shell.differential 0).comp T.toContinuousLinearMap =
      c • D.shell.differential 0 := by
    apply ContinuousLinearMap.ext
    intro q
    change c * linearDispersion D₀.shell 0 (T q) = c * linearDispersion D.shell 0 q
    rw [D₀.linear_plus_coordinates, D.linear_plus_coordinates]
    change c * (((D₀.A (D₀.A.symm (D.A q))).1 : ℂ) +
      Complex.I * (D₀.A (D₀.A.symm (D.A q))).2) = _
    rw [D₀.A.apply_symm_apply]
  have hc₀ : HasFDerivAt (fun q : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      (c • D₀.shell.differential 0) (T 0) := by
    simpa only [map_zero] using hc
  have hm := (hc₀.comp 0 T.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq hgerm
  rw [hT] at hm
  rw [referenceScalarReadout_eq_re_of_complexSlope D j U c hm,
    referenceScalarReadout_eq_re_of_complexSlope D₀ j U₀ c hc]

/-- The actual base-readout consumer requires only the adapted quarter-turn
of the differentiable base symbol, together with transport of the two
pre-trim symbols (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem normalizedPureReferenceBeta_determinant_scaling_of_quarterTurn_and_pretrimSymbols
    (D D₀ : AdaptedInfraredCutoffData) (u : ℝ)
    (hSymbols :
      let Δ := |D.A.toLinearEquiv.toLinearMap.det|
      let Δ₀ := |D₀.A.toLinearEquiv.toLinearMap.det|
      let l := fun _ : ℕ => Δ * u
      let l₀ := fun _ : ℕ => Δ₀ * u
      let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet D₀ l₀)
      ∀ j : ℕ,
        let U := criticalCanonicalReferenceUnrescaled D l R₀.z j
        let U₀ := criticalCanonicalReferenceUnrescaled D₀ l₀ R₀.z j
        let f := fun p : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => D₀.A.symm p)
        DifferentiableAt ℝ (fun q : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => q)) 0 ∧
        (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (-p.2, p.1) = Complex.I * f p) ∧
        (∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
          U.symbol 1 (jetQuadraticLabels 0) (fun _ => q) =
            U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => D₀.A.symm (D.A q))) ∧
        U.symbol 3 id 0 = ((Δ / Δ₀ : ℝ) : ℂ) * U₀.symbol 3 id 0) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let Δ₀ := |D₀.A.toLinearEquiv.toLinearMap.det|
    normalizedPureReferenceBeta D (fun _ => Δ * u) =
      fun j => Δ * (normalizedPureReferenceBeta D₀ (fun _ => Δ₀ * u) j / Δ₀) := by
  apply normalizedPureReferenceBeta_determinant_scaling_of_base_readouts
  dsimp only
  intro j
  obtain ⟨hd, hr, hg, h4⟩ := hSymbols j
  obtain ⟨c, hc⟩ := referenceComplexSlope_of_quarterTurn D₀ _ hd hr
  refine ⟨criticalReferenceScalarReadout_eq_of_transported_complexGerm D D₀ j _ _ c hc hg, ?_⟩
  refine (congrArg Complex.re h4).trans ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

end TiltedIsing.Impl.RG

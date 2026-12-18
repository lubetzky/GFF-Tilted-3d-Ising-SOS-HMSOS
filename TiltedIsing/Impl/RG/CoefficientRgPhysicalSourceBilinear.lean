-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric

/-! # The local bilinear of the physical one-source flow -/

public section

namespace TiltedIsing.Impl.RG

/-- Differentiate the physical raw kernel in a fixed source direction at zero.
For a single edge take the direction supported on that edge with value one. -/
@[expose] noncomputable def sourceRGRawOneSource {F : Finset CoefficientRgEdge}
    (δ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) : SourceRGRawKernel :=
  fun n α x => deriv (fun t : ℂ => δ (t • a) n α x) 0

/-- Zero quasi-momentum readout for an anchored one-source bilinear. Each of
the four ordered black-white flavor pairs is a separate argument
(§5.5.1 [`sec:bulk-sources`]). The positions are summed for a source at the origin. -/
@[expose] noncomputable def sourceRGRawBilinearReadout
    (K : SourceRGRawKernel) (w w' : Fin 2) : ℂ :=
  ∑' x : Fin 2 → ℤ × ℤ,
    K 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x

/-- Taking the one-source derivative commutes with the degree-two field
normalization. This is the free normalization step in the proof of Proposition 5.31 [`prop:source-flow-bound`]. -/
theorem sourceRGRawOneSource_normalize_two {F : Finset CoefficientRgEdge}
    (δ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (ζ : ℂ) (α : Fin 2 → JetLeg)
    (x : Fin 2 → ℤ × ℤ) :
    sourceRGRawOneSource (fun A => sourceRGRawNormalize ζ (δ A)) a 2 α x =
      ζ⁻¹ * sourceRGRawOneSource δ a 2 α x := by
  simp only [sourceRGRawOneSource, sourceRGRawNormalize, Nat.reduceDiv, pow_one,
    deriv_const_mul_field]

/-- On the normalized no-contraction term, the local bilinear is multiplied
by the inverse field ratio in every flavor pair (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawBilinearReadout_oneSource_normalize {F : Finset CoefficientRgEdge}
    (δ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (ζ : ℂ) (w w' : Fin 2) :
    sourceRGRawBilinearReadout (sourceRGRawOneSource
      (fun A => sourceRGRawNormalize ζ (δ A)) a) w w' =
      ζ⁻¹ * sourceRGRawBilinearReadout (sourceRGRawOneSource δ a) w w' := by
  simp only [sourceRGRawBilinearReadout, sourceRGRawOneSource_normalize_two, tsum_mul_left]

/-- The field ratio used by the actual raw source action agrees with the
causal scalar jet, after transport from the half chart (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.prescribedNormalization_eq_of_flowIsCausal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ} (h : O.FlowIsCausal) (j : ℕ) :
    O.prescribedHistory.normalization j =
      1 + ((criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)).z (j + 1) : ℂ) := by
  obtain ⟨t, x, -, -, -, hhistory, -, -, -, hprescribed, -⟩ := h
  rw [hprescribed, hhistory]
  rfl

/-- The zero-jet one-source subtraction gains a first power of the external
phase (Lemma 5.30 [`lem:source-endpoints-localization`]). The phase of the two external position variables is
linear in the external momenta, so an absolutely summable first moment pays
for this bound. -/
theorem sourceRGRawBilinear_remainder_le_of_firstMoment
    (k : (Fin 2 → ℤ × ℤ) → ℂ) (phase : (Fin 2 → ℤ × ℤ) → ℝ)
    (hm : Summable fun x => ‖k x‖ * |phase x|) :
    ‖∑' x, k x * (Complex.exp (Complex.I * (phase x : ℂ)) - 1)‖ ≤
      ∑' x, ‖k x‖ * |phase x| := by
  have hphase (x : Fin 2 → ℤ × ℤ) :
      ‖Complex.exp (Complex.I * (phase x : ℂ)) - 1‖ ≤ |phase x| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |Real.sin (phase x / 2)| ≤ 2 * |phase x / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
      _ = |phase x| := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hterm (x : Fin 2 → ℤ × ℤ) :
      ‖k x * (Complex.exp (Complex.I * (phase x : ℂ)) - 1)‖ ≤ ‖k x‖ * |phase x| := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hphase x) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hm)

/-- For the actual matched raw recursion, the degree-two readout of the
no-contraction term uses the causal normalization (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceFreeBilinearStep_of_flowIsCausal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ} (h : O.FlowIsCausal)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) (w w' : Fin 2) :
    let δ := sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory
      O.initialInteraction δ₀ j
    let z := (criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)).z (j + 1)
    sourceRGRawBilinearReadout (sourceRGRawOneSource
      (fun A => sourceRGRawNormalize (O.prescribedHistory.normalization j) (δ A)) a) w w' =
        (1 + (z : ℂ))⁻¹ * sourceRGRawBilinearReadout (sourceRGRawOneSource δ a) w w' := by
  intro δ z
  rw [sourceRGRawBilinearReadout_oneSource_normalize, O.prescribedNormalization_eq_of_flowIsCausal h]

/-! ## Statement

The above declarations implement the bilinear readout and free normalization in
the proof of Proposition 5.31 [`prop:source-flow-bound`] and the first-moment estimate of Lemma 5.30 [`lem:source-endpoints-localization`].

* The raw derivative uses the actual source argument along a single direction.
* The readout uses all four flavor pairs at zero external quasi-momenta.
* The normalized free term has multiplier `ζ⁻¹` on this degree. The
  prescribed value of `ζ` is `1 + z_{j+1}` of the causal matched history.
* Subtracting the zero-momentum phase leaves a term bounded by the absolutely
  summable first moment. This is a proof step toward the scale-dependent
  remainder bound.
-/

end TiltedIsing.Impl.RG

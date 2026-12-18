-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceUnitSource
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
import TiltedIsing.Impl.RG.O4ReferencePretrimLimits
import TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # Internal S5 calibrated source ratios

The field and source readouts use the S5 integration index.
All cutoff limits are at fixed integration index.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open Lozenge TiltedIsing.Impl.Reference GMT20Parameters

/-- **Lean condition for §5.7.1 [`sec:sharp-source-flow`].**
At the producer's fixed `MP` and on the compact liquid weight set `W`, choose the
radius, estimate constant and temperature threshold before the temperature,
slope, weight, and output. The two radius guards use the same radius in the
physical and adapted coupling units, as in `O4ReferenceLocalInputs`.
The bare real coupling is chosen for this member by its infrared match.
The source readout is the calibrated S5 ratio `o4GaussianCalibratedSource`, for each of the four
ordered chirality labels. The clauses for the four labels (amplitude, relative error, nonvanishing,
ratio bound, vanishing of `o4GaussianNormalizedSource` between distinct labels, and one real mass
power `ξm` for the two labels of opposite chiralities, with power zero for equal chiralities) are
conditions of this Lean definition, not statements of the paper. Proposition 5.50 [`thm:sharp-source-flow`]
treats only the two diagonal densities: with `q_{ω,0} = 1` it gives `q_{ω,j} = b_ω + O(δ 2^{-j/2})`
and `b_ω = 1 + O(δ)`, which corresponds to the clauses for equal chiralities. -/
@[expose] def O4ReferenceCalibratedRatios [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters) (F : TemperatureIndexedFamily (ℝ × ℝ))
    (W : CoefficientRgCompactLiquidWeightSet) : Prop :=
  ∃ r C β₀ : ℝ, 0 < r ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ (β : ℝ), β₀ ≤ β → ∀ (hβ : β ∈ (F.slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange),
    ∀ w ∈ W.weights, ∀ (D : AdaptedInfraredCutoffData)
      (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
    O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w →
    ∃ g : ℝ, |g| < r ∧ |g / o4Det D| < r ∧ |g| ≤ C * O.dBeta ∧
      o4GaussianInfraredCoupling D g = O.flow.lambdaLimit ∧
      (∀ j a a', a ≠ a' → o4GaussianNormalizedSource D g j a a' = 0) ∧
      ∃ ξm : ℝ, |ξm| ≤ C * O.dBeta ∧ ∀ a : O4SourceLabel,
        let ξa := if a.1 = a.2 then 0 else ξm
        let q := o4GaussianCalibratedSource D g a
        q 0 = 1 ∧
        (∃ (b : ℂ) (e : ℕ → ℂ), ‖b - 1‖ ≤ C * O.dBeta ∧ ∀ j : ℕ,
          ‖e j‖ ≤ C * O.dBeta * (2 : ℝ)^(-(j : ℝ) / 2) ∧
          q j = b * (((2 : ℝ)^(ξa * (j : ℝ)) : ℝ) : ℂ) * (1 + e j)) ∧
        (∀ j, q j ≠ 0) ∧
        ∀ j k : ℕ, ‖q k / q j‖ ≤ C * (2 : ℝ)^(C * O.dBeta * |(k : ℝ) - j|)

/-- For every ordered label, the calibrated S5 coefficient is the raw
source divided by the field factor in the same shell, then divided by
the resulting scale-zero coefficient. -/
theorem o4GaussianCalibratedSource_eq_raw_div_field_of_pos
    (D : AdaptedInfraredCutoffData) (g : ℝ) (a : O4SourceLabel) (j : ℕ)
    (hZ : 0 < o4GaussianField D g j) :
    o4GaussianCalibratedSource D g a j =
      (o4GaussianRawSource D g j a / (o4GaussianField D g j : ℂ)) /
        (o4GaussianRawSource D g 0 a / (o4GaussianField D g 0 : ℂ)) := by
  have hZ' : (o4GaussianField D g j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hZ.ne'
  rw [o4GaussianCalibratedSource, o4GaussianRawSource, o4GaussianRawSource, o4GaussianField,
    Complex.ofReal_one, mul_div_cancel_right₀ _ hZ', mul_one, div_one]

/-- The finite-UV, infinite-period normalized source jet in S5's incoming
field units. The first band carries no kinetic absorption. -/
@[expose] noncomputable def o4CutoffNormalizedSource (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (a a' : O4SourceLabel) : ℂ :=
  let z := if j = 0 then 0 else (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)
  o4GaussianSourceJet D g N j a a' / (1 + z)

/-- **Lean condition for §5.7.1 [`sec:sharp-source-flow`].**
At one matched coupling, first send the period to infinity at each UV
cutoff and shell, then remove the UV cutoff at fixed shell. This order of limits is auxiliary to the
Lean proof and reverses the paper's: Lemma 5.49 [`lem:gaussian-uv-input`] lets the kernels converge
first as the UV cutoff is removed and then as the volume grows, and eq. (5.68) [`eq:tested-density-ward`]
also takes the UV limit before the volume limit. Positive
fields and a nonzero scale-zero diagonal coefficient allow the scalar
calibration. The off-diagonal entries vanish in the four-label basis. -/
structure O4ReferenceSourceCalibrationAt (D : AdaptedInfraredCutoffData)
    (g d C : ℝ) : Prop where
  periodLimit : ∀ N j a a', Tendsto (o4GaussianFiniteSourceJet D g N j a a') atTop
    (𝓝 (o4GaussianSourceJet D g N j a a'))
  cutoffLimit : ∀ j a a', Tendsto (fun N => o4CutoffNormalizedSource D g N j a a') atTop
    (𝓝 (o4GaussianNormalizedSource D g j a a'))
  fieldPos : ∀ j, 0 < o4GaussianField D g j
  scaleZero : ∀ a, ‖o4GaussianNormalizedSource D g 0 a a - 1‖ ≤ C * d
  scaleZero_ne : ∀ a, o4GaussianNormalizedSource D g 0 a a ≠ 0
  diagonal : ∀ j a a', a ≠ a' → o4GaussianNormalizedSource D g j a a' = 0

/-- A bound on the UV endpoint's diagonal entry transfers to scale zero
after UV removal. The field rescaling at this index is the identity. -/
theorem o4GaussianNormalizedSource_zero_sub_one_le_of_cutoff_bound
    {D : AdaptedInfraredCutoffData} {g A : ℝ} {a : O4SourceLabel}
    (hUV : Tendsto (fun N => o4GaussianSourceJet D g N 0 a a) atTop
      (𝓝 (o4GaussianNormalizedSource D g 0 a a)))
    (hbound : ∀ N, ‖o4GaussianSourceJet D g N 0 a a - 1‖ ≤ A) :
    ‖o4GaussianNormalizedSource D g 0 a a - 1‖ ≤ A :=
  le_of_tendsto' (hUV.sub_const 1).norm hbound

/-- On the same Gaussian as the ordinary matched readout, the marked
pre-absorption jet limit gives the normalized UV limit. The nonzero
divisor follows from the ordinary scalar reserve. -/
theorem o4CutoffNormalizedSource_tendsto_of_matchedReadout
    {D : AdaptedInfraredCutoffData} {κ ρ g : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (H : O4GaussianMatchedReadout D O g) (j : ℕ) (a a' : O4SourceLabel)
    (hUV : ∃ Y, Tendsto (fun N => o4GaussianSourceJet D g N j a a') atTop (𝓝 Y)) :
    Tendsto (fun N => o4CutoffNormalizedSource D g N j a a') atTop
      (𝓝 (o4GaussianNormalizedSource D g j a a')) := by
  obtain ⟨Y, hY⟩ := hUV
  obtain ⟨ν, _, hfinite, hjet, _, _⟩ := H
  cases j with
  | zero =>
    have h : o4GaussianNormalizedSource D g 0 a a' = Y := by
      simpa only [o4GaussianNormalizedSource, ite_true, add_zero, div_one] using hY.limUnder_eq
    simpa only [o4CutoffNormalizedSource, ite_true, add_zero, div_one, h] using hY
  | succ j =>
    obtain ⟨_, _, _, _, hlimit, _, _⟩ := hjet (j+1)
    obtain ⟨z, hz⟩ : ∃ z, Tendsto
        (fun N => (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N (j+1)))
        atTop (𝓝 z) := ⟨_, hlimit.snd_nhds⟩
    have hzsmall : ‖z‖ ≤ 1 / 2 :=
      le_of_tendsto' hz.norm (fun N => ((hfinite N (j+1)).2.2.1 (Nat.succ_ne_zero j)).le)
    have hz₁ : (1 : ℂ) + z ≠ 0 := by
      intro he
      have hz' : z = -1 := eq_neg_of_add_eq_zero_right he
      norm_num [hz'] at hzsmall
    have hlim := hY.div (hz.const_add 1) hz₁
    have h : o4GaussianNormalizedSource D g (j+1) a a' = Y / (1 + z) := by
      simpa only [o4GaussianNormalizedSource, ite_eq_right (Nat.succ_ne_zero j), Pi.div_def] using
        hlim.limUnder_eq
    simpa only [o4CutoffNormalizedSource, ite_eq_right (Nat.succ_ne_zero j), h, Pi.div_def] using hlim

/-- Finite-band vanishing supplies the marked limits and diagonality
for a mixed matrix entry. -/
theorem o4GaussianSourceLimits_of_finite_zero
    {D : AdaptedInfraredCutoffData} {g : ℝ} {j : ℕ} {a a' : O4SourceLabel}
    (hL : ∀ N, ∀ᶠ L : ℝ in atTop, o4GaussianFiniteSourceJet D g N j a a' L = 0) :
    (∀ N, Tendsto (o4GaussianFiniteSourceJet D g N j a a') atTop
      (𝓝 (o4GaussianSourceJet D g N j a a'))) ∧
    Tendsto (fun N => o4CutoffNormalizedSource D g N j a a') atTop
      (𝓝 (o4GaussianNormalizedSource D g j a a')) ∧
    o4GaussianNormalizedSource D g j a a' = 0 := by
  have hPeriod (N : ℕ) : Tendsto (o4GaussianFiniteSourceJet D g N j a a') atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((hL N).mono fun _ h => h.symm)
  have hjet (N : ℕ) : o4GaussianSourceJet D g N j a a' = 0 :=
    (hPeriod N).limUnder_eq
  have hUV : Tendsto (fun N => o4CutoffNormalizedSource D g N j a a') atTop (𝓝 0) := by
    simpa only [o4CutoffNormalizedSource, hjet, zero_div] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))
  have h := hUV.limUnder_eq
  change o4GaussianNormalizedSource D g j a a' = 0 at h
  exact ⟨fun N => (hjet N).symm ▸ hPeriod N, h.symm ▸ hUV, h⟩

/-- Reduction of source calibration at the matched coupling to the
interacting diagonal marked estimates and the mixed density rotation.
Field positivity and the nonzero absorption divisors come from the
ordinary matched readout. Independent chirality charges give the
remaining mixed entries. -/
theorem o4ReferenceSourceCalibrationAt_of_marked_estimates
    {D : AdaptedInfraredCutoffData} {κ ρ g C : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (H : O4GaussianMatchedReadout D O g) (hsmall : C * O.dBeta < 1)
    (hPeriod : ∀ N j a, Tendsto (o4GaussianFiniteSourceJet D g N j a a) atTop
      (𝓝 (o4GaussianSourceJet D g N j a a)))
    (hUV : ∀ j a, ∃ Y, Tendsto (fun N => o4GaussianSourceJet D g N j a a) atTop (𝓝 Y))
    (hzero : ∀ N a, ‖o4GaussianSourceJet D g N 0 a a - 1‖ ≤ C * O.dBeta)
    (hrotation : ∀ N j (a a' : O4SourceLabel), a ≠ a' → a.1 = a.2 → a'.1 = a'.2 →
      ∀ᶠ L : ℝ in atTop,
        let read := fun n => o4BilinearModeReadout (o4UVRadius D N) L
          (o4GaussianSourcePotential D g N a j L) n a'
        ∀ n : ℤ × ℤ, read (-n.2 - 1, n.1) = -read n) :
    O4ReferenceSourceCalibrationAt D g O.dBeta C := by
  have hcut := fun j a =>
    o4CutoffNormalizedSource_tendsto_of_matchedReadout H j a a (hUV j a)
  have hinit (a : O4SourceLabel) : ‖o4GaussianNormalizedSource D g 0 a a - 1‖ ≤ C * O.dBeta :=
    o4GaussianNormalizedSource_zero_sub_one_le_of_cutoff_bound
      (by simpa only [o4CutoffNormalizedSource, ite_true, add_zero, div_one] using hcut 0 a)
      (fun N => hzero N a)
  have hfinite (N j : ℕ) (a a' : O4SourceLabel) (hne : a ≠ a') :
      ∀ᶠ L : ℝ in atTop, o4GaussianFiniteSourceJet D g N j a a' L = 0 := by
    by_cases hd : a.1 = a.2 ∧ a'.1 = a'.2
    · exact (hrotation N j a a' hne hd.1 hd.2).mono
        (fun L h => o4GaussianFiniteSourceJet_eq_zero_of_quarterTurn D g N j a a' L h)
    · exact Eventually.of_forall fun L =>
        o4GaussianFiniteSourceJet_offDiag_of_mass D g N j L hne (not_and_or.mp hd)
  have hoff := fun j a a' hne =>
    o4GaussianSourceLimits_of_finite_zero (fun N => hfinite N j a a' hne)
  refine ⟨?_, ?_, o4GaussianField_pos_of_matchedReadout H, hinit, ?_,
    fun j a a' hne => (hoff j a a' hne).2.2⟩
  · intro N j a a'
    rcases eq_or_ne a a' with rfl | hne
    · exact hPeriod N j a
    · exact (hoff j a a' hne).1 N
  · intro j a a'
    rcases eq_or_ne a a' with rfl | hne
    · exact hcut j a
    · exact (hoff j a a' hne).2.1
  · intro a ha
    have h := hinit a
    rw [ha, zero_sub, norm_neg, norm_one] at h
    exact (not_lt_of_ge h) hsmall

end TiltedIsing.Impl.RG

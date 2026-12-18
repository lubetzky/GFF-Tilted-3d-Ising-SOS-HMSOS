-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceDensityQuarterTurn
public import TiltedIsing.Impl.RG.O4ReferenceNormalizationRatio
import all TiltedIsing.Impl.RG.O4ReferenceDensityQuarterTurn
import all TiltedIsing.Impl.RG.O4ReferenceQuarterTurnReadout
import TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # Ordinary cutoff data used by the marked S5 readouts -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- **Lean condition for §5.7.1 [`sec:sharp-source-flow`].**
The finite ordinary local values have a period limit at each UV cutoff
and shell, the scalar absorption lies in the fixed half-unit reserve
after shell zero, and the actual ordinary scalar and quartic readout
has its cutoff limit at each fixed shell. This is the ordinary cutoff
premise used by field positivity and mixed density rotation. Taking the period limit at fixed UV
cutoff before the cutoff limit is an auxiliary order of the Lean proof; Lemma 5.49 [`lem:gaussian-uv-input`]
takes the UV limit first and then the volume limit. -/
structure O4ReferenceOrdinaryCutoffControl (D : AdaptedInfraredCutoffData) (g : ℝ) : Prop where
  periodLocal : ∀ N j, LocalValuesConverge (o4UVRadius D N)
    (fun L => logNormalized (o4GaussianWeight D g N j L))
  scalarReserve : ∀ N j : ℕ, j ≠ 0 →
    ‖(gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)‖ < 1/2
  cutoffJets : ∀ j, ∃ B : ℂ × ℂ, Tendsto (fun N =>
    ((o4Det D : ℂ) * (o4GaussianJets D g N j).quartic,
      (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j))) atTop (𝓝 B)

/-- The ordinary cutoff data can be read directly from the ordinary
Gaussian construction in the existing matched readout. -/
theorem o4ReferenceOrdinaryCutoffControl_of_matchedReadout
    {D : AdaptedInfraredCutoffData} {κ ρ g : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (H : O4GaussianMatchedReadout D O g) : O4ReferenceOrdinaryCutoffControl D g := by
  obtain ⟨ν, hν, hfinite, hjet, _, _⟩ := H
  refine ⟨fun N j => (hfinite N j).2.1, fun N j => (hfinite N j).2.2.1, ?_⟩
  exact fun j => ⟨_, (hjet j).2.2.2.2.1⟩

private theorem o4AbsorptionLimit_nonzero
    {D : AdaptedInfraredCutoffData} {g : ℝ} {j : ℕ} {z : ℂ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (hj : j ≠ 0)
    (hz : Tendsto (fun N => (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j))
      atTop (𝓝 z)) : 1 + z ≠ 0 := by
  have hs : ‖z‖ ≤ 1/2 := le_of_tendsto' hz.norm (fun N => (H.scalarReserve N j hj).le)
  intro h
  have he : z = -1 := eq_neg_of_add_eq_zero_right h
  norm_num [he] at hs

/-- Complex ordinary jet convergence and the scalar reserve give
convergence of the real ordinary readout in the field units of S5. -/
theorem o4CutoffOrdinary_tendsto_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} {g : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (j : ℕ) :
    Tendsto (fun N => o4CutoffOrdinary D g N j) atTop (𝓝 (o4GaussianOrdinary D g j)) := by
  obtain ⟨B, hB⟩ := H.cutoffJets j
  obtain ⟨C, hC⟩ := H.cutoffJets (j+1)
  let z (N : ℕ) := if j = 0 then 0 else
    (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)
  have hZ : ∃ Z : ℂ, Tendsto z atTop (𝓝 Z) ∧ 1 + Z ≠ 0 := by
    by_cases hj : j = 0
    · exact ⟨0, by simpa only [z, hj, ite_true] using tendsto_const_nhds, by simp⟩
    · refine ⟨B.2, ?_, o4AbsorptionLimit_nonzero H hj hB.snd_nhds⟩
      simpa only [z, ite_eq_right hj] using hB.snd_nhds
  obtain ⟨Z, hZ, hZ₁⟩ := hZ
  have hQ := hB.fst_nhds.div ((hZ.const_add 1).pow 2) (pow_ne_zero _ hZ₁)
  have hR := (Complex.continuous_re.tendsto _).comp hQ
  have hS := (Complex.continuous_re.tendsto _).comp hC.snd_nhds
  have he (N : ℕ) : o4CutoffOrdinary D g N j =
      ((((o4Det D : ℂ) * (o4GaussianJets D g N j).quartic) / (1 + z N)^2).re,
        ((gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N (j+1))).re) := by
    unfold o4CutoffOrdinary z
    rw [mul_div_assoc, Complex.re_ofReal_mul]
  have h := (hR.prodMk_nhds hS).congr (fun N => (he N).symm)
  rw [o4GaussianOrdinary, h.limUnder_eq]
  exact h

/-- A convergent marked jet, including any later-shell diagonal entry,
can be normalized and passed to the UV limit using the ordinary cutoff
control on the same coupling. -/
theorem o4CutoffNormalizedSource_tendsto_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} {g : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (j : ℕ) (a a' : O4SourceLabel)
    (hUV : ∃ Y, Tendsto (fun N => o4GaussianSourceJet D g N j a a') atTop (𝓝 Y)) :
    Tendsto (fun N => o4CutoffNormalizedSource D g N j a a') atTop
      (𝓝 (o4GaussianNormalizedSource D g j a a')) := by
  obtain ⟨Y, hY⟩ := hUV
  have hL : ∃ X, Tendsto (fun N => o4CutoffNormalizedSource D g N j a a') atTop (𝓝 X) := by
    by_cases hj : j = 0
    · exact ⟨Y, by simpa only [o4CutoffNormalizedSource, hj, ite_true, add_zero, div_one] using hY⟩
    · obtain ⟨J, hJ⟩ := H.cutoffJets j
      have hz := hJ.snd_nhds
      have h := hY.div (hz.const_add 1) (o4AbsorptionLimit_nonzero H hj hz)
      exact ⟨_, by simpa only [o4CutoffNormalizedSource, ite_eq_right hj, Pi.div_def] using h⟩
  obtain ⟨X, hX⟩ := hL
  change Tendsto (fun N => o4CutoffNormalizedSource D g N j a a') atTop
    (𝓝 (limUnder atTop (fun N => o4CutoffNormalizedSource D g N j a a')))
  rw [hX.limUnder_eq]
  exact hX

/-- The field product is positive using only the ordinary cutoff data. -/
theorem o4GaussianField_pos_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} {g : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (j : ℕ) :
    0 < o4GaussianField D g j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    rw [o4GaussianField]
    have hz := o4GaussianOrdinary_scalar_abs_le_of_cutoffReserve D g (o4CutoffOrdinary_tendsto_of_ordinaryCutoffControl H) H.scalarReserve j
    exact mul_pos ih (by linarith [(abs_le.mp hz).1])

private theorem o4TurnWeight_fixed_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} {g : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (N j : ℕ) (a : O4SourceLabel)
    (L : ℝ) (hL : 0 < L) :
    let b := o4UVRadius D N
    let hb : 0 < b := mul_pos (by positivity) (gmt20MatchingRadius_pos D)
    turnOneSource (o4ExteriorQuarterTurn b L hb hL) (o4TurnPhase a.1)⁻¹
      (o4GaussianSourceWeight D g N a j L) = o4GaussianSourceWeight D g N a j L :=
  o4TurnWeight_fixed_of_localValuesConverge D g N a (H.periodLocal N) j L hL

/-- Every unit-source direction has zero vacuum coefficient at positive
period, by the adapted quarter-turn acting on the finite weight. -/
theorem o4GaussianSourceWeight_scalarPart_eq_zero_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} {g : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (N j : ℕ) (a : O4SourceLabel)
    (L : ℝ) (hL : 0 < L) :
    scalarPart (o4GaussianSourceWeight D g N a j L).snd = 0 := by
  let b := o4UVRadius D N
  have hb : 0 < b := mul_pos (by positivity : 0 < (2 : ℝ)^N) (gmt20MatchingRadius_pos D)
  let X := o4GaussianSourceWeight D g N a j L
  let c := o4TurnPhase a.1
  have hc : c ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    simp [c, o4TurnPhase, Complex.mul_re] at h
  have hi := congrArg (fun Y => scalarPart (TrivSqZeroExt.snd Y))
    (o4TurnWeight_fixed_of_ordinaryCutoffControl H N j a L hL)
  change scalarPart (c⁻¹ • o4ExteriorQuarterTurn b L hb hL X.snd) = scalarPart X.snd at hi
  rw [map_smul, o4ExteriorQuarterTurn_scalarPart, smul_eq_mul] at hi
  have hv : (c⁻¹ - 1) * scalarPart X.snd = 0 := by
    rw [sub_mul, one_mul, hi, sub_self]
  exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr fun he => hc (inv_eq_one.mp he))

/-- The finite S5 mixed density readout is odd under the adapted
quarter-turn. It uses the local period limits of the ordinary cutoff
control at the same bare coupling. -/
theorem o4GaussianMixedDensity_quarterTurn_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} {g : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (N j : ℕ) (a a' : O4SourceLabel)
    (hne : a ≠ a') (ha : a.1 = a.2) (ha' : a'.1 = a'.2) :
    ∀ᶠ L : ℝ in atTop,
      let read := fun n => o4BilinearModeReadout (o4UVRadius D N) L
        (o4GaussianSourcePotential D g N a j L) n a'
      ∀ n : ℤ × ℤ, read (-n.2 - 1, n.1) = -read n := by
  let b := o4UVRadius D N
  have hb : 0 < b := mul_pos (by positivity : 0 < (2 : ℝ)^N) (gmt20MatchingRadius_pos D)
  have hphase : o4TurnPhase a.1 ≠ 0 := o4TurnPhase_ne_zero _
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only
  intro n
  let T := o4ExteriorQuarterTurn b L hb hL
  let c := (o4TurnPhase a.1)⁻¹
  let W := o4GaussianSourceWeight D g N a j L
  let X := o4GaussianSourcePotential D g N a j L
  have hw : turnOneSource T c W = W :=
    o4TurnWeight_fixed_of_ordinaryCutoffControl H N j a L hL
  have hl : turnOneSource T c (o4LogNormalizedOneSource W) = o4LogNormalizedOneSource W := by
    rw [turnOneSource_log T c (o4ExteriorQuarterTurn_scalarPart b L hb hL), hw]
  have he := congrArg TrivSqZeroExt.snd hl
  change c • T X = X at he
  have hX : T X = o4TurnPhase a.1 • X := by
    have h := congrArg (fun Z : Alg (irDim b L) => o4TurnPhase a.1 • Z) he
    simpa only [c, smul_smul, mul_inv_cancel₀ hphase, one_smul] using h
  have hp := o4BilinearModeReadout_quarterTurn b L hb hL X n a'
  change o4BilinearModeReadout b L (T X) (referenceDensityQuarterTurn n) a' = _ at hp
  rw [hX, ← o4BilinearModeFunctional_apply, map_smul, smul_eq_mul,
    o4BilinearModeFunctional_apply, o4TurnPhase_opposite_of_density hne ha ha', neg_mul] at hp
  change o4BilinearModeReadout b L X (referenceDensityQuarterTurn n) a' =
    -o4BilinearModeReadout b L X n a'
  apply mul_left_cancel₀ hphase
  rwa [mul_neg]

/-- The actual Step 1 calibration consumes the diagonal cutoff limits
and the matching-scale deviation. The ordinary cutoff premise supplies
both field positivity and the mixed density symmetry. -/
theorem o4ReferenceSourceCalibrationAt_of_ordinaryCutoffControl_and_diagonal_estimates
    {D : AdaptedInfraredCutoffData} {g d C : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (hsmall : C*d < 1)
    (hPeriod : ∀ N j a, Tendsto (o4GaussianFiniteSourceJet D g N j a a) atTop
      (𝓝 (o4GaussianSourceJet D g N j a a)))
    (hUV : ∀ j a, ∃ Y, Tendsto (fun N => o4GaussianSourceJet D g N j a a) atTop (𝓝 Y))
    (hzero : ∀ N a, ‖o4GaussianSourceJet D g N 0 a a - 1‖ ≤ C*d) :
    O4ReferenceSourceCalibrationAt D g d C := by
  have hcut (j : ℕ) (a : O4SourceLabel) :=
    o4CutoffNormalizedSource_tendsto_of_ordinaryCutoffControl H j a a (hUV j a)
  have hinit (a : O4SourceLabel) : ‖o4GaussianNormalizedSource D g 0 a a - 1‖ ≤ C*d :=
    o4GaussianNormalizedSource_zero_sub_one_le_of_cutoff_bound
      (by simpa only [o4CutoffNormalizedSource, ite_true, add_zero, div_one] using hcut 0 a)
      (fun N => hzero N a)
  have hfinite (N j : ℕ) (a a' : O4SourceLabel) (hne : a ≠ a') :
      ∀ᶠ L : ℝ in atTop, o4GaussianFiniteSourceJet D g N j a a' L = 0 := by
    by_cases hd : a.1 = a.2 ∧ a'.1 = a'.2
    · exact (o4GaussianMixedDensity_quarterTurn_of_ordinaryCutoffControl H N j a a'
        hne hd.1 hd.2).mono
        (fun L h => o4GaussianFiniteSourceJet_eq_zero_of_quarterTurn D g N j a a' L h)
    · exact Eventually.of_forall fun L =>
        o4GaussianFiniteSourceJet_offDiag_of_mass D g N j L hne (not_and_or.mp hd)
  have hoff (j : ℕ) (a a' : O4SourceLabel) (hne : a ≠ a') :=
    o4GaussianSourceLimits_of_finite_zero (fun N => hfinite N j a a' hne)
  refine ⟨?_, ?_, o4GaussianField_pos_of_ordinaryCutoffControl H, hinit, ?_,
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

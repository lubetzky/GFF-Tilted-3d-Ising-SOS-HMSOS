-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferencePretrimLimits
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CriticalFlowTailContraction
import TiltedIsing.Impl.RG.MatchedSourceNormalizationComparison
import Mathlib.Tactic

/-! # Normalization of the smooth Gaussian reference on the matched history

§5.7.1 [`sec:sharp-source-flow`]. The finite-cutoff kinetic reserve
passes to the Gaussian ordinary history. The two ordinary marks then
control the ratio of the physical and Gaussian field normalizations.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

/-- The ordinary UV limit inherits the closed absorption reserve from
the finite-cutoff Gaussian kinetic jet. The proof uses each UV limit
at its fixed shell (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem o4GaussianOrdinary_scalar_abs_le_of_cutoffReserve
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (hUV : ∀ j, Tendsto (fun N => o4CutoffOrdinary D g N j) atTop
      (𝓝 (o4GaussianOrdinary D g j)))
    (hReserve : ∀ N j : ℕ, j ≠ 0 →
      ‖(gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)‖ < 1 / 2)
    (j : ℕ) : |(o4GaussianOrdinary D g j).2| ≤ 1 / 2 := by
  apply le_of_tendsto' ((continuous_abs.tendsto _).comp (hUV j).snd_nhds)
  intro N
  exact (Complex.abs_re_le_norm _).trans (hReserve N (j+1) (Nat.succ_ne_zero j)).le

/-- The positivity premise of the S5 field readout follows on the given
coupling disc from convergence of the ordinary pair and the finite-cutoff
kinetic reserve on that disc. Both assumptions quantify over the entire disc. -/
theorem o4GaussianField_pos_of_cutoffReserve
    (D : AdaptedInfraredCutoffData) (r : {x : ℝ // 0 < x})
    (hUV : ∀ g : ℝ, |g| < r.val → ∀ j, Tendsto (fun N => o4CutoffOrdinary D g N j)
      atTop (𝓝 (o4GaussianOrdinary D g j)))
    (hReserve : ∀ g : ℝ, |g| < r.val → ∀ N j : ℕ, j ≠ 0 →
      ‖(gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)‖ < 1 / 2) :
    ∀ g : ℝ, |g| < r.val → ∀ j, 0 < o4GaussianField D g j := by
  intro g hg j
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    rw [o4GaussianField]
    have hz := o4GaussianOrdinary_scalar_abs_le_of_cutoffReserve D g (hUV g hg) (hReserve g hg) j
    exact mul_pos ih (by linarith [(abs_le.mp hz).1])

/-- Special endpoints of the running readout on the original disc. The
field factor is supplied by the cutoff construction rather than a separate
positivity hypothesis (§5.7.1 [`sec:sharp-source-flow`], GMT20 (6.159)). -/
theorem o4GaussianRunningReadout_normalized_of_cutoffReserve
    (D : AdaptedInfraredCutoffData) (r : {x : ℝ // 0 < x})
    (hUV : ∀ g : ℝ, |g| < r.val → ∀ j, Tendsto (fun N => o4CutoffOrdinary D g N j)
      atTop (𝓝 (o4GaussianOrdinary D g j)))
    (hReserve : ∀ g : ℝ, |g| < r.val → ∀ N j : ℕ, j ≠ 0 →
      ‖(gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)‖ < 1 / 2)
    (η ηm : ℝ → ℝ) {g : ℝ} (hg : |g| < r.val) (j : ℕ) :
    let Q := o4GaussianRunningReadout D r
      (o4GaussianField_pos_of_cutoffReserve D r hUV hReserve) η ηm
    let h : ℤ := -1 - (j : ℤ)
    Q.Yd g h / ((Q.Z g (h-1)).val : ℂ) = o4GaussianNormalizedSource D g j (1, 1) (1, 1) ∧
    Q.Ym g h / ((Q.Z g (h-1)).val : ℂ) = o4GaussianNormalizedSource D g j (1, -1) (1, -1) :=
  o4GaussianRunningReadout_normalized_of_lt D r
    (o4GaussianField_pos_of_cutoffReserve D r hUV hReserve) η ηm hg j

private theorem o4NormalizationRatio_threshold (MP : CoefficientRgMatchedFlowParameters)
    (C : {x : ℝ // 0 < x}) :
    ∃ β₀ > (0 : ℝ), ∀ β ≥ β₀,
      let d := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
      MP.C * d ^ 2 ≤ 1 / 2 ∧ 2 * (C.val * d) * (1 - criticalTailRatio)⁻¹ ≤ 1 := by
  have hd := firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hPhysical := (hd.pow 2).const_mul MP.C
  have hSmall := ((hd.const_mul C.val).const_mul (2 : ℝ)).mul_const (1 - criticalTailRatio)⁻¹
  simp only [zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, zero_mul] at hPhysical hSmall
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.1
    ((hPhysical.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hSmall.eventually (Iio_mem_nhds zero_lt_one)))
  refine ⟨max 1 β₁, zero_lt_one.trans_le (le_max_left _ _), fun β hβ => ?_⟩
  obtain ⟨hP, hS⟩ := hβ₁ β ((le_max_right _ _).trans hβ)
  exact ⟨hP.le, hS.le⟩

variable [LinearOrder FieldOccurrence] {MP : CoefficientRgMatchedFlowParameters}
    {F : RGAdmissible (ℝ × ℝ)} {ι : Type*} {M : ι → O4MatchedMember MP F}
    {C : {x : ℝ // 0 < x}}

/-- **Statement, §5.7.1 [`sec:sharp-source-flow`].** Apply this at the
same bare coupling `g` and ordinary-history bound furnished by
`ordinaryHistory_of_o4ReferenceLocalInputs`. The actual physical field
normalization divided by the smooth Gaussian field normalization is a
positive constant times a geometric relative error. The temperature
threshold and both error constants precede `i` and `g`. The only inputs
for the reference are the matched readout and ordinary-history estimate. -/
theorem o4ReferenceNormalizationRatio_of_ordinaryHistory :
    ∃ β₀ > (0 : ℝ), ∀ i, β₀ ≤ (M i).output.beta →
      ∀ {g : ℝ}, O4GaussianMatchedReadout (M i).D (M i).output g →
        (∀ j, o4OrdinaryMark (M i).output j (o4GaussianOrdinary (M i).D g j) ≤
          C.val * (M i).output.dBeta * (2 : ℝ)^(-criticalHistoryExponent * j)) →
        ∃ a : ℝ, 0 < a ∧ |a - 1| ≤ 4 * C.val * (1 - criticalTailRatio)⁻¹ * (M i).output.dBeta ∧
          ∀ j : ℕ, ∃ E : ℝ,
            |E| ≤ 4 * C.val * (1 - criticalTailRatio)⁻¹ * (M i).output.dBeta *
              (2 : ℝ)^(-criticalHistoryExponent * j) ∧
            (M i).output.referenceNormalization j / o4GaussianField (M i).D g j = a * (1 + E) := by
  obtain ⟨β₀, hβ₀, hthreshold⟩ := o4NormalizationRatio_threshold MP C
  refine ⟨β₀, hβ₀, fun i hβ g hmatch hmark => ?_⟩
  let O := (M i).output
  let Z := O.referenceNormalization
  let z (j : ℕ) := Z (j+1) / Z j - 1
  let zR (j : ℕ) := (o4GaussianOrdinary (M i).D g j).2
  obtain ⟨_, _, hCd, hcd, _, _, _, hphys, _, hcausal, _⟩ := (M i).matched
  have hd : O.dBeta = MP.Cd * Real.exp (-MP.cd * Real.rpow O.beta (2 / 5 : ℝ)) := by
    rw [O.dBeta_eq, hCd, hcd]
  obtain ⟨hPhysSmall, hLogSmall⟩ := hthreshold O.beta hβ
  rw [← hd] at hPhysSmall hLogSmall
  have hZStep (j : ℕ) : Z (j+1) = Z j * (1 + z j) := by
    rw [show 1 + z j = Z (j+1) / Z j by dsimp [z]; ring]
    rw [mul_div_left_comm, div_self (O.referenceNormalization_pos j).ne', mul_one]
  have hZ0 : Z 0 = o4GaussianField (M i).D g 0 := by
    obtain ⟨_, _, _, _, _, _, _, hZ, _⟩ := hcausal
    change O.referenceNormalization 0 = 1
    rw [hZ, ReferenceNormalizationRecursion.Z_zero]
  have hz (j : ℕ) : 1 / 2 ≤ 1 + z j := by
    have h := (hphys.2.2.2 j).trans hPhysSmall
    exact (by linarith [(abs_le.mp h).1] : 1 / 2 ≤ 1 + z j)
  have hzR (j : ℕ) : 1 / 2 ≤ 1 + zR j := by
    obtain ⟨ν, hν, hfinite, hjet, _, _⟩ := hmatch
    have hUV (k : ℕ) : Tendsto (fun N => o4CutoffOrdinary (M i).D g N k) atTop
        (𝓝 (o4GaussianOrdinary (M i).D g k)) := by
      have hp := (hjet k).2.2.2.2.2.1
      rw [o4GaussianOrdinary, hp.limUnder_eq]
      exact hp
    have hReserve := o4GaussianOrdinary_scalar_abs_le_of_cutoffReserve (M i).D g
      hUV (fun N k => (hfinite N k).2.2.1) j
    linarith [(abs_le.mp hReserve).1]
  have hDiff (j : ℕ) : |z j - zR j| ≤ (C.val * O.dBeta) * criticalTailRatio ^ j := by
    rw [criticalTailRatio_pow_eq]
    simpa only [neg_mul] using (le_add_of_nonneg_left (abs_nonneg _)).trans (hmark j)
  obtain ⟨a, ha, haErr, hRatio⟩ := matchedReferenceRatio_of_incrementBound Z
    (o4GaussianField (M i).D g) z zR O.referenceNormalization_pos
    (o4GaussianField_pos_of_matchedReadout hmatch) hZ0 hZStep
    (fun _ => rfl) hz hzR criticalTailRatio_pos.le criticalTailRatio_lt_one hDiff hLogSmall
  refine ⟨a, ha, ?_, fun j => ?_⟩
  · simpa only [O, mul_assoc, mul_left_comm, mul_comm] using haErr
  obtain ⟨E, hE, hEq⟩ := hRatio j
  refine ⟨E, ?_, hEq⟩
  rw [show -criticalHistoryExponent * (j : ℝ) = -(criticalHistoryExponent * (j : ℝ)) by ring,
    ← criticalTailRatio_pow_eq]
  simpa only [O, mul_assoc, mul_left_comm, mul_comm] using hE

end TiltedIsing.Impl.RG

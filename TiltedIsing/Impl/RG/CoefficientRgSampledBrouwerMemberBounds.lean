-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledBrouwerHistoryBounds
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedOutputConstruction
import Mathlib.Tactic

/-! # Bounds for the solved history at the sampled matching point -/

public section

namespace TiltedIsing.Impl.RG

/-- One choice of constant gives both the linear history rate and the
quadratic scalar-normalization rate. The history is the solved
compensated history at the Brouwer point. Its signed initial readout and
all-scale tree witnesses serve directly as membership fields
(Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgSampledBrouwerMemberBounds_of_history
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (MP : CoefficientRgMatchedFlowParameters) (D : AdaptedInfraredCutoffData)
      (V : JetKernel D.shell.p) (_hV : V.PhysicalReal) (x : SourceCriticalCoordinates)
      (t δ d r : ℝ), B ≤ MP.C → 0 ≤ δ → δ ≤ d → d ≤ 1 → |t| ≤ d →
      (D.shell.dStar.val ≤ 1) → 0 < MP.ε → MP.ε ≤ r → 0 ≤ MP.ρ → MP.ρ ≤ MP.ε →
      |t| + criticalFlowHistoryDecayConstant * MP.ρ ≤ MP.ε → |t| < r →
      ‖x‖ ≤ MP.ρ →
      let H := sourceCriticalHistoryOfCoordinates t x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let s := infraredScale (criticalHalfCutoff D).shell 0
      let beta := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j)
      SourceCriticalHistoryReal H →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H →
      V.localReadout s =
        (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 →
      (∀ e u : ℝ, 0 < e → e ≤ r → 0 ≤ u →
        CoefficientRgSampledTwoHistoryBounds beta s e u δ C) →
      criticalTailConstant * (C * (δ + MP.ε * (MP.ρ + s) + MP.ε ^ 2)) ≤ MP.ρ / 2 →
      criticalTailConstant * (C * (MP.ε + s + δ / MP.ε)) ≤ 1 / 2 →
      (∀ e : ℝ, 0 ≤ e → e ≤ r → (∀ j, |H.lambda j| ≤ e) →
        ∀ j, |R.z (j + 1)| ≤ L * e ^ 2) →
      (let Dh := criticalHalfCutoff D
       let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
         R.z R.Z false
       let P := criticalOuterHistory
         (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
       ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement D g P V MP.κ MP.ρ j) →
      CoefficientRgSampledMatchedHistoryInputs MP D V t δ d x ∧
      ∀ x', ‖x'‖ ≤ MP.ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
        SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
          (sourceCriticalHistoryOfCoordinates t x') → x' = x := by
  let W := 2 * criticalTailConstant * C
  let A := criticalFlowHistoryDecayConstant
  let B := max ((2 + A) * (3 * W) + 1) (L * (1 + A * (3 * W)) ^ 2)
  have hT : 0 < criticalTailConstant :=
    zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hW : 0 < W := by dsimp [W]; positivity
  have hA : 0 ≤ A := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hB : 0 < B := (by positivity : 0 < (2 + A) * (3 * W) + 1).trans_le (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro MP D V hV x t δ d r hMP hδ hδd hd₁ htd hs₁ hε hεr hρ hρε ht htr hx
    H R s beta hReal hStep hInit hTwo hMap hLip hScalar hTree
  obtain ⟨hxSharp, hUnique⟩ := coefficientRgSampledBrouwerHistory_weighted_of_twoHistory D V
    hV hδ hC.le hρ hρε ht htr hε hεr x hx hReal hStep hTwo hMap hLip
  change ‖x‖ ≤ W * (δ + s * |t| + t ^ 2) at hxSharp
  let S := infraredScale D.shell 0
  let g := δ + S * |t| + t ^ 2
  have hS : S = D.shell.dStar.val := by simp [S, infraredScale]
  have hsS : s = S / 2 := by
    dsimp only [s, S]
    rw [criticalHalfCutoff_scale, infraredScale_succ]
  have hSpos : 0 < S := hS.symm ▸ D.shell.dStar.property
  have hS₁ : S ≤ 1 := hS.symm ▸ hs₁
  have hxg : ‖x‖ ≤ W * g := hxSharp.trans (mul_le_mul_of_nonneg_left
    (by dsimp [g]; rw [hsS]; gcongr; linarith) hW.le)
  have hd : 0 ≤ d := hδ.trans hδd
  have ht₂ : t ^ 2 ≤ d := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg t) htd 2).trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)])
  have hg : g ≤ 3 * d := by
    have h := (mul_le_mul_of_nonneg_right hS₁ (abs_nonneg t)).trans (by simpa using htd)
    dsimp only [g]
    linarith
  have hxd : ‖x‖ ≤ (3 * W) * d := hxg.trans
    ((mul_le_mul_of_nonneg_left hg hW.le).trans_eq (by ring))
  have hsmall : SourceCriticalHistorySmall H MP.ε MP.ρ :=
    sourceCriticalHistorySmall_of_coordinates hρ hρε ht x hx
  let u := |t| + A * ‖x‖
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hur : u ≤ r := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hA)).trans (ht.trans hεr)
  have hl (j : ℕ) : |H.lambda j| ≤ u := by
    change |criticalHistoryQuartic t x.2.2 j| ≤ _
    exact (criticalHistoryQuartic_abs_le t x.2.2 j).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((norm_snd_le x.2).trans (norm_snd_le x)) hA))
  have hud : u ≤ (1 + A * (3 * W)) * d :=
    (add_le_add htd (mul_le_mul_of_nonneg_left hxd hA)).trans_eq (by ring)
  have hMC : (2 + A) * ‖x‖ + |t| ≤ MP.C * d := by
    calc
      _ ≤ (2 + A) * ((3 * W) * d) + d := add_le_add (mul_le_mul_of_nonneg_left hxd (by positivity)) htd
      _ = ((2 + A) * (3 * W) + 1) * d := by ring
      _ ≤ MP.C * d := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hMP) hd
  refine ⟨⟨hReal, hStep, hInit, hsmall, ⟨W, hW, hxg⟩, hMC, ?_, hTree⟩, hUnique⟩
  let E := max 1 (A * W)
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  let C' := L * E ^ 2
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C', hC', fun j => le_min ?_ ?_⟩
  · have hu' : u ≤ |t| + (A * W) * g := by
      have h := mul_le_mul_of_nonneg_left hxg hA
      dsimp only [u]
      linarith only [h, show A * (W * g) = (A * W) * g by ring]
    have hg₀ : 0 ≤ g := add_nonneg (add_nonneg hδ (mul_nonneg hSpos.le (abs_nonneg t))) (sq_nonneg _)
    have huE : u ≤ E * (|t| + g) := by
      calc
        _ ≤ |t| + (A * W) * g := hu'
        _ ≤ E * |t| + E * g := add_le_add
          (by
            simpa only [one_mul] using
              (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (A * W)) (abs_nonneg t)))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hg₀)
        _ = _ := (mul_add _ _ _).symm
    change |R.z (j + 1)| ≤ C' * (|t| + g) ^ 2
    exact (hScalar u hu hur hl j).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huE 2) hL.le).trans_eq
        (by dsimp only [C']; ring))
  · apply (hScalar u hu hur hl j).trans
    calc
      _ ≤ L * ((1 + A * (3 * W)) * d) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hud 2) hL.le
      _ = (L * (1 + A * (3 * W)) ^ 2) * d ^ 2 := by ring
      _ ≤ MP.C * d ^ 2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hMP) (sq_nonneg _)

end TiltedIsing.Impl.RG

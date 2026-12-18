-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVScalarJointGerm
public import TiltedIsing.Impl.RG.UVJointGermLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! # UV reassembly with an independent scale for the source amplitudes -/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Bounds on the rescaled joint Taylor series give the physical UV limit on the same
coupling ball, with the source amplitudes read through the specified linear map. -/
theorem packet9UV_rescaledJointGerm_of_majorants
    (D : AdaptedInfraredCutoffData) (L : ℝ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (T : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) {R : ℝ≥0} (hR : 0 < R) :
    let E := ℂ × (Fin m → ℂ)
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let I := Finset (Fin (4 * irDim c L))
    let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod 0
    let W (N : ℤ) (z : E) := gmt20SignedUVWeight P packet7C3UVProfile c
      packet7Gaussian z.1 J L N (T z.2)
    ∀ (pN : ℤ → I → FormalMultilinearSeries ℂ E ℂ) (q : I → FormalMultilinearSeries ℂ E ℂ)
      (B : I → ℕ → ℝ),
      let qN N S n := pN N S n - if S = ∅ then
        (pN N ∅ n).compContinuousLinearMap (fun _ => drop) else 0
      (∀ S n, 0 ≤ B S n) → (∀ S, Summable fun n => B S n * (R : ℝ)^n) →
      (∑' n, B ∅ n * (R : ℝ)^n) < Real.pi →
      (∀ᶠ N in atTop, ∀ S n, ‖qN N S n‖ ≤ B S n) →
      (∀ S n, Tendsto (fun N => qN N S n) atTop (𝓝 (q S n))) →
      (∀ᶠ N in atTop, Summable fun n =>
        ‖(pN N ∅ n).compContinuousLinearMap (fun _ => drop)‖ * (R : ℝ)^n) →
      (∀ᶠ N in atTop, ∀ S n z, pN N S n (fun _ => z) =
        (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
          (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
            (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
              gmt20SignedUVSourceTerm P packet7C3UVProfile L N J (T z.2))) n))) →
      (∀ᶠ N in atTop, ∀ z ∈ Metric.eball 0 (R : ℝ≥0∞), scalarPart (W N z) ≠ 0) ∧
      ∀ S,
        let raw (N : ℤ) (z : E) := if S = ∅ then
          Complex.log (scalarPart (W N z) / scalarPart (W N (drop z)))
          else (basis _).coord S (logNormalized (W N z))
        (∀ᶠ N in atTop, HasFPowerSeriesOnBall (raw N) (qN N S) 0 R) ∧
          HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) (q S) 0 R := by
  classical
  intro E c P I drop W pN q B qN hB hSum hSmall hBound hLim hVac hDiag
  have hFinite : ∀ᶠ N : ℤ in atTop,
      (∀ z ∈ Metric.eball 0 (R : ℝ≥0∞),
        Summable (fun n => pN N ∅ n (fun _ => z)) ∧
        scalarPart (W N z) = Complex.exp (∑' n, pN N ∅ n (fun _ => z))) ∧
      ∀ S : I, S.Nonempty → HasFPowerSeriesOnBall
        (fun z => (basis _).coord S (logNormalized (W N z))) (pN N S) 0 R := by
    filter_upwards [hDiag, hBound, hVac] with N hd hb hv
    have hMass (S : I) : Summable fun n => ‖pN N S n‖ * (R : ℝ)^n := by
      have hc := (hSum S).of_nonneg_of_le (fun n => by positivity) fun n =>
        mul_le_mul_of_nonneg_right (hb S n) (by positivity)
      by_cases hS : S = ∅
      · subst S
        apply (hc.add hv).of_nonneg_of_le (fun n => by positivity)
        intro n
        have h : pN N ∅ n = qN N ∅ n +
            (pN N ∅ n).compContinuousLinearMap (fun _ => drop) := by simp [qN]
        conv_lhs => rw [h]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
      · simpa only [qN, ite_eq_right hS, sub_zero] using hc
    have hRead (z : E) (hz : z ∈ Metric.eball 0 (R : ℝ≥0∞)) :
        (∀ S, Summable fun n => pN N S n (fun _ => z)) ∧
        (scalarPart (W N z) = Complex.exp (∑' n, pN N ∅ n (fun _ => z))) ∧
        ∀ S, S.Nonempty → HasSum (fun n => pN N S n (fun _ => z))
          ((basis _).coord S (logNormalized (W N z))) := by
      have hs (S : I) := (pN N S).summable_norm_apply
        (Metric.eball_subset_eball (FormalMultilinearSeries.le_radius_of_summable_norm _ (hMass S)) hz)
      have hout := packet9UV_signedWeight_hasSum_of_projectedOrders D z.1 L N J (T z.2)
        (fun S => (hs S).congr (fun n => congrArg norm (hd S n z)))
      refine ⟨fun S => (hs S).of_norm, hout.1.trans (congrArg Complex.exp
        (tsum_congr fun n => (hd ∅ n z).symm)), fun S hS => ?_⟩
      exact (hout.2 S hS).congr_fun (fun n => hd S n z)
    refine ⟨fun z hz => ⟨(hRead z hz).1 ∅, (hRead z hz).2.1⟩, fun S hS => ⟨?_, ?_, ?_⟩⟩
    · exact FormalMultilinearSeries.le_radius_of_summable_norm _ (hMass S)
    · exact_mod_cast hR
    · intro z hz
      simpa only [zero_add] using (hRead z hz).2.2 S hS
  refine ⟨hFinite.mono fun N hN z hz => (hN.1 z hz).2.trans_ne (Complex.exp_ne_zero _), ?_⟩
  intro S raw
  have hLimitNorm (n : ℕ) : ‖q S n‖ ≤ B S n :=
    le_of_tendsto (hLim S n).norm (hBound.mono fun N hN => hN S n)
  have hRadius {p : FormalMultilinearSeries ℂ E ℂ} (hp : ∀ n, ‖p n‖ ≤ B S n) :
      (R : ℝ≥0∞) ≤ p.radius :=
    FormalMultilinearSeries.le_radius_of_summable_norm _
      ((hSum S).of_nonneg_of_le (fun n => by positivity) (fun n =>
        mul_le_mul_of_nonneg_right (hp n) (by positivity)))
  have hDom {p : FormalMultilinearSeries ℂ E ℂ} (hp : ∀ n, ‖p n‖ ≤ B S n)
      {z : E} (hz : z ∈ Metric.eball 0 (R : ℝ≥0∞)) (n : ℕ) :
      ‖p n (fun _ => z)‖ ≤ B S n * (R : ℝ)^n := by
    have hz' : ‖z‖ ≤ (R : ℝ) := by exact_mod_cast (mem_eball_zero_iff.mp hz).le
    refine ((p n).le_opNorm _).trans ?_
    simp only [Fin.prod_const]
    exact mul_le_mul (hp n) (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity) (hB S n)
  have hRaw : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (raw N) (qN N S) 0 R := by
    filter_upwards [hFinite, hBound] with N hN hn
    by_cases hS : S = ∅
    · subst S
      refine ⟨hRadius (hn ∅), by exact_mod_cast hR, ?_⟩
      intro z hz
      rw [zero_add]
      have hz' : drop z ∈ Metric.eball 0 (R : ℝ≥0∞) := by
        apply mem_eball_zero_iff.mpr
        have hnz : ‖drop z‖₊ ≤ ‖z‖₊ := by
          change ‖(z.1, (0 : Fin m → ℂ))‖₊ ≤ ‖z‖₊
          rw [Prod.nnnorm_def, Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
          exact le_max_left _ _
        exact lt_of_le_of_lt
          (by simpa only [enorm_eq_nnnorm, ENNReal.coe_le_coe] using hnz)
          (mem_eball_zero_iff.mp hz)
      obtain ⟨hSumZ, hZ⟩ := hN.1 z hz
      obtain ⟨hSumZ₀, hZ₀⟩ := hN.1 (drop z) hz'
      have hs := (hSum ∅).of_nonneg_of_le (fun n => norm_nonneg _) (hDom (hn ∅) hz)
      have hsmall : ‖∑' n, qN N ∅ n (fun _ => z)‖ < Real.pi :=
        ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hDom (hn ∅) hz) (hSum ∅))).trans_lt hSmall
      have hr : raw N z = ∑' n, qN N ∅ n (fun _ => z) := by
        change (if (∅ : I) = ∅ then
          Complex.log (scalarPart (W N z) / scalarPart (W N (drop z))) else _) = _
        rw [ite_eq_left rfl, hZ, hZ₀, ← Complex.exp_sub, ← hSumZ.tsum_sub hSumZ₀]
        change Complex.log (Complex.exp (∑' n, qN N ∅ n (fun _ => z))) = _
        apply Complex.log_exp
        · linarith [Complex.abs_im_le_norm (∑' n, qN N ∅ n (fun _ => z)),
            neg_abs_le (∑' n, qN N ∅ n (fun _ => z)).im]
        · exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hsmall.le
      rw [hr]
      exact hs.of_norm.hasSum
    · simpa only [raw, qN, ite_eq_right hS, sub_zero] using
        hN.2 S (Finset.nonempty_iff_ne_empty.mpr hS)
  refine ⟨hRaw, ⟨hRadius hLimitNorm, by exact_mod_cast hR, ?_⟩⟩
  intro z hz
  rw [zero_add]
  have ht (n : ℕ) : Tendsto (fun N => qN N S n (fun _ => z)) atTop
      (𝓝 (q S n (fun _ => z))) :=
    (continuous_eval_const _).continuousAt.tendsto.comp (hLim S n)
  have hc := tendsto_tsum_of_dominated_convergence (hSum S) ht
    (hBound.mono fun N hN n => hDom (hN S) hz n)
  have he := hRaw.mono fun N hN => by simpa only [zero_add] using (hN.hasSum hz).tsum_eq
  rw [(hc.congr' he).limUnder_eq]
  exact ((q S).summable_norm_apply (Metric.eball_subset_eball
    (hRadius hLimitNorm) hz)).of_norm.hasSum

end TiltedIsing.Impl.RG.Weak51

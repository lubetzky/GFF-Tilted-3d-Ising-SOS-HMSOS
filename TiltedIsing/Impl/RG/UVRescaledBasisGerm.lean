-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRescaledJointGerm
public import TiltedIsing.Impl.RG.UVWeightedBasisNorm
import TiltedIsing.Impl.RG.UVJointBasisSeries
import Mathlib.Tactic

/-! # Uniform coupling radii from exponential basis-word control -/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- An exponential basis-word estimate controls the coupling radius through its rate.
All prefactors are absorbed by scaling the source directions, including the prefactor
needed to identify the principal logarithm of the finite vacuum ratio. -/
theorem packet9UV_rescaledBasisGerm_of_bounds
    (D : AdaptedInfraredCutoffData) (L : ℝ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (C A : ℝ) (hC : 0 ≤ C) (hA : 0 < A) {R : ℝ≥0} (hR : 0 < R)
    (hAR : 2 * A * (R : ℝ) ≤ 1/2) :
    let E := ℂ × (Fin m → ℂ)
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let I := Finset (Fin (4 * irDim c L))
    let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod 0
    ∀ (pN : ℤ → I → FormalMultilinearSeries ℂ E ℂ),
      let qN N S n := pN N S n - if S = ∅ then
        (pN N ∅ n).compContinuousLinearMap (fun _ => drop) else 0
      (∀ᶠ N in atTop, ∀ S n (i : Fin n → Unit ⊕ Fin m),
        ‖qN N S n (packet9UV_jointBasis m ∘ i)‖ ≤ C*A^n) →
      (∀ S n (i : Fin n → Unit ⊕ Fin m), ∃ z : ℂ,
        Tendsto (fun N => qN N S n (packet9UV_jointBasis m ∘ i)) atTop (𝓝 z)) →
      (∀ᶠ N in atTop, Summable fun n =>
        ‖(pN N ∅ n).compContinuousLinearMap (fun _ => drop)‖ * (R : ℝ)^n) →
      (∀ᶠ N in atTop, ∀ S n z, pN N S n (fun _ => z) =
        (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
          (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
            (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
              gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)) n))) →
      ∃ δ > (0 : ℝ), ∃ B : I → ℕ → ℝ≥0,
        let W (N : ℤ) (z : E) := gmt20SignedUVWeight P packet7C3UVProfile c
          packet7Gaussian z.1 J L N ((δ : ℂ) • z.2)
        (∀ᶠ N : ℤ in atTop, ∀ z ∈ Metric.eball 0 (R : ℝ≥0∞), scalarPart (W N z) ≠ 0) ∧
        ∀ S, Summable (fun n => B S n * R^n) ∧
        let raw (N : ℤ) (z : E) := if S = ∅ then
          Complex.log (scalarPart (W N z) / scalarPart (W N (drop z)))
          else (basis _).coord S (logNormalized (W N z))
        ∃ (uN : ℤ → FormalMultilinearSeries ℂ E ℂ) (u : FormalMultilinearSeries ℂ E ℂ),
          (∀ᶠ N in atTop, ∀ n, ‖uN N n‖₊ ≤ B S n) ∧
          (∀ n, Tendsto (fun N => uN N n) atTop (𝓝 (u n))) ∧
          (∀ᶠ N in atTop, HasFPowerSeriesOnBall (raw N) (uN N) 0 R) ∧
          HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) u 0 R := by
  classical
  intro E c P I drop pN qN hBound hConv hVac hDiag
  let η : ℝ := (2*(C+1))⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := by
    dsimp [η]
    rw [inv_eq_one_div, div_le_one (by positivity)]
    linarith
  have hηC : η*C ≤ 1/2 := by
    dsimp [η]
    rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let δ : ℝ := η/(m+1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  let T : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := (δ : ℂ) • ContinuousLinearMap.id ℂ _
  let U : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
    ((δ : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
  have hUD (z : E) : U (drop z) = drop z := by
    change (z.1, (δ : ℂ) • (0 : Fin m → ℂ)) = (z.1, 0)
    simp
  have hDU (z : E) : drop (U z) = drop z := rfl
  let p' (N : ℤ) (S : I) (n : ℕ) := (pN N S n).compContinuousLinearMap (fun _ => U)
  let q' (N : ℤ) (S : I) (n : ℕ) := (qN N S n).compContinuousLinearMap (fun _ => U)
  have hCentre (N : ℤ) (S : I) (n : ℕ) :
      p' N S n - (if S = ∅ then (p' N ∅ n).compContinuousLinearMap (fun _ => drop) else 0) =
        q' N S n := by
    by_cases hS : S = ∅
    · subst S
      ext v
      simp only [p', q', qN, if_true, ContinuousMultilinearMap.sub_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, hUD, hDU]
    · simp [p', q', qN, hS]
  let B (S : I) (n : ℕ) : ℝ := (if S = ∅ then η * C else C) * (2*A)^n
  have hB (S : I) (n : ℕ) : 0 ≤ B S n := by
    unfold B
    split <;> positivity
  have hSum (S : I) : Summable fun n => B S n * (R : ℝ)^n := by
    let K : ℝ := if S = ∅ then η*C else C
    have hK : 0 ≤ K := by dsimp [K]; split <;> positivity
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_left K).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    change K * (2*A)^n * (R : ℝ)^n ≤ K * (1/2)^n
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAR _) hK
  have hSmall : ∑' n, B ∅ n * (R : ℝ)^n < Real.pi := by
    have h₁ : Summable (fun n : ℕ => (1/2 : ℝ)*(1/2)^n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine ((hSum ∅).tsum_le_tsum (fun n => ?_) h₁).trans_lt ?_
    · change η*C*(2*A)^n*(R : ℝ)^n ≤ _
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul hηC (pow_le_pow_left₀ (by positivity) hAR _) (by positivity) (by norm_num)
    · rw [tsum_mul_left, tsum_geometric_two]
      linarith [Real.pi_gt_three]
  have hNorm : ∀ᶠ N in atTop, ∀ S n, ‖q' N S n‖ ≤ B S n := by
    filter_upwards [hBound] with N hn S n
    have h := packet9UV_sourceScaled_jointBasis_bounds (qN N S n) (C*A^n) η
      (by positivity) hη.le hη₁ (hn S n)
    by_cases hS : S = ∅
    · subst S
      have hPure : qN N ∅ n (fun _ => ((1, 0) : E)) = 0 := by
        simp only [qN, if_true, ContinuousMultilinearMap.sub_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        exact sub_self _
      have he := h.2 hPure
      change ‖q' N ∅ n‖ ≤ _ at he
      simpa only [B, if_true, mul_pow, mul_assoc, mul_left_comm, mul_comm] using he
    · have he := h.1
      change ‖q' N S n‖ ≤ _ at he
      simpa only [B, ite_eq_right hS, mul_pow, mul_assoc, mul_left_comm, mul_comm] using he
  obtain ⟨_, _, hWords⟩ := packet9UV_jointSeries_of_basisWords (packet9UV_jointBasis m)
  choose v hv using hConv
  have h (S : I) (n : ℕ) : ∃ p : E [×n]→L[ℂ] ℂ,
      Tendsto (fun N => qN N S n) atTop (𝓝 p) :=
    (hWords n).2 _ (v S n) (hv S n)
  choose q hq using h
  let q₁ (S : I) (n : ℕ) := (q S n).compContinuousLinearMap (fun _ => U)
  have hq₁ (S : I) (n : ℕ) : Tendsto (fun N => q' N S n) atTop (𝓝 (q₁ S n)) := by
    let V := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => U)
    exact (V.continuous.tendsto (q S n)).comp (hq S n)
  have hVac' : ∀ᶠ N in atTop, Summable fun n =>
      ‖(p' N ∅ n).compContinuousLinearMap (fun _ => drop)‖ * (R : ℝ)^n := by
    filter_upwards [hVac] with N hN
    refine hN.congr fun n => ?_
    have he : (p' N ∅ n).compContinuousLinearMap (fun _ => drop) =
        (pN N ∅ n).compContinuousLinearMap (fun _ => drop) := by
      ext v
      simp only [p', ContinuousMultilinearMap.compContinuousLinearMap_apply, hUD]
    rw [he]
  obtain ⟨hVacBall, H⟩ := packet9UV_rescaledJointGerm_of_majorants D L J T hR p' q₁ B hB hSum hSmall
    (hNorm.mono fun N hn S n => by
      change ‖p' N S n - (if S = ∅ then (p' N ∅ n).compContinuousLinearMap
        (fun _ => drop) else 0)‖ ≤ B S n
      rw [hCentre]
      exact hn S n)
    (fun S n => (hq₁ S n).congr fun N => (hCentre N S n).symm) hVac'
    (hDiag.mono fun N hn S n z => hn S n (U z))
  refine ⟨δ, hδ, fun S n => (B S n).toNNReal, hVacBall, fun S => ⟨?_, ?_⟩⟩
  · apply NNReal.summable_coe.mp
    simpa only [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (hB S _)] using hSum S
  · refine ⟨fun N => q' N S, q₁ S, hNorm.mono (fun N hN n => ?_), hq₁ S, ?_, (H S).2⟩
    · exact_mod_cast (show ‖q' N S n‖ ≤ ((B S n).toNNReal : ℝ) from
        (Real.coe_toNNReal _ (hB S n)).symm ▸ hN S n)
    · refine (H S).1.mono fun N hN => ?_
      have he : (fun n => p' N S n - (if S = ∅ then
          (p' N ∅ n).compContinuousLinearMap (fun _ => drop) else 0)) = q' N S :=
        funext (hCentre N S)
      change HasFPowerSeriesOnBall _ (q' N S) 0 _
      rw [← he]
      exact hN

end TiltedIsing.Impl.RG.Weak51

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVJointGermLimit
public import TiltedIsing.Impl.RG.UVJointBasisSeries
public import TiltedIsing.Impl.RG.UVJointReassembly
public import TiltedIsing.Impl.RG.UVScalarJointGerm
import Mathlib.Tactic

/-! # Reassembly of the physical UV germ from its labelled coefficients -/

public section

open Filter
open scoped NNReal ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- Exponential control and convergence of the labelled basis
coefficients give a common ball for the physical finite-cutoff
logarithms and their limiting Taylor coefficients. The scalar basis
basis words are centred by subtracting the pure-coupling vacuum. -/
theorem packet9UV_physicalJointGerm_of_basisWords
    (D : AdaptedInfraredCutoffData) (L : ℝ) {m : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ (ℂ × (Fin m → ℂ)))
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (C A : ℝ) (hC : 0 ≤ C) (hA : 0 < A) :
    let E := ℂ × (Fin m → ℂ)
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let raw N S g t := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N t))
    let Z N (z : E) := scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c
      packet7Gaussian z.1 J L N z.2)
    let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod 0
    ∀ pN : ℤ → Finset (Fin (4 * irDim c L)) → FormalMultilinearSeries ℂ E ℂ,
      let vacuum N n := (pN N ∅ n).compContinuousLinearMap (fun _ => drop)
      let qN N S n := pN N S n - if S = ∅ then vacuum N n else 0
      (∃ R₀ : ℝ≥0, 0 < R₀ ∧ ∀ᶠ N : ℤ in atTop,
        Summable fun n => ‖vacuum N n‖ * (R₀ : ℝ)^n) →
      (∀ᶠ N : ℤ in atTop, ∀ S n z, pN N S n (fun _ => z) =
        (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
          (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
            (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
              gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)) n))) →
      (∀ᶠ N : ℤ in atTop, ∀ S n (i : Fin n → ι), ‖qN N S n (b ∘ i)‖ ≤ C * A^n) →
      (∀ S n (i : Fin n → ι), ∃ z, Tendsto (fun N => qN N S n (b ∘ i)) atTop (𝓝 z)) →
      ∃ R : ℝ≥0, 0 < R ∧
        (∀ᶠ N : ℤ in atTop, ∀ z : E, z ∈ Metric.eball 0 (R : ℝ≥0∞) →
          Z N z ≠ 0) ∧
        (∃ p : FormalMultilinearSeries ℂ E ℂ,
          HasFPowerSeriesOnBall (fun z : E => limUnder (atTop : Filter ℤ)
            (fun N => Complex.log (Z N z / Z N (drop z)))) p 0 R) ∧
        ∀ S : Finset (Fin (4 * irDim c L)), S.Nonempty →
          let F g t := limUnder (atTop : Filter ℤ) (fun N => raw N S g t)
          ∃ p : FormalMultilinearSeries ℂ E ℂ,
            HasFPowerSeriesOnBall (fun z : E => F z.1 z.2) p 0 R ∧
            ∀ r, Tendsto (fun N => taylorV2 r (raw N S)) atTop (𝓝 (taylorV2 r F)) := by
  intro E c P raw Z drop pN vacuum qN hVacuum hDiag hCoeff hConv
  obtain ⟨R₀, hR₀, hVacuum⟩ := hVacuum
  obtain ⟨B, hB, hWords⟩ := packet9UV_jointSeries_of_basisWords b
  let G : ℝ := A * B
  have hG : 0 < G := mul_pos hA hB
  let Q : ℝ := (2*(C+1))⁻¹
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQHalf : Q ≤ 1/2 := by
    dsimp [Q]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hCQ : C*Q ≤ 1/2 := by
    dsimp [Q]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let R₁ : ℝ≥0 := Real.toNNReal (Q/G)
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ (Real.toNNReal_pos.mpr (div_pos hQ hG))
  have hRadius : G * (R₁ : ℝ) = Q := by
    change G * (Real.toNNReal (Q/G) : ℝ) = Q
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp [hG.ne']
  have hGR : G*(R : ℝ) ≤ Q := by
    rw [← hRadius]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right R₀ R₁) hG.le
  have hSum : Summable fun n : ℕ => (C * G^n) * (R : ℝ)^n := by
    have h₁ : Summable fun n : ℕ => C * (1/2 : ℝ)^n :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left C
    refine h₁.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hGR.trans hQHalf) _) hC
  have hNorm : ∀ᶠ N : ℤ in atTop, ∀ S n, ‖qN N S n‖ ≤ C * G^n := by
    filter_upwards [hCoeff] with N hN S n
    simpa only [G, mul_pow, mul_assoc] using
      (hWords n).1 (qN N S n) (C * A^n) (by positivity) (hN S n)
  have hFinite : ∀ᶠ N : ℤ in atTop,
      (∀ z : E, z ∈ Metric.eball 0 (R : ℝ≥0∞) →
        Summable (fun n => pN N ∅ n (fun _ => z)) ∧
          Z N z = Complex.exp (∑' n, pN N ∅ n (fun _ => z))) ∧
      ∀ S : Finset (Fin (4 * irDim c L)), S.Nonempty →
        HasFPowerSeriesOnBall (fun z : E => raw N S z.1 z.2) (pN N S) 0 R := by
    filter_upwards [hDiag, hNorm, hVacuum] with N hd hn hVac
    have hMass (S : Finset (Fin (4 * irDim c L))) :
        Summable fun n => ‖pN N S n‖ * (R : ℝ)^n := by
      have hCenter : Summable fun n => ‖qN N S n‖ * (R : ℝ)^n :=
        hSum.of_nonneg_of_le (fun _ => by positivity)
          (fun n => mul_le_mul_of_nonneg_right (hn S n) (by positivity))
      by_cases hS : S = ∅
      · subst S
        have hVac' : Summable fun n => ‖vacuum N n‖ * (R : ℝ)^n :=
          hVac.of_nonneg_of_le (fun _ => by positivity) fun n =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast min_le_left R₀ R₁) _) (norm_nonneg _)
        apply (hCenter.add hVac').of_nonneg_of_le (fun _ => by positivity)
        intro n
        have hEq : pN N ∅ n = qN N ∅ n + vacuum N n := by simp [qN]
        rw [hEq, ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
      · simpa [qN, hS] using hCenter
    obtain ⟨hVac, hLog⟩ :=
      packet9UV_signedWeight_hasFPowerSeriesOnBall_of_projectedMajorant D L N J hR (pN N) hd hMass
    refine ⟨fun z hz => ⟨?_, hVac z hz⟩, fun S hS => ?_⟩
    · have h := FormalMultilinearSeries.le_radius_of_summable_norm (pN N ∅) (hMass ∅)
      exact ((pN N ∅).summable_norm_apply (Metric.eball_subset_eball h hz)).of_norm
    convert hLog S hS using 1
    funext z
    exact packet9UVPositiveField_projectedCoord_eq D z.1 J L N z.2
      (Finset.nonempty_iff_ne_empty.mp hS)
  let MScalar (n : ℕ) := if n = 0 then 0 else C*G^n
  have hMS (n : ℕ) : 0 ≤ MScalar n := by
    dsimp [MScalar]
    split <;> positivity
  have hSumScalar : Summable fun n => MScalar n * (R : ℝ)^n :=
    hSum.of_nonneg_of_le (fun n => mul_nonneg (hMS n) (by positivity)) fun n => by
      by_cases h : n = 0 <;> simp [MScalar, h, hC, hG.le]
  have hSmall : (∑' n, MScalar n * (R : ℝ)^n) < Real.pi := by
    have hHalf : Summable (fun n : ℕ => 1/2 * (1/2 : ℝ)^n) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
    rw [hSumScalar.tsum_eq_zero_add]
    simp only [MScalar, if_pos rfl, zero_mul, zero_add, Nat.succ_ne_zero, if_false]
    have hTail (n : ℕ) : C * G^(n+1) * (R : ℝ)^(n+1) ≤ 1/2 * (1/2 : ℝ)^n := by
      rw [mul_assoc, ← mul_pow, pow_succ', ← mul_assoc]
      apply mul_le_mul
      · exact (mul_le_mul_of_nonneg_left hGR hC).trans hCQ
      · exact pow_le_pow_left₀ (by positivity) (hGR.trans hQHalf) _
      · positivity
      · norm_num
    have hs := hHalf.of_nonneg_of_le (fun _ => by positivity) hTail
    refine (hs.tsum_le_tsum hTail hHalf).trans_lt ?_
    rw [tsum_mul_left, tsum_geometric_two]
    linarith [Real.pi_gt_three]
  have hScalarNorm : ∀ᶠ N : ℤ in atTop, ∀ n, ‖qN N ∅ n‖ ≤ MScalar n := by
    filter_upwards [hNorm] with N hn n
    by_cases h : n = 0
    · subst n
      have hz : qN N ∅ 0 = 0 := by
        ext z
        simp only [qN, if_true, vacuum, ContinuousMultilinearMap.sub_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.zero_apply]
        rw [Subsingleton.elim (fun i => drop (z i)) z, sub_self]
      simp [MScalar, hz]
    · simpa [MScalar, h] using hn ∅ n
  have hScalarExact : ∃ p : FormalMultilinearSeries ℂ E ℂ,
      HasFPowerSeriesOnBall (fun z : E => limUnder (atTop : Filter ℤ)
        (fun N => Complex.log (Z N z / Z N (drop z)))) p 0 R := by
    choose v hv using hConv ∅
    have h (n : ℕ) : ∃ p : E [×n]→L[ℂ] ℂ, Tendsto (fun N => qN N ∅ n) atTop (𝓝 p) :=
      (hWords n).2 (fun N => qN N ∅ n) (v n) (hv n)
    choose p hp using h
    exact ⟨p, (packet9UV_scalarJointGerm_of_centeredMajorant D L J hR MScalar hMS
      (fun N => pN N ∅) p hSumScalar hSmall hScalarNorm hp (hFinite.mono fun _ h => h.1)).2⟩
  refine ⟨R, hR, hFinite.mono (fun _ h z hz => (h.1 z hz).2.trans_ne (Complex.exp_ne_zero _)),
    hScalarExact, fun S hS => ?_⟩
  choose v hv using hConv S
  have hN (n : ℕ) : ∃ q : E [×n]→L[ℂ] ℂ, Tendsto (fun N => pN N S n) atTop (𝓝 q) :=
    (hWords n).2 (fun N => pN N S n) (v n)
      (fun i => by simpa [qN, Finset.nonempty_iff_ne_empty.mp hS] using hv n i)
  choose q hq using hN
  exact ⟨q, packet9UV_jointGerm_limit_of_projectedSeries D L J S hR
    (fun N => pN N S) q (fun n => C * G^n) hSum
    (hNorm.mono fun _ h => by
      simpa [qN, Finset.nonempty_iff_ne_empty.mp hS] using h S) hq (hFinite.mono fun _ h => h.2 S hS)⟩

end TiltedIsing.Impl.RG.Weak51

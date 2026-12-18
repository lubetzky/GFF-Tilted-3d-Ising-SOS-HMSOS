-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardRouteXCauchy
import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import Mathlib.Tactic

/-! # The fixed-volume vacuum limit from the pressure identity -/

public section

open Classical Filter Topology PowerSeries
namespace TiltedIsing.Impl.RG

open PowerSeriesEval ReferenceLatticePowerSeriesEval

/-- Each fixed periodic transfer occurs as a difference of retained modes at all
sufficiently large ultraviolet cutoffs. -/
theorem referenceLatticeCarrierDifferenceSet_eventually_mem
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (p : ℤ × ℤ) :
    ∀ᶠ N : ℕ in atTop,
      p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N) := by
  filter_upwards [referenceLatticeCutoffMultiplier_eventually_one χ B p,
    referenceLatticeCutoffMultiplier_eventually_one χ B 0] with N hp h0
  let D := referenceLatticeDatum χ B hB N
  have hmem (k : ℤ × ℤ) (hk : referenceLatticeCutoffMultiplier χ B N k = 1) : k ∈ D.modes := by
    change referenceLatticeCutoffMultiplier χ B N k ≠ 0
    rw [hk]
    exact one_ne_zero
  exact Finset.mem_image.mpr ⟨(⟨p, hmem p hp⟩, ⟨0, hmem 0 h0⟩),
    Finset.mem_univ _, by ext <;> simp⟩

/-- At fixed periods, the cutoff-uniform analytic bound and a geometric bound
on the limiting pressure-channel transfers give coefficientwise convergence
of the vacuum and zero-freeness of its evaluation on a common smaller disc. -/
theorem referenceLatticeWardPartition_limit_zeroFree_of_transferLimits_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w) (hw : 0 < w)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    {γ M a C c R : ℝ} (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hR : 0 < R) (hRγ : R < γ) (hRc : R * c < 1)
    (b : (ℤ × ℤ) → ℕ → ℂ)
    (hb : ∀ k n, Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ B hB N k false n)
      atTop (𝓝 (b k n)))
    (hbB : ∀ k n, ‖b k n‖ ≤ C * c ^ n) :
    ∃ φ : ℕ → ℂ,
      (∀ n, Tendsto (fun N => coeff n (referenceLatticeWardVacuumSeries P χ B hB N))
        atTop (𝓝 (φ n))) ∧
      (∀ s, 0 < s → s < γ → ∀ n, ‖φ n‖ * s ^ n ≤ M) ∧
      ∀ g : ℂ, ‖g‖ < R → ∑' n, φ n * g ^ n ≠ 0 := by
  let W := referenceLatticeWardVacuumSeries P χ B hB
  let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  let Z : ℂ := P.wavefunction.val
  have hW0 : ∀ N, constantCoeff (W N) = 1 :=
    referenceLatticeWardVacuumSeries_constantCoeff P χ B hB
  have hv : Summable (fun p => ‖v p‖) := hP.summable hw B hB
  obtain ⟨ρ, hρ, hcoef⟩ := referenceLatticeWardTransferCoefficient_bound_small_of_analyticBound_of_gaussianWidth
    hP hU (hR.trans hRγ) ha
  have hlog (n : ℕ) : Tendsto (fun N => coeff (n + 1) (logOf (W N))) atTop
      (𝓝 (Z ^ 2 * (∑' p, v p * b (-p) n) / ((n : ℂ) + 1))) := by
    let D N := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
    let f N p := if p ∈ D N then
      v p * referenceLatticeWardTransferCoefficient P χ B hB N (-p) false n else 0
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have heq (N : ℕ) : coeff (n + 1) (logOf (W N)) =
        Z ^ 2 * (∑' p, f N p) / ((n : ℂ) + 1) := by
      rw [eq_div_iff hn, tsum_eq_sum (s := D N) (fun p hp => if_neg hp)]
      have h := referenceLatticeWardLogPartition_coeff_succ_of_gaussianWidth P hP χ B hB N n
      change coeff (n + 1) (logOf (W N)) * ((n : ℂ) + 1) =
        Z ^ 2 * ∑ p ∈ D N, v p * referenceLatticeWardTransferCoefficient P χ B hB N (-p) false n at h
      rw [h]
      congr 1
      exact Finset.sum_congr rfl fun p hp => (if_pos hp).symm
    simp_rw [heq]
    refine ((tendsto_tsum_of_dominated_convergence
      (bound := fun p => ‖v p‖ * (2 * referenceLatticeVolume B * M / ρ ^ n))
      (hv.mul_right _) (fun p => ?_) ?_).const_mul _).div_const _
    · refine ((hb (-p) n).const_mul (v p)).congr' ?_
      filter_upwards [referenceLatticeCarrierDifferenceSet_eventually_mem χ B hB p] with N hN
      exact (if_pos hN).symm
    · refine Eventually.of_forall fun N p => ?_
      dsimp only [f]
      split_ifs
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [le_div_iff₀ (pow_pos hρ n)]
        exact hcoef N (-p) false n
      · rw [norm_zero]
        have hM : 0 ≤ M := (norm_nonneg _).trans (hU 0 0 (by simpa using hR.trans hRγ)).1
        exact mul_nonneg (norm_nonneg _) (div_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (referenceLatticeVolume_pos B hB).le) hM)
          (pow_nonneg hρ.le _))
  have hℓ (m : ℕ) : ∃ l, Tendsto (fun N => coeff m (logOf (W N))) atTop (𝓝 l) := by
    cases m with
    | zero =>
      exact ⟨0, by
        simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (hW0 _)]
        exact tendsto_const_nhds⟩
    | succ n => exact ⟨_, hlog n⟩
  choose φ hφ using exists_tendsto_coeff_of_logOf hW0 hℓ
  let w : PowerSeries ℂ := PowerSeries.mk φ
  have hw0 : constantCoeff w = 1 := by
    have h := hφ 0
    simp only [coeff_zero_eq_constantCoeff_apply, hW0] at h
    rw [← coeff_zero_eq_constantCoeff_apply, show coeff 0 w = φ 0 from coeff_mk _ _]
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hlogw (n : ℕ) : coeff (n + 1) (logOf w) =
      Z ^ 2 * (∑' p, v p * b (-p) n) / ((n : ℂ) + 1) :=
    tendsto_nhds_unique (tendsto_coeff_logOf hW0 hw0 (fun m => by
      simpa only [w, coeff_mk] using hφ m) (n + 1)) (hlog n)
  have hφB (s : ℝ) (hs : 0 < s) (hsγ : s < γ) (n : ℕ) : ‖φ n‖ * s ^ n ≤ M :=
    le_of_tendsto' ((hφ n).norm.mul_const _) fun N =>
      referenceLatticeWardVacuumSeries_coeff_bound_of_analyticBound hU hs hsγ N n
  refine ⟨φ, hφ, hφB, fun g hg => ?_⟩
  let V := ∑' p, ‖v p‖
  have hV : 0 ≤ V := tsum_nonneg fun _ => norm_nonneg _
  have hlogB (n : ℕ) : ‖coeff (n + 1) (logOf w)‖ ≤ ‖Z‖ ^ 2 * V * C * c ^ n := by
    have hn : 1 ≤ ‖((n : ℂ) + 1)‖ := by
      rw [← Nat.cast_succ, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos n
    have hsum : ‖∑' p, v p * b (-p) n‖ ≤ V * (C * c ^ n) := by
      rw [show V = ∑' p, ‖v p‖ from rfl, ← tsum_mul_right]
      refine tsum_of_norm_bounded (hv.mul_right _).hasSum fun p => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbB (-p) n) (norm_nonneg _)
    rw [hlogw, norm_div, norm_mul, norm_pow]
    calc
      _ ≤ ‖Z‖ ^ 2 * ‖∑' p, v p * b (-p) n‖ := div_le_self (by positivity) hn
      _ ≤ ‖Z‖ ^ 2 * (V * (C * c ^ n)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  obtain ⟨s, hRs, hsγ⟩ := exists_between hRγ
  have hs : 0 < s := hR.trans hRs
  have hwa (z : ℂ) (hz : ‖z‖ < R) : AbsConv w z := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hs.le)
        ((div_lt_one hs).2 (hz.trans hRs))).mul_left M)
    change ‖coeff n (PowerSeries.mk φ) * z ^ n‖ ≤ _
    rw [coeff_mk, norm_mul, norm_pow, div_pow]
    calc
      _ = ‖φ n‖ * s ^ n * (‖z‖ ^ n / s ^ n) := by field_simp
      _ ≤ M * (‖z‖ ^ n / s ^ n) :=
        mul_le_mul_of_nonneg_right (hφB s hs hsγ n) (by positivity)
  have hla (z : ℂ) (hz : ‖z‖ < R) : AbsConv (logOf w) z := by
    have hq : c * ‖z‖ < 1 :=
      (mul_le_mul_of_nonneg_left hz.le hc).trans_lt (by simpa [mul_comm] using hRc)
    unfold AbsConv
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left
        (‖Z‖ ^ 2 * V * C * ‖z‖))
    rw [norm_mul, norm_pow, mul_pow]
    calc
      _ ≤ ‖Z‖ ^ 2 * V * C * c ^ n * ‖z‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hlogB n) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  simpa only [w, coeff_mk] using tsum_ne_zero_of_logOf_absConv w hw0 R hwa hla g hg

/-- The fixed-volume zero-free vacuum for the unit-width Gaussian. -/
theorem referenceLatticeWardPartition_limit_zeroFree_of_transferLimits
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    {γ M a C c R : ℝ} (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hR : 0 < R) (hRγ : R < γ) (hRc : R * c < 1)
    (b : (ℤ × ℤ) → ℕ → ℂ)
    (hb : ∀ k n, Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ B hB N k false n)
      atTop (𝓝 (b k n)))
    (hbB : ∀ k n, ‖b k n‖ ≤ C * c ^ n) :
    ∃ φ : ℕ → ℂ,
      (∀ n, Tendsto (fun N => coeff n (referenceLatticeWardVacuumSeries P χ B hB N))
        atTop (𝓝 (φ n))) ∧
      (∀ s, 0 < s → s < γ → ∀ n, ‖φ n‖ * s ^ n ≤ M) ∧
      ∀ g : ℂ, ‖g‖ < R → ∑' n, φ n * g ^ n ≠ 0 := by
  exact referenceLatticeWardPartition_limit_zeroFree_of_transferLimits_of_gaussianWidth P (referenceLatticeWardHasGaussianWidth_one P hP)
    zero_lt_one χ B hB hU ha hC hc hR hRγ hRc b hb hbB

end TiltedIsing.Impl.RG

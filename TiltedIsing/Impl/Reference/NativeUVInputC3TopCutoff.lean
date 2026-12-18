-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3Carrier
import Mathlib.Tactic

/-! # The transported Appendix C.3 upper cutoff

After changing length units, the lower cumulative cutoffs are canonical.
The upper cutoff has a real dilation. A cofinal translation of its integer
index places the upper transition between two consecutive canonical cutoffs
and retains its exact real multiplier.
-/

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- After a cofinal translation of the original index, the dilation in the
upper multiplier lies in this interval. -/
abbrev NativeUVC3TopDilation := Set.Icc (1 / 2 : ℝ) 1

/-- The actual transported upper cutoff, on the canonical square torus. -/
noncomputable def nativeUVC3TopCutoff (L : ℝ) (t : NativeUVC3TopDilation) (M : ℕ)
    (n : ℤ × ℤ) : ℝ :=
  GMT17Native.chartProfile
    ((t : ℝ) * (2 : ℝ)^(-(M : ℤ)) * momentumNorm (referenceDensityShellMomentum L n))

/-- The residual dilation and the integer offset together give the exact
transported upper multiplier at every new index. -/
theorem nativeUVC3TopCutoff_of_dilation (s : ℝ) (hs : 0 < s) :
    ∃ k : ℤ, ∃ t : NativeUVC3TopDilation, ∀ (L : ℝ) (M : ℕ) (n : ℤ × ℤ),
      nativeUVC3TopCutoff L t M n = GMT17Native.chartProfile
        (s * (2 : ℝ)^(-((M : ℤ) + k + 1)) *
          momentumNorm (referenceDensityShellMomentum L n)) := by
  obtain ⟨k, hlo, hhi⟩ := nativeUVC3_dyadicShift_exists s hs
  have hp : 0 < (2 : ℝ)^(k+1) := by positivity
  have hk : (2 : ℝ)^(k+1) = 2 * (2 : ℝ)^k := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  let t : NativeUVC3TopDilation := ⟨s / (2 : ℝ)^(k+1), by
    refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr (by simpa using hhi)⟩
    rw [hk]
    linarith only [hlo]⟩
  refine ⟨k, t, fun L M n => ?_⟩
  have he : -((M : ℤ) + k + 1) = -(M : ℤ) - (k+1) := by omega
  unfold nativeUVC3TopCutoff
  rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  change s / (2 : ℝ)^(k+1) * _ * _ = _
  ring

/-- The compact-width statement's top multiplier is the selected run's
actual UV cutoff at cofinal indices, on the torus in the new length units. -/
theorem packet7C3_transportedUVProfile (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    ∃ k : ℤ, ∃ t : NativeUVC3TopDilation, ∀ (L : ℝ), 0 < L →
      ∀ (M : ℕ) (n : ℤ × ℤ),
        (packet7C3Parameters G).uvCutoff L ((M : ℤ) + k + 1) n =
          nativeUVC3TopCutoff (s*L) t M n := by
  intro s
  have hs : 0 < s := by
    unfold s packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) G.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))) (by norm_num)
  obtain ⟨k, t, ht⟩ := nativeUVC3TopCutoff_of_dilation s hs
  refine ⟨k, t, fun L hL M n => ?_⟩
  rw [← nativeUVC3ScaleCutoff_eq_uvCutoff, nativeUVC3_uvCutoff_dilate s L hs hL, ht]
  rfl

/-- The undilated top cutoff is the old canonical cumulative cutoff. -/
theorem nativeUVC3TopCutoff_one (L : ℝ) (M : ℕ) (n : ℤ × ℤ) :
    nativeUVC3TopCutoff L ⟨1, by norm_num⟩ M n = nativeUVC3ScaleCutoff L M n := by
  simp only [nativeUVC3TopCutoff, nativeUVC3ScaleCutoff, one_mul]

/-- The top multiplier vanishes outside the carrier for scale `M+1`. -/
theorem nativeUVC3TopCutoff_eq_zero (L : ℝ) (t : NativeUVC3TopDilation) (M : ℕ)
    (n : ℤ × ℤ) (hn : 4 * (2 : ℝ)^M ≤ momentumNorm (referenceDensityShellMomentum L n)) :
    nativeUVC3TopCutoff L t M n = 0 := by
  let r := momentumNorm (referenceDensityShellMomentum L n)
  let a : ℝ := (2 : ℝ)^M
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 4 ≤ a⁻¹ * r := (le_inv_mul_iff₀ ha).mpr (by simpa [r, a, mul_comm] using hn)
  have ht : (1 / 2 : ℝ) ≤ (t : ℝ) := t.property.1
  unfold nativeUVC3TopCutoff
  rw [zpow_neg, zpow_natCast, mul_assoc]
  apply GMT17Native.chartProfile.eq_zero
  calc
    2 = (1 / 2 : ℝ) * 4 := by norm_num
    _ ≤ (t : ℝ) * (a⁻¹ * r) := mul_le_mul ht hr (by norm_num) (by linarith)

/-- Relative to the canonical cutoff at `M`, the transported cutoff
adds a single partial shell. Its support is uniform in the real dilation. -/
theorem nativeUVC3TopShell_support (L : ℝ) (t : NativeUVC3TopDilation) (M : ℕ)
    (n : ℤ × ℤ) (hn : nativeUVC3TopCutoff L t M n ≠ nativeUVC3ScaleCutoff L M n) :
    (2 : ℝ)^M < momentumNorm (referenceDensityShellMomentum L n) ∧
      momentumNorm (referenceDensityShellMomentum L n) < 4 * (2 : ℝ)^M := by
  let p := momentumNorm (referenceDensityShellMomentum L n)
  let a : ℝ := (2 : ℝ)^M
  have ha : 0 < a := by dsimp [a]; positivity
  have ht := t.property
  constructor
  · by_contra! h
    have hr : a⁻¹ * p ≤ 1 := (inv_mul_le_iff₀ ha).mpr (by simpa [a, p] using h)
    have htop : (t : ℝ) * (a⁻¹ * p) ≤ 1 := by
      calc
        _ ≤ 1 * (a⁻¹ * p) :=
          mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (inv_nonneg.mpr ha.le) (momentumNorm_nonneg _))
        _ ≤ 1 := by simpa using hr
    apply hn
    unfold nativeUVC3TopCutoff nativeUVC3ScaleCutoff
    rw [zpow_neg, zpow_natCast, mul_assoc,
      GMT17Native.chartProfile.eq_one _ htop, GMT17Native.chartProfile.eq_one _ hr]
  · by_contra! h
    apply hn
    rw [nativeUVC3TopCutoff_eq_zero L t M n h]
    symm
    unfold nativeUVC3ScaleCutoff
    rw [zpow_neg, zpow_natCast]
    exact GMT17Native.chartProfile.eq_zero _ ((le_inv_mul_iff₀ ha).mpr (by
      change a * 2 ≤ p
      change 4 * a ≤ p at h
      linarith))

/-- The chiral symbol of the partial shell at the upper cutoff. -/
noncomputable def nativeUVC3TopShellPropagator (t : NativeUVC3TopDilation)
    (M : ℕ) (ω : Bool) (q : ℝ × ℝ) : ℂ :=
  ((GMT17Native.chartProfile ((t : ℝ) * (2 : ℝ)^(-(M : ℤ)) * momentumNorm q) -
    GMT17Native.chartProfile ((2 : ℝ)^(-(M : ℤ)) * momentumNorm q) : ℝ) : ℂ) /
    referenceDensityShellDispersion ω q

/-- The partial shell symbol sampled on the shifted grid. -/
noncomputable def nativeUVC3TopShellMultiplier (L : ℝ) (t : NativeUVC3TopDilation)
    (M : ℕ) (ω : Bool) (n : ℤ × ℤ) : ℂ :=
  nativeUVC3TopShellPropagator t M ω (referenceDensityShellMomentum L n)

/-- The partial shell has the same pointwise momentum bound as a canonical
shell at its lower radius, independently of the dilation. -/
theorem nativeUVC3TopShellMultiplier_norm_le (L : ℝ) (t : NativeUVC3TopDilation) (M : ℕ)
    (ω : Bool) (n : ℤ × ℤ) :
    ‖nativeUVC3TopShellMultiplier L t M ω n‖ ≤ ((2 : ℝ)^M)⁻¹ := by
  change ‖((nativeUVC3TopCutoff L t M n - nativeUVC3ScaleCutoff L M n : ℝ) : ℂ) /
    referenceDensityShellDispersion ω (referenceDensityShellMomentum L n)‖ ≤ _
  by_cases hn : nativeUVC3TopCutoff L t M n = nativeUVC3ScaleCutoff L M n
  · simp [hn]
  have hr := (nativeUVC3TopShell_support L t M n hn).1
  have ha : 0 < (2 : ℝ)^M := by positivity
  have habs : |nativeUVC3TopCutoff L t M n - nativeUVC3ScaleCutoff L M n| ≤ 1 := by
    have htop₀ : 0 ≤ nativeUVC3TopCutoff L t M n := GMT17Native.chartProfile.nonneg _
    have htop₁ : nativeUVC3TopCutoff L t M n ≤ 1 := GMT17Native.chartProfile.le_one _
    have hbase₀ : 0 ≤ nativeUVC3ScaleCutoff L M n := GMT17Native.chartProfile.nonneg _
    have hbase₁ : nativeUVC3ScaleCutoff L M n ≤ 1 := GMT17Native.chartProfile.le_one _
    exact abs_le.mpr ⟨by linarith only [htop₀, hbase₁], by linarith only [htop₁, hbase₀]⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    referenceDensityShellDispersion_norm]
  rw [← one_div]
  exact (div_le_div_of_nonneg_right habs (ha.trans hr).le).trans
    (one_div_le_one_div_of_le ha hr.le)

/-- The active modes of the partial top shell. -/
noncomputable def nativeUVC3TopShellActive (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (M : ℕ) : Finset (ReferenceDensityRetainedMode L hL (M+1)) :=
  Finset.univ.filter (fun n => nativeUVC3TopCutoff L t M n.1 ≠ nativeUVC3ScaleCutoff L M n.1)

/-- The antiperiodic covariance of the partial top shell. -/
noncomputable def nativeUVC3TopShellKernel (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ n ∈ nativeUVC3TopShellActive L hL t M,
    nativeUVC3TopShellMultiplier L t M ω n.1 *
      Complex.exp (referenceDensityTorusRawFourierPhase L n.1 x)

/-- The transported partial shell has a squared Gram bound uniform in
the real shift of the upper cutoff. -/
theorem nativeUVC3TopShell_gram (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (t : NativeUVC3TopDilation) (M : ℕ) (ω : Bool) :
    let μ := infraredDiscreteMomentumMeasure (nativeUVC3TopShellActive L hL t M)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, nativeUVC3TopShellKernel L hL t M ω (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ 1700*(2 : ℝ)^M) ∧
      (∀ y, ‖B y‖^2 ≤ 1700*(2 : ℝ)^M) := by
  dsimp only
  let S := nativeUVC3TopShellActive L hL t M
  let p := fun k : ReferenceDensityRetainedMode L hL (M+1) => referenceDensityShellMomentum L k.1
  let a : ℝ := (2 : ℝ)^M
  have ha : 0 < a := by dsimp [a]; positivity
  have hLa : 1 ≤ L*a := by
    have ha₁ : 1 ≤ a := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul hL₁ ha₁ zero_le_one hL.le
  obtain ⟨A, B, hAB, hA, hB⟩ := infraredDiscreteGram_bound S p ((L^2)⁻¹) a⁻¹
    (by positivity) (nativeUVC3TopShellPropagator t M ω)
    (fun n _ => nativeUVC3TopShellMultiplier_norm_le L t M ω n.1)
  let ball := referenceDensityShiftedLatticeBall L (4*a)
  obtain ⟨hfin, hbound⟩ := referenceDensityShiftedLatticeBall_ncard_le L (4*a) hL₁ (by positivity)
  have hsub : S.image Subtype.val ⊆ hfin.toFinset := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    exact hfin.mem_toFinset.mpr (nativeUVC3TopShell_support L t M k.1 (Finset.mem_filter.mp hk).2).2.le
  have hcount : S.card ≤ ball.ncard := by
    rw [Set.ncard_eq_toFinset_card ball hfin, ← Finset.card_image_of_injective S Subtype.val_injective]
    exact Finset.card_le_card hsub
  have hcard : (S.card : ℝ) ≤ 100*((L*(4*a))^2+1) :=
    (show (S.card : ℝ) ≤ (ball.ncard : ℝ) by exact_mod_cast hcount).trans hbound
  have hboundGram : (L^2)⁻¹ * (S.card : ℝ) * a⁻¹ ≤ 1700*a := by
    have hsq : 1 ≤ (L*a)^2 := one_le_pow₀ hLa
    calc
      _ ≤ (L^2)⁻¹ * (1700*(L*a)^2) * a⁻¹ := by
        gcongr
        nlinarith only [hcard, hsq]
      _ = _ := by field_simp
  refine ⟨fun x => A (-x), fun y => B (-y), ?_,
    fun x => (hA (-x)).trans hboundGram, fun y => (hB (-y)).trans hboundGram⟩
  intro x y
  rw [← hAB]
  have hphase (k : ReferenceDensityRetainedMode L hL (M+1)) :
      Complex.I * (momentumPairing (p k) (-x - -y) : ℂ) =
        referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase momentumPairing p
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  simp_rw [hphase]
  unfold nativeUVC3TopShellKernel
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1

end TiltedIsing.Impl.Reference

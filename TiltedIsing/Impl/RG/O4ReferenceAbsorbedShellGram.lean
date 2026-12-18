-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceIRShellBounds
public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellSpatial
public import TiltedIsing.Impl.RG.ReferenceUVPositionWick
import all TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellCutoff
import Mathlib.Tactic

/-! # Uniform Gram reserves for the absorbed shell -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

/-- Multiply a shell symbol by a momentum-dependent scalar
factor before performing the finite antiperiodic Fourier transform. -/
@[expose] noncomputable def o4SpatialWeightedShellKernel
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool)
    (F : (ℝ × ℝ) → ℂ) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ k : ReferenceDensityRetainedMode L hL M,
    Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
      (referenceDensityShellPropagator L h ω k.1 * F (referenceDensityShellMomentum L k.1))

private theorem o4SpatialWeightedShellKernel_gram
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (ω : Bool)
    (F : (ℝ × ℝ) → ℂ) (K : ℝ) (hK : 0 ≤ K) (hF : ∀ p, ‖F p‖ ≤ K) :
    let μ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M h)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, o4SpatialWeightedShellKernel L hL M h ω F (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ K*(1000*(2 : ℝ)^h)) ∧
      (∀ y, ‖B y‖^2 ≤ K*(1000*(2 : ℝ)^h)) := by
  dsimp only
  let S := referenceUV_shellActive L hL M h
  let p := fun k : ReferenceDensityRetainedMode L hL M => referenceDensityShellMomentum L k.1
  let m := fun q => referenceDensityShellProfilePropagator h ω q * F q
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by dsimp [s]; positivity
  have hm (k : ReferenceDensityRetainedMode L hL M) :
      m (p k) = referenceDensityShellPropagator L h ω k.1 * F (p k) := rfl
  rcases le_or_gt (L*s) 1 with hLs | hLs
  · have hk : 0 ≤ K*(1000*(2 : ℝ)^h) := by positivity
    refine ⟨fun _ => 0, fun _ => 0, ?_, fun _ => by simpa using hk, fun _ => by simpa using hk⟩
    intro x y
    rw [inner_zero_left, o4SpatialWeightedShellKernel, Finset.sum_eq_zero, mul_zero]
    intro k _
    have hz : referenceDensityShellCutoff L h k.1 = 0 := by
      by_contra hn
      exact (not_lt_of_ge hLs) (referenceIR_one_lt_scale_of_shellCutoff_ne_zero L hL h k.1 hn)
    simp [referenceDensityShellPropagator, hz]
  have hcap : ∀ k ∈ S, ‖m (p k)‖ ≤ K * (2 : ℝ)^(-(h-1)) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have hp : ‖referenceDensityShellPropagator L h ω k.1‖ ≤ (2 : ℝ)^(-(h-1)) := by
      simpa [hk'] using referenceDensityShellPropagator_norm_le_of_cutoff L hL h ω k.1
    rw [hm, norm_mul, mul_comm K]
    exact mul_le_mul hp (hF _) (norm_nonneg _) (by positivity)
  obtain ⟨A,B,hi,hA,hB⟩ := infraredDiscreteGram_bound S p ((L^2)⁻¹)
    (K * (2 : ℝ)^(-(h-1))) (by positivity) m hcap
  have hcard : (S.card : ℝ) ≤ 100 * ((L * (2*s))^2 + 1) := by
    have hn : S.card ≤ (referenceDensityShiftedLatticeBall L ((2 : ℝ)^(h+1))).ncard := by
      have hz (k : ℤ × ℤ) : k+(0,0)=k := by ext <;> simp
      simpa [S, referenceUV_shellActive, hz] using
        referenceDensityShellActiveModes_card_le L hL₁ hL M h (0,0)
    have hc : (S.card : ℝ) ≤
        ((referenceDensityShiftedLatticeBall L ((2 : ℝ)^(h+1))).ncard : ℝ) := by exact_mod_cast hn
    have he : (2 : ℝ)^(h+1) = 2*s := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    exact hc.trans (by simpa only [he] using
      (referenceDensityShiftedLatticeBall_ncard_le L ((2 : ℝ)^(h+1)) hL₁ (by positivity)).2)
  have hconst : (L^2)⁻¹ * (S.card : ℝ) * (2 : ℝ)^(-(h-1)) ≤ 1000*s := by
    have he : (2 : ℝ)^(-(h-1)) = 2/s := by
      rw [show -(h-1)=1-h by omega, zpow_sub₀ (by norm_num), zpow_one]
    have hsq : 1 ≤ (L*s)^2 := one_le_pow₀ hLs.le
    calc
      _ ≤ (L^2)⁻¹ * (500*(L*s)^2) * (2/s) := by
        rw [he]
        gcongr
        nlinarith only [hcard, hsq]
      _ = _ := by field_simp; ring
  have hc : (L^2)⁻¹ * (S.card : ℝ) * (K * (2 : ℝ)^(-(h-1))) ≤ K*(1000*s) := by
    calc
      _ = K*((L^2)⁻¹ * (S.card : ℝ) * (2 : ℝ)^(-(h-1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hconst hK
  refine ⟨fun x => A (-x), fun y => B (-y), ?_,
    fun x => (hA (-x)).trans hc, fun y => (hB (-y)).trans hc⟩
  intro x y
  rw [← hi]
  have hphase (k : ReferenceDensityRetainedMode L hL M) :
      Complex.I * (momentumPairing (p k) (-x - -y) : ℂ) =
        referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase momentumPairing p
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  simp_rw [hphase, hm]
  unfold o4SpatialWeightedShellKernel
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1
  simp only [S, referenceUV_shellActive, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : referenceDensityShellCutoff L h k.1 = 0
  · simp [hk, referenceDensityShellPropagator]
  · simp [hk, mul_comm, p]

/-- The momentum factor in the S5 absorbed shell is uniformly bounded
on the half-unit scalar disc. No restriction on period or scale enters. -/
@[expose] noncomputable def o4SpatialAbsorptionFactor (h : ℤ) (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  (1+z)/(1+z*(honeycombShellCutoff ((2 : ℝ)^(-h) • p) : ℂ))

private theorem o4SpatialAbsorptionFactor_sub_le (h : ℤ) (z w : ℂ)
    (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2) (p : ℝ × ℝ) :
    ‖o4SpatialAbsorptionFactor h z p - o4SpatialAbsorptionFactor h w p‖ ≤ 4*‖z-w‖ :=
  o4AbsorptionFactor_sub_le _
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) z w hz hw

/-- The actual absorbed shell has a Gram representation with squared
vector norms at most (3000,2^h) at every scale and cutoff. -/
theorem o4SpatialAbsorbedShell_gram
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (ω : Bool)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    let μ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M h)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    let G := o4SpatialWeightedShellKernel L hL M h ω (o4SpatialAbsorptionFactor h z)
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, G (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ 3*(1000*(2 : ℝ)^h)) ∧
      (∀ y, ‖B y‖^2 ≤ 3*(1000*(2 : ℝ)^h)) := by
  apply o4SpatialWeightedShellKernel_gram L hL hL₁ M h ω _ 3 (by norm_num)
  intro p
  have he : o4SpatialAbsorptionFactor h 0 p = 1 := by simp [o4SpatialAbsorptionFactor]
  have hdiff := o4SpatialAbsorptionFactor_sub_le h z 0 hz (by simp) p
  rw [he, sub_zero] at hdiff
  have hle := norm_sub_le (o4SpatialAbsorptionFactor h z p - 1) (-1)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at hle
  linarith

/-- The scalar cutoff difference has its own Gram reserve. The common
bound is linear in the scalar change and applies to every residual
line in the shell cumulant. -/
theorem o4SpatialAbsorbedShell_difference_gram
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (ω : Bool)
    (z w : ℂ) (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2) :
    let μ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M h)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    let G := fun q => o4SpatialWeightedShellKernel L hL M h ω (o4SpatialAbsorptionFactor h z) q -
      o4SpatialWeightedShellKernel L hL M h ω (o4SpatialAbsorptionFactor h w) q
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, G (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ (4*‖z-w‖)*(1000*(2 : ℝ)^h)) ∧
      (∀ y, ‖B y‖^2 ≤ (4*‖z-w‖)*(1000*(2 : ℝ)^h)) := by
  have hG (q : ℝ × ℝ) :
      o4SpatialWeightedShellKernel L hL M h ω (o4SpatialAbsorptionFactor h z) q -
        o4SpatialWeightedShellKernel L hL M h ω (o4SpatialAbsorptionFactor h w) q =
      o4SpatialWeightedShellKernel L hL M h ω
        (fun p => o4SpatialAbsorptionFactor h z p - o4SpatialAbsorptionFactor h w p) q := by
    simp only [o4SpatialWeightedShellKernel, ← mul_sub, ← Finset.sum_sub_distrib]
  obtain ⟨A,B,hAB,hA,hB⟩ := o4SpatialWeightedShellKernel_gram L hL hL₁ M h ω
    (fun p => o4SpatialAbsorptionFactor h z p - o4SpatialAbsorptionFactor h w p)
    (4*‖z-w‖) (by positivity) (o4SpatialAbsorptionFactor_sub_le h z w hz hw)
  exact ⟨A,B,fun x y => (hG (x-y)).trans (hAB x y),hA,hB⟩

/-- A position contraction of the actual S5 absorbed matrix reads
the uniformly Gram-bounded kernel. Opposite chiralities have
zero position covariance. -/
theorem o4SpatialAbsorbed_positionProbe_contract
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (N j : ℕ) (L : ℝ) (hL : 0 < L) (z : ℂ) (ω ω' : Bool) (x y : ℝ × ℝ) :
    let S := D.shell.dStar.val * L
    let hS := mul_pos D.shell.dStar.property hL
    let P := gmt20MatchingParameters D
    let C := o4SpatialModeCovariance D N L hL
      (P.shellCovariance (o4UVRadius D N) L (N+j) z)
    (∑ i, ∑ k, referenceUV_positionProbe S hS N ω x i * C i k *
      referenceUV_positionProbe S hS N ω' (-y) k) =
      if ω = ω' then -o4SpatialWeightedShellKernel S hS N (-(j : ℤ)) ω
        (o4SpatialAbsorptionFactor (-(j : ℤ)) z) (x-y) else 0 := by
  classical
  intro S hS P C
  let K := fun (c : Bool) (k : ReferenceDensityRetainedMode S hS N) =>
    (-(S : ℂ)^2) * referenceDensityShellPropagator S (-(j : ℤ)) c k.1 *
      o4SpatialAbsorptionFactor (-(j : ℤ)) z (referenceDensityShellMomentum S k.1)
  have hc : C = Matrix.diagonal (fun i =>
      let a := referenceDensityTorusDecode S hS N i
      K a.1 a.2) :=
    o4SpatialModeCovariance_absorbed_eq D hχ N j L hL z
  let a := referenceUV_positionProbe S hS N ω x
  let b := referenceUV_positionProbe S hS N ω' (-y)
  change (∑ i, ∑ k, a i * C i k * b k) = _
  have hdiag (i) : (∑ k, a i * C i k * b k) = a i * C i i * b i := by
    apply Finset.sum_eq_single i
    · intro k _ hk
      rw [hc, Matrix.diagonal_apply_ne _ (Ne.symm hk), mul_zero, zero_mul]
    · simp
  simp_rw [hdiag]
  rw [← Equiv.sum_comp (referenceDensityTorusFieldModeEquiv S hS N) (fun i => a i * C i i * b i),
    Fintype.sum_prod_type]
  have he (c : Bool) (k : ReferenceDensityRetainedMode S hS N) :
      let i := referenceDensityTorusFieldModeEquiv S hS N (c,k)
      a i * C i i * b i =
        if c = ω ∧ c = ω' then -(((S : ℂ)^2)⁻¹ *
          (Complex.exp (referenceDensityTorusRawFourierPhase S k.1 (x-y)) *
            (referenceDensityShellPropagator S (-(j : ℤ)) c k.1 *
              o4SpatialAbsorptionFactor (-(j : ℤ)) z (referenceDensityShellMomentum S k.1)))) else 0 := by
    dsimp [a,b,referenceUV_positionProbe,referenceDensityTorusDecode]
    rw [hc, Matrix.diagonal_apply_eq]
    simp only [referenceDensityTorusDecode, Equiv.symm_apply_apply]
    by_cases hcw : c = ω ∧ c = ω'
    · rw [if_pos hcw.1, if_pos hcw.2, if_pos hcw]
      have hphase : referenceDensityTorusRawFourierPhase S k.1 x +
          referenceDensityTorusRawFourierPhase S k.1 (-y) =
          referenceDensityTorusRawFourierPhase S k.1 (x-y) := by
        unfold referenceDensityTorusRawFourierPhase
        simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
        push_cast
        ring
      rw [← hphase, Complex.exp_add]
      dsimp only [K]
      field_simp [Complex.ofReal_ne_zero.mpr hS.ne']
    · rw [if_neg hcw]
      rcases not_and_or.mp hcw with hn | hn
      · rw [if_neg hn, zero_mul, zero_mul]
      · rw [if_neg hn, mul_zero]
  simp_rw [he]
  cases ω <;> cases ω' <;>
    simp [o4SpatialWeightedShellKernel, ← Finset.mul_sum]

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVSpatialShellGram
public import TiltedIsing.Impl.RG.GaussianUVInput
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-! # The R2 Gram bound on the reciprocal grid -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open MeasureTheory
open scoped InnerProductSpace

private theorem packet8UVLengthUnit_pos (D : AdaptedInfraredCutoffData) :
    0 < packet8UVLengthUnit D := by
  unfold packet8UVLengthUnit
  exact div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))

/-- The reciprocal map for the `ςL` period. Its grid points are the 
adapted modes divided by `ς`. -/
noncomputable def packet8GaussianUVSpatialReciprocalEquiv
    (D : AdaptedInfraredCutoffData) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := by
  let a := 2 * Real.pi
  have ha : a ≠ 0 := ne_of_gt (by
    dsimp [a]
    exact mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  exact
    { toFun := fun q => a • q
      invFun := fun q => a⁻¹ • q
      left_inv := by
        intro q
        simp only [smul_smul, inv_mul_cancel₀ ha, one_smul]
      right_inv := by
        intro q
        simp only [smul_smul, mul_inv_cancel₀ ha, one_smul]
      map_add' := by
        intro q r
        exact smul_add a q r
      map_smul' := by
        intro c q
        calc
          a • (c • q) = (a * c) • q := smul_smul _ _ _
          _ = (c * a) • q := by rw [mul_comm]
          _ = c • (a • q) := (smul_smul _ _ _).symm }

/-- The shifted reciprocal grid at period `ςL` is `adaptedMode(L,n)/ς`.
This is the unscaled grid normalization used by the Gaussian UV input. -/
theorem packet8GaussianUVSpatialReciprocalPoint_eq_scaled_adaptedMode
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (z : ℤ × ℤ) :
    infraredReciprocalPoint (packet8GaussianUVSpatialReciprocalEquiv D)
      (packet8UVTorusSize D L) (1 / 2, 1 / 2) z =
      ((adaptedMode L z).1 / packet8UVLengthUnit D,
        (adaptedMode L z).2 / packet8UVLengthUnit D) := by
  have hσ : 0 < packet8UVLengthUnit D := packet8UVLengthUnit_pos D
  have hratio : (packet8UVTorusSize D L)⁻¹ * (2 * Real.pi) =
      (2 * Real.pi / L) / packet8UVLengthUnit D := by
    unfold packet8UVTorusSize
    field_simp [ne_of_gt hσ, ne_of_gt hL]
  rw [infraredReciprocalPoint]
  change (packet8UVTorusSize D L)⁻¹ • ((2 * Real.pi) •
    (((z.1 : ℝ), (z.2 : ℝ)) + (1 / 2, 1 / 2))) = _
  rw [smul_smul, hratio]
  ext <;> simp [adaptedMode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    div_eq_mul_inv] <;> ring

/-- The finite supported-grid Gram factorization specialized to the 
period `ςL`, first on the normalized grid `adaptedMode(L,n)/ς`. Pulling the
Gram variables back by `x ↦ ςx` and sharing the kernel factor `ς` between the
two vectors gives the `ς` loss in each squared norm. -/
theorem packet8GaussianPartialShell_grid_gram_of_P180_period
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hsize : 8 ≤ packet8UVTorusSize D L) :
    let σ := packet8UVLengthUnit D
    let T := packet8UVTorusSize D L
    let q := fun z : ℤ × ℤ =>
      ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
        (chirality : Bool) (S : Finset (ℤ × ℤ)),
        (∀ z ∈ S, momentumNorm (q z) ≤
          4 * Real.rpow 2 (j : ℝ)) →
        (∀ z, z ∉ S → packet8GaussianPartialShellMultiplier D j θ chirality
          (q z) = 0) →
        ∃ U W : (ℝ × ℝ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure S
          (infraredReciprocalPoint (packet8GaussianUVSpatialReciprocalEquiv D)
            T (1 / 2, 1 / 2))
          ((T)⁻¹ ^ 2)),
          (∀ x y, ((L : ℂ)^2)⁻¹ * (∑ z ∈ S,
            (σ : ℂ)⁻¹ * packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
              Complex.exp (Complex.I * (momentumPairing (adaptedMode L z) (x - y) : ℂ))) =
            ⟪U x, W y⟫_ℂ) ∧
          (∀ z, z ∉ S → packet8GaussianPartialShellMultiplier D j θ chirality
            (q z) = 0) ∧
          (∀ x, ‖U x‖ ^ 2 ≤ C * σ * Real.rpow 2 (j : ℝ)) ∧
          (∀ y, ‖W y‖ ^ 2 ≤ C * σ * Real.rpow 2 (j : ℝ)) := by
  dsimp only
  let σ := packet8UVLengthUnit D
  let n := packet8UVTorusSize D L
  let v := n⁻¹ ^ 2
  let B := (2 * Real.pi)⁻¹
  have hσ : 0 < σ := packet8UVLengthUnit_pos D
  have hn : 0 < n := by dsimp [n]; exact mul_pos hσ hL
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hVn : v * n ^ 2 ≤ 1 := by
    dsimp [v]
    rw [← mul_pow, inv_mul_cancel₀ hn.ne', one_pow]
  have hA : ∀ p, |((packet8GaussianUVSpatialReciprocalEquiv D).symm p).1| ≤
      B * momentumNorm p ∧
      |((packet8GaussianUVSpatialReciprocalEquiv D).symm p).2| ≤
        B * momentumNorm p := by
    intro p
    have ha : 0 < 2 * Real.pi := by positivity
    have hc₁ : |p.1| ≤ momentumNorm p := by
      change |p.1| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2])
    have hc₂ : |p.2| ≤ momentumNorm p := by
      change |p.2| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1])
    have hInv (x : ℝ × ℝ) :
        (packet8GaussianUVSpatialReciprocalEquiv D).symm x =
          (2 * Real.pi)⁻¹ • x := by
      simp [packet8GaussianUVSpatialReciprocalEquiv]
    constructor
    · rw [hInv p]
      change |(2 * Real.pi)⁻¹ * p.1| ≤ B * momentumNorm p
      rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
      exact mul_le_mul_of_nonneg_left hc₁ (by positivity)
    · rw [hInv p]
      change |(2 * Real.pi)⁻¹ * p.2| ≤ B * momentumNorm p
      rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
      exact mul_le_mul_of_nonneg_left hc₂ (by positivity)
  have hgrid (z : ℤ × ℤ) :
      infraredReciprocalPoint (packet8GaussianUVSpatialReciprocalEquiv D)
        n (1 / 2, 1 / 2) z =
        ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) := by
    simpa [n, σ] using
      packet8GaussianUVSpatialReciprocalPoint_eq_scaled_adaptedMode D hL z
  obtain ⟨C, hC, hgram⟩ :=
    packet8GaussianPartialShell_grid_gram_of_periodData D
      (packet8GaussianUVSpatialReciprocalEquiv D) B 1 n v
      hB (by norm_num) (by simpa [n] using hsize) (by positivity) hVn hA
      (1 / 2, 1 / 2)
  refine ⟨C, hC, ?_⟩
  intro j θ hθ₀ hθ₁ chirality S hS hSupport
  have hS' : ∀ z ∈ S, momentumNorm
      (infraredReciprocalPoint (packet8GaussianUVSpatialReciprocalEquiv D)
        n (1 / 2, 1 / 2) z) ≤ 4 * Real.rpow 2 (j : ℝ) := by
    intro z hz
    rw [hgrid z]
    exact hS z hz
  have hSupport' : ∀ z, z ∉ S → packet8GaussianPartialShellMultiplier D j θ chirality
      (infraredReciprocalPoint (packet8GaussianUVSpatialReciprocalEquiv D)
        n (1 / 2, 1 / 2) z) = 0 := by
    intro z hz
    rw [hgrid z]
    exact hSupport z hz
  obtain ⟨U₀, W₀, hinner, hzero, hU, hW⟩ :=
    hgram j θ hθ₀ hθ₁ chirality S hS' hSupport'
  let r := Real.sqrt σ
  have hr : 0 < r := Real.sqrt_pos.mpr hσ
  have hr2 : r ^ 2 = σ := Real.sq_sqrt hσ.le
  let U := fun x => (r : ℂ) • U₀ (σ • x)
  let W := fun y => (r : ℂ) • W₀ (σ • y)
  refine ⟨U, W, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := hinner (σ • x) (σ • y)
    have hphase (z : ℤ × ℤ) :
        momentumPairing
            ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)
            (σ • (x - y)) = momentumPairing (adaptedMode L z) (x - y) := by
      simp [momentumPairing, Prod.smul_fst, Prod.smul_snd,
        div_eq_mul_inv, smul_eq_mul]
      field_simp [ne_of_gt hσ]
    have hcoeff : ((L : ℂ)^2)⁻¹ * (σ : ℂ)⁻¹ =
        (σ : ℂ) * ((n : ℂ)^2)⁻¹ := by
      have hns : n = σ * L := by rfl
      rw [hns]
      have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp [hσC, hLC]
      push_cast
      ring
    have hvC : (v : ℂ) = ((n : ℂ)^2)⁻¹ := by
      dsimp [v]
      push_cast
      ring
    have hinner' := hinner (σ • x) (σ • y)
    simp_rw [hgrid] at hinner'
    have hxy : σ • x - σ • y = σ • (x - y) := (smul_sub σ x y).symm
    simp_rw [hxy, hphase] at hinner'
    have hscaleSum :
        (∑ z ∈ S, ((σ : ℂ) * ((n : ℂ)^2)⁻¹) *
          (packet8GaussianPartialShellMultiplier D j θ chirality
            ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
            Complex.exp (Complex.I *
              (momentumPairing (adaptedMode L z) (x - y) : ℂ)))) =
        (σ : ℂ) * (((n : ℂ)^2)⁻¹ *
          ∑ z ∈ S, packet8GaussianPartialShellMultiplier D j θ chirality
            ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
            Complex.exp (Complex.I *
              (momentumPairing (adaptedMode L z) (x - y) : ℂ))) := by
      calc
        _ = ∑ z ∈ S, (σ : ℂ) * (((n : ℂ)^2)⁻¹ *
              (packet8GaussianPartialShellMultiplier D j θ chirality
                ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
                Complex.exp (Complex.I *
                  (momentumPairing (adaptedMode L z) (x - y) : ℂ)))) := by
          apply Finset.sum_congr rfl
          intro z hz
          ring
        _ = (σ : ℂ) * ∑ z ∈ S, ((n : ℂ)^2)⁻¹ *
              (packet8GaussianPartialShellMultiplier D j θ chirality
                ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
                Complex.exp (Complex.I *
                  (momentumPairing (adaptedMode L z) (x - y) : ℂ))) :=
          (Finset.mul_sum _ _ _).symm
        _ = (σ : ℂ) * (((n : ℂ)^2)⁻¹ *
              ∑ z ∈ S, packet8GaussianPartialShellMultiplier D j θ chirality
                ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
                Complex.exp (Complex.I *
                  (momentumPairing (adaptedMode L z) (x - y) : ℂ))) := by
          congr 1
          exact (Finset.mul_sum _ _ _).symm
    calc
      ((L : ℂ)^2)⁻¹ * (∑ z ∈ S,
          (σ : ℂ)⁻¹ * packet8GaussianPartialShellMultiplier D j θ chirality
            ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
          Complex.exp (Complex.I *
            (momentumPairing (adaptedMode L z) (x - y) : ℂ)))
          = ∑ z ∈ S, (((L : ℂ)^2)⁻¹ * (σ : ℂ)⁻¹) *
              (packet8GaussianPartialShellMultiplier D j θ chirality
                ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
                Complex.exp (Complex.I *
                  (momentumPairing (adaptedMode L z) (x - y) : ℂ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = ∑ z ∈ S, ((σ : ℂ) * ((n : ℂ)^2)⁻¹) *
            (packet8GaussianPartialShellMultiplier D j θ chirality
              ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
              Complex.exp (Complex.I *
                (momentumPairing (adaptedMode L z) (x - y) : ℂ))) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [hcoeff]
      _ = (σ : ℂ) * (((n : ℂ)^2)⁻¹ *
            ∑ z ∈ S, packet8GaussianPartialShellMultiplier D j θ chirality
              ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
              Complex.exp (Complex.I *
                (momentumPairing (adaptedMode L z) (x - y) : ℂ))) := hscaleSum
      _ = (σ : ℂ) * (((v : ℂ) *
            ∑ z ∈ S, packet8GaussianPartialShellMultiplier D j θ chirality
              ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) *
              Complex.exp (Complex.I *
                (momentumPairing (adaptedMode L z) (x - y) : ℂ)))) := by
        rw [hvC]
      _ = (σ : ℂ) * ⟪U₀ (σ • x), W₀ (σ • y)⟫_ℂ := by
        rw [← hinner']
      _ = ⟪U x, W y⟫_ℂ := by
        change (σ : ℂ) * ⟪U₀ (σ • x), W₀ (σ • y)⟫_ℂ =
          ⟪(r : ℂ) • U₀ (σ • x), (r : ℂ) • W₀ (σ • y)⟫_ℂ
        have hrC : (r : ℂ) * (r : ℂ) = (σ : ℂ) := by
          rw [← Complex.ofReal_mul]
          have hrmul : r * r = σ := by simpa [pow_two] using hr2
          exact_mod_cast hrmul
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [← hrC]
        ring
  · intro z hz
    rw [← hgrid z]
    exact hzero z hz
  · intro x
    have hnormr : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc
      ‖U x‖ ^ 2 = σ * ‖U₀ (σ • x)‖ ^ 2 := by
        change ‖(r : ℂ) • U₀ (σ • x)‖ ^ 2 = _
        rw [norm_smul, hnormr, mul_pow, hr2]
      _ ≤ σ * (C * Real.rpow 2 (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (hU (σ • x)) hσ.le
      _ = C * σ * Real.rpow 2 (j : ℝ) := by ring
  · intro y
    have hnormr : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc
      ‖W y‖ ^ 2 = σ * ‖W₀ (σ • y)‖ ^ 2 := by
        change ‖(r : ℂ) • W₀ (σ • y)‖ ^ 2 = _
        rw [norm_smul, hnormr, mul_pow, hr2]
      _ ≤ σ * (C * Real.rpow 2 (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (hW (σ • y)) hσ.le
      _ = C * σ * Real.rpow 2 (j : ℝ) := by ring

end TiltedIsing.Impl.RG.Weak51

end

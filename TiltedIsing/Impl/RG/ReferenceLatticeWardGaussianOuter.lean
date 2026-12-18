-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianPhysical
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import TiltedIsing.Impl.RG.ReferenceLatticeShellDifference
import Mathlib.Tactic

/-! # Uniform decay of nonzero Gaussian images on compact shape families -/

public section

open Filter Topology

namespace TiltedIsing.Impl.RG

/-- The Gaussian period sum converges to its single planar image uniformly on a
compact family of invertible shapes as the dilation tends to infinity. -/
theorem referenceLatticePeriodizedGaussian_sub_planar_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) (x : ℝ × ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ t ≥ (1 : ℝ),
      ‖referenceLatticePeriodizedGaussian (t • S) x -
        Real.pi⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2))‖ ≤ C * Real.exp (-c * t ^ 2) := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_uniform_coercivity K hK hdet
  let c := a ^ 2 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  let G : ℤ × ℤ → ℝ := fun n => Real.exp (-c * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
  have hG : Summable G := summable_lattice_gaussian hc
  let P := Real.pi⁻¹ * Real.exp (x.1 ^ 2 + x.2 ^ 2)
  have hP : 0 < P := by dsimp [P]; positivity
  have hsum : 0 < ∑' n, G n :=
    hG.tsum_pos (fun _ => by dsimp [G]; positivity) (0 : ℤ × ℤ) (Real.exp_pos _)
  refine ⟨P * ∑' n, G n, c, mul_pos hP hsum, hc, ?_⟩
  intro S hS t ht
  have ht0 : 0 < t := one_pos.trans_le ht
  have hB : (t • S).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ ht0.ne') (hdet S hS)
  let I : (ℤ × ℤ) → ℝ := fun n => Real.pi⁻¹ *
    Real.exp (-((x + referenceLatticePeriodHom (t • S) n).1 ^ 2 +
      (x + referenceLatticePeriodHom (t • S) n).2 ^ 2))
  have hI : Summable I := referenceLatticePeriodizedGaussian_summable _ hB x
  have h0 : I 0 = Real.pi⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2)) := by
    simp [I]
  let F : (ℤ × ℤ) → ℝ := fun n => if n = 0 then 0 else I n
  have hF : Summable F := hI.of_nonneg_of_le (fun n => by
    dsimp only [F, I]
    split_ifs <;> positivity) (fun n => by
    dsimp only [F, I]
    split_ifs <;> first | exact le_rfl | positivity)
  have he : referenceLatticePeriodizedGaussian (t • S) x -
      Real.pi⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2)) = ∑' n, F n := by
    rw [← h0]
    let H : (ℤ × ℤ) → ℝ := fun n => if n = 0 then I 0 else 0
    have hH : Summable H := summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp only [Finset.mem_singleton] at hn
      simp [H, hn]
    have hHsum : ∑' n, H n = I 0 := by
      rw [tsum_eq_single 0 (fun n hn => by simp [H, hn])]
      simp [H]
    change (∑' n, I n) - I 0 = _
    rw [← hHsum, ← hI.tsum_sub hH]
    exact tsum_congr fun n => by by_cases h : n = 0 <;> simp [F, H, h]
  have hb (n : ℤ × ℤ) : ‖F n‖ ≤ P * Real.exp (-c * t ^ 2) * G n := by
    by_cases hn : n = 0
    · simp [F, hn, G, P]
      positivity
    let u : ℝ × ℝ := ((n.1 : ℝ), (n.2 : ℝ))
    let y := referenceLatticePeriodHom (t • S) n
    have hy : y = t • referenceLatticeMatrixApply S u := by
      simp [y, u, referenceLatticePeriodHom, referenceLatticeMatrixApply_smul_matrix]
    have hL : t * a * momentumNorm u ≤ momentumNorm y := by
      rw [hy]
      change _ ≤ momentumNorm (t * (referenceLatticeMatrixApply S u).1,
        t * (referenceLatticeMatrixApply S u).2)
      rw [momentumNorm_scale _ _ ht0]
      nlinarith [mul_le_mul_of_nonneg_left (hcoerce S hS u) ht0.le]
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg ht0.le ha.le) (momentumNorm_nonneg u)) hL 2
    have hN (z : ℝ × ℝ) : momentumNorm z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [mul_pow, mul_pow, hN, hN] at hsq
    have hu : 1 ≤ u.1 ^ 2 + u.2 ^ 2 := by
      have hz : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
        by_contra! h
        exact hn (Prod.ext h.1 h.2)
      rcases hz with h | h
      · have hi : (1 : ℤ) ≤ n.1 ^ 2 := by
          have hp : 0 < n.1 ^ 2 := sq_pos_of_ne_zero h
          omega
        have hr : (1 : ℝ) ≤ (n.1 : ℝ) ^ 2 := by exact_mod_cast hi
        nlinarith [sq_nonneg (n.2 : ℝ)]
      · have hi : (1 : ℤ) ≤ n.2 ^ 2 := by
          have hp : 0 < n.2 ^ 2 := sq_pos_of_ne_zero h
          omega
        have hr : (1 : ℝ) ≤ (n.2 : ℝ) ^ 2 := by exact_mod_cast hi
        nlinarith [sq_nonneg (n.1 : ℝ)]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have hsplit : c * t ^ 2 + c * (u.1 ^ 2 + u.2 ^ 2) ≤
        (t ^ 2 * a ^ 2 * (u.1 ^ 2 + u.2 ^ 2)) / 2 := by
      dsimp only [c]
      nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t),
        mul_le_mul_of_nonneg_right ht2 (show 0 ≤ u.1 ^ 2 + u.2 ^ 2 by positivity),
        mul_nonneg (sq_nonneg a) (show 0 ≤ t ^ 2 * (u.1 ^ 2 + u.2 ^ 2) - t ^ 2 by
          nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]),
        mul_nonneg (sq_nonneg a) (show 0 ≤ t ^ 2 * (u.1 ^ 2 + u.2 ^ 2) - (u.1 ^ 2 + u.2 ^ 2) by
          nlinarith [mul_le_mul_of_nonneg_right ht2 (show 0 ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)])]
    have hquad : (y.1 ^ 2 + y.2 ^ 2) / 2 ≤
        (x + y).1 ^ 2 + (x + y).2 ^ 2 + (x.1 ^ 2 + x.2 ^ 2) := by
      simp only [Prod.fst_add, Prod.snd_add]
      nlinarith [sq_nonneg (2 * x.1 + y.1), sq_nonneg (2 * x.2 + y.2)]
    have hbound : c * t ^ 2 + c * (u.1 ^ 2 + u.2 ^ 2) ≤
        (x + y).1 ^ 2 + (x + y).2 ^ 2 + (x.1 ^ 2 + x.2 ^ 2) :=
      hsplit.trans ((div_le_div_of_nonneg_right hsq (by norm_num)).trans hquad)
    simp only [F, if_neg hn, I, P, G, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr Real.pi_pos.le)
    change -((x + y).1 ^ 2 + (x + y).2 ^ 2) ≤ _
    linarith
  rw [he]
  have hmajor := hG.mul_left (P * Real.exp (-c * t ^ 2))
  exact (tsum_of_norm_bounded hmajor.hasSum hb).trans_eq (by
    rw [tsum_mul_left]
    ring)

/-- Poisson summation for the width-`u` Gaussian at the actual periodic momentum.
The area factor of the rescaled period lattice supplies `u²⁻¹` on the image side. -/
theorem referenceLatticeGaussianFourierSum_eq_scaled_periodization
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ)
    (u : ℝ) (hu : 0 < u) :
    let V := referenceLatticeVolume B
    let p := referenceLatticePeriodicMomentum B
    (V : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
      (Real.exp (-(u ^ 2 * ((p k).1 ^ 2 + (p k).2 ^ 2)) / 4) : ℂ) *
        Complex.exp (Complex.I * (momentumPairing (p k) x : ℂ)) =
      (((u ^ 2)⁻¹ * referenceLatticePeriodizedGaussian (u⁻¹ • B) (u⁻¹ • x) : ℝ) : ℂ) := by
  intro V p
  have hdet : (u⁻¹ • B).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu.ne')) hB
  have harea : |(u⁻¹ • B).det|⁻¹ = u ^ 2 * V⁻¹ := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (by positivity), mul_inv_rev,
      inv_pow, inv_inv]
    exact mul_comm _ _
  have hp (k : ℤ × ℤ) : referenceLatticePeriodicMomentum (u⁻¹ • B) k = u • p k := by
    rw [referenceLatticePeriodicMomentum_dilate B hB _ (inv_pos.mpr hu), inv_inv]
  have he (k : ℤ × ℤ) : referenceLatticeGaussianSample (u⁻¹ • B) k =
      (Real.exp (-(u ^ 2 * ((p k).1 ^ 2 + (p k).2 ^ 2)) / 4) : ℂ) := by
    rw [referenceLatticeGaussianSample, hp, momentumNorm, Real.sq_sqrt (by positivity)]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 2
    ring
  have hc (k : ℤ × ℤ) :
      (referenceLatticePeriodicMomentum (u⁻¹ • B) k).1 * (u⁻¹ • x).1 +
        (referenceLatticePeriodicMomentum (u⁻¹ • B) k).2 * (u⁻¹ • x).2 =
        momentumPairing (p k) x := by
    rw [hp]
    simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  rw [Complex.ofReal_mul, referenceLatticePeriodizedGaussian_fourier _ hdet, harea]
  simp_rw [he, hc, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, mul_assoc]
  rw [tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hu.ne')), one_mul, tsum_mul_left]

/-- Along every exhaustion in the compact shape family, the width-`u` Fourier
sum has the planar Gaussian limit. The shape may vary with each member. -/
theorem referenceLatticeGaussianFourierSum_tendsto
    {ι : Type*} {l : Filter ι} (S : ι → Matrix (Fin 2) (Fin 2) ℝ) (t : ι → ℝ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) (hS : ∀ᶠ i in l, S i ∈ K)
    (ht : Tendsto t l atTop) (x : ℝ × ℝ) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun i =>
      let B := t i • S i
      let p := referenceLatticePeriodicMomentum B
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
        (Real.exp (-(u ^ 2 * ((p k).1 ^ 2 + (p k).2 ^ 2)) / 4) : ℂ) *
          Complex.exp (Complex.I * (momentumPairing (p k) x : ℂ))) l
      (𝓝 ((((u ^ 2)⁻¹ * Real.pi⁻¹ * Real.exp
        (-((u⁻¹ • x).1 ^ 2 + (u⁻¹ • x).2 ^ 2))) : ℝ) : ℂ)) := by
  let v i := u⁻¹ * t i
  have hv : Tendsto v l atTop :=
    (tendsto_const_mul_atTop_of_pos (inv_pos.mpr hu)).2 ht
  let y := u⁻¹ • x
  obtain ⟨C, c, hC, hc, hbound⟩ := referenceLatticePeriodizedGaussian_sub_planar_le K hK hdet y
  have hlim : Tendsto (fun i => referenceLatticePeriodizedGaussian (v i • S i) y) l
      (𝓝 (Real.pi⁻¹ * Real.exp (-(y.1 ^ 2 + y.2 ^ 2)))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hdecay : Tendsto (fun i => C * Real.exp (-c * v i ^ 2)) l (𝓝 0) := by
      have hp := (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).comp hv
      have he := Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2 hp)
      simpa only [mul_zero, Function.comp_def] using he.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
    filter_upwards [hS, hv.eventually_ge_atTop 1] with i hi hvi
    exact hbound (S i) hi (v i) hvi
  have ht' : Tendsto (fun i => ((u ^ 2)⁻¹ * referenceLatticePeriodizedGaussian (v i • S i) y : ℝ)) l
      (𝓝 ((u ^ 2)⁻¹ * Real.pi⁻¹ * Real.exp (-(y.1 ^ 2 + y.2 ^ 2)))) := by
    simpa only [mul_assoc] using hlim.const_mul (u ^ 2)⁻¹
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp ht').congr'
  filter_upwards [hS, ht.eventually_ge_atTop 1] with i hi hti
  have hB : (t i • S i).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (one_pos.trans_le hti).ne') (hdet _ hi)
  have h := referenceLatticeGaussianFourierSum_eq_scaled_periodization (t i • S i) hB x u hu
  dsimp only at h
  rw [smul_smul] at h
  exact h.symm

end TiltedIsing.Impl.RG

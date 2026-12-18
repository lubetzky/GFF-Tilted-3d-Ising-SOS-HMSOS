-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLocInterfaces
import all TiltedIsing.Impl.V2.LocalFieldFourier
import TiltedIsing.Impl.V2.HsLocLatticeSampling

open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

noncomputable section

private theorem hsLocWindowFrequency_neg (j : ℕ) (m : ℤ × ℤ) :
    hsLocWindowFrequency j (-m) = -hsLocWindowFrequency j m := by
  ext i
  fin_cases i <;> simp [hsLocWindowFrequency, neg_div]

private theorem hsLocWindowMode_phase (j : ℕ) (m : ℤ × ℤ) (x : Plane) :
    2 * Real.pi * ⟪x, hsLocWindowFrequency j m⟫ =
      2 * Real.pi * ((m.1 : ℝ) * x 0 + (m.2 : ℝ) * x 1) / (4 * ((j : ℝ) + 2)) := by
  simp [hsLocWindowFrequency, PiLp.inner_apply, Fin.sum_univ_two]
  ring

public section

/-- The weighted real coordinates of a single window are square summable with a uniform bound. -/
theorem hsLocS2_sample_window (s : ℝ) (hs : 0 < s) (χ : ℕ → Plane → ℝ)
    (hχ : IsWindowCutoff χ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : BesselPotentialSpace Plane ℂ (-s) 2,
      ∃ a : lp (fun _ : (ℤ × ℤ) × Bool ↦ ℝ) 2, ‖a‖ ≤ C * ‖v‖ ∧
        ∀ i : (ℤ × ℤ) × Bool, ∃ Φ : 𝓢(Plane, ℂ),
          (∀ x, Φ x = (windowMode χ j i x : ℂ)) ∧
          a i = modeWeight s i.1 * (v.toDistr Φ).re := by
  classical
  obtain ⟨D, hD, hd⟩ := hsLocS2_exponential_samples s hs j (hχ j).1 (hasCompactSupport_cutoff hχ j)
  refine ⟨Real.sqrt (8 * D), Real.sqrt_pos.2 (by positivity), fun v ↦ ?_⟩
  obtain ⟨φ, hφ, hsum⟩ := hd v
  let Φ (i : (ℤ × ℤ) × Bool) : 𝓢(Plane, ℂ) :=
    if i.2 then (-Complex.I / 2 : ℂ) • (φ (-i.1) - φ i.1)
    else (1 / 2 : ℂ) • (φ i.1 + φ (-i.1))
  have hΦ (i) (x : Plane) : Φ i x = (windowMode χ j i x : ℂ) := by
    rcases i with ⟨m, d⟩
    let t := 2 * Real.pi * ⟪x, hsLocWindowFrequency j m⟫
    have hpos : φ m x = (χ j x : ℂ) * ((Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I) := by
      rw [hφ, show -2 * Real.pi * ⟪x, hsLocWindowFrequency j m⟫ = -t by dsimp [t]; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have hneg : φ (-m) x = (χ j x : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
      rw [hφ, hsLocWindowFrequency_neg, inner_neg_right, show
        -2 * Real.pi * -⟪x, hsLocWindowFrequency j m⟫ = t by dsimp [t]; ring,
        Complex.exp_ofReal_mul_I]
    have ht : 2 * Real.pi * ((m.1 : ℝ) * x 0 + (m.2 : ℝ) * x 1) /
        (4 * ((j : ℝ) + 2)) = t := (hsLocWindowMode_phase j m x).symm
    cases d <;>
      simp [Φ, windowMode, hpos, hneg, ht, smul_eq_mul, Complex.ofReal_mul] <;>
      ring_nf
    all_goals simp [Complex.I_sq]
  let A (i : (ℤ × ℤ) × Bool) := modeWeight s i.1 * (v.toDistr (Φ i)).re
  let b (m : ℤ × ℤ) := modeWeight s m * ‖v.toDistr (φ m)‖
  have hw (m : ℤ × ℤ) : 0 ≤ modeWeight s m := by unfold modeWeight; positivity
  have hweight (m : ℤ × ℤ) : modeWeight s (-m) = modeWeight s m := by
    simp [modeWeight]
  have hA (i) : ‖A i‖ ≤ b i.1 + b (-i.1) := by
    have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
    have hhalfI : ‖(-Complex.I / 2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
    have hΦnorm : ‖v.toDistr (Φ i)‖ ≤ ‖v.toDistr (φ i.1)‖ + ‖v.toDistr (φ (-i.1))‖ := by
      rcases i with ⟨m, d⟩
      cases d
      · simp only [Φ, Bool.false_eq_true, ↓reduceIte, map_smul, map_add, norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hhalf).trans (norm_add_le ..)
      · simp only [Φ, ↓reduceIte, map_smul, map_sub, norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hhalfI).trans
          ((norm_sub_le ..).trans_eq (add_comm ..))
    simp only [A, b, norm_mul, Real.norm_of_nonneg (hw i.1), hweight, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hΦnorm) (hw i.1)
  have hsq (i) : ‖A i‖ ^ 2 ≤ 2 * (b i.1 ^ 2 + b (-i.1) ^ 2) := by
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hA i) 2
    nlinarith [sq_nonneg (b i.1 - b (-i.1))]
  have hfinite (T : Finset ((ℤ × ℤ) × Bool)) : ∑ i ∈ T, ‖A i‖ ^ 2 ≤ 8 * D * ‖v‖ ^ 2 := by
    let S := T.image Prod.fst
    let e : (ℤ × ℤ) ↪ (ℤ × ℤ) := ⟨Neg.neg, neg_injective⟩
    have hsneg : ∑ m ∈ S, b (-m) ^ 2 ≤ D * ‖v‖ ^ 2 := by
      change ∑ m ∈ S, b (e m) ^ 2 ≤ _
      rw [← Finset.sum_map S e (fun m ↦ b m ^ 2)]
      exact hsum _
    calc
      _ ≤ ∑ i ∈ T, 2 * (b i.1 ^ 2 + b (-i.1) ^ 2) := Finset.sum_le_sum fun i _ ↦ hsq i
      _ ≤ ∑ i ∈ S ×ˢ (Finset.univ : Finset Bool), 2 * (b i.1 ^ 2 + b (-i.1) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩)
          (fun _ _ _ ↦ by positivity)
      _ = 4 * ((∑ m ∈ S, b m ^ 2) + ∑ m ∈ S, b (-m) ^ 2) := by
        simp [Finset.sum_product]
        ring_nf
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ _ := by linarith [hsum S, hsneg]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have htwo (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := Real.rpow_two z
  have hmem : Memℓp A 2 := memℓp_gen' (fun T ↦ by simpa only [h2, htwo] using hfinite T)
  let a : lp (fun _ : (ℤ × ℤ) × Bool ↦ ℝ) 2 := ⟨A, hmem⟩
  refine ⟨a, lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) ?_,
    fun i ↦ ⟨Φ i, hΦ i, rfl⟩⟩
  intro T
  rw [h2, htwo, mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [h2, htwo] using hfinite T

/-- Sampling in every window gives package S2. -/
theorem hsLocS2Interface : HsLocS2Interface :=
  hsLocS2_sample_window

end

end

end TiltedIsing.V2

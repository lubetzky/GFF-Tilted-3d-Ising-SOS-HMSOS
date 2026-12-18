-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import Mathlib.Tactic

/-! # The signed ratio change of a native reference line

The positions, chirality and cutoff are held fixed in the difference. The
line and Gram estimates both keep the size of the change in the absorbed
field ratio (the proof of Proposition 5.50 [`thm:sharp-source-flow`]).
-/

public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem norm_pow_succ_sub_pow_succ_le {z u : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hu : ‖u‖ ≤ r) (n : ℕ) :
    ‖z ^ (n + 1) - u ^ (n + 1)‖ ≤ (n + 1 : ℝ) * r ^ n * ‖z - u‖ := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1 + 1) - u ^ (n + 1 + 1) =
        z * (z ^ (n + 1) - u ^ (n + 1)) + (z - u) * u ^ (n + 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ r * ((n + 1 : ℝ) * r ^ n * ‖z - u‖) + ‖z - u‖ * r ^ (n + 1) := by gcongr
      _ = (n + 1 + 1 : ℝ) * r ^ (n + 1) * ‖z - u‖ := by rw [pow_succ]; ring
      _ = _ := by push_cast; ring

/-- The difference of two absorbed line series is bounded by the size of
one ratio change, with the same spatial majorant as for the powers. -/
private theorem norm_absorbed_sub_le_of_hasSum {z u G H : ℂ} {M B : ℝ}
    (hM : 0 ≤ M) (hB : 1 ≤ B) (hz : ‖z‖ ≤ 1 / (4 * B)) (hu : ‖u‖ ≤ 1 / (4 * B))
    {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ M * B ^ n)
    (hG : HasSum (fun n => (1 + z) * ((-z) ^ n * a n)) G)
    (hH : HasSum (fun n => (1 + u) * ((-u) ^ n * a n)) H) :
    ‖G - H‖ ≤ (2 + 3 * B) * M * ‖z - u‖ := by
  let r : ℝ := 1 / (4 * B)
  have hBpos : 0 < B := by linarith
  have hr : 0 ≤ r := by positivity
  have hrB : r * B = 1 / 4 := by dsimp [r]; field_simp
  have hr' : r ≤ 1 / 4 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hunit : ‖1 + z‖ ≤ 3 / 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith [hz.trans hr']
  have hcoef (n : ℕ) :
      ‖(1 + z) * (-z) ^ (n + 1) - (1 + u) * (-u) ^ (n + 1)‖ ≤
        ‖z - u‖ * (3 / 2 * (n + 1 : ℝ) * r ^ n + r ^ (n + 1)) := by
    rw [show (1 + z) * (-z) ^ (n + 1) - (1 + u) * (-u) ^ (n + 1) =
        (1 + z) * ((-z) ^ (n + 1) - (-u) ^ (n + 1)) + (z - u) * (-u) ^ (n + 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg]
    have hpow := norm_pow_succ_sub_pow_succ_le (z := -z) (u := -u) (r := r)
      (by simpa only [norm_neg] using (show ‖z‖ ≤ r from hz))
      (by simpa only [norm_neg] using (show ‖u‖ ≤ r from hu)) n
    rw [neg_sub_neg, norm_sub_rev u z] at hpow
    calc
      _ ≤ (3 / 2) * ((n + 1 : ℝ) * r ^ n * ‖z - u‖) + ‖z - u‖ * r ^ (n + 1) := by gcongr
      _ = _ := by ring
  have hcount (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h₁ : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ, Nat.cast_succ]
      linarith
  let v : ℕ → ℂ := fun n =>
    (1 + z) * ((-z) ^ n * a n) - (1 + u) * ((-u) ^ n * a n)
  have hv : HasSum v (G - H) := hG.sub hH
  have hv0 : ‖v 0‖ ≤ M * ‖z - u‖ := by
    have heq : v 0 = (z - u) * a 0 := by dsimp [v]; ring
    rw [heq, norm_mul]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (ha 0) (norm_nonneg (z - u))
  have htail : HasSum (fun n => v (n + 1)) ((G - H) - v 0) :=
    by simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hv
  have hmajor (n : ℕ) :
      ‖v (n + 1)‖ ≤ (3 / 2 * B + 1 / 4) * M * ‖z - u‖ * (1 / 2 : ℝ) ^ n := by
    have heq : v (n + 1) =
        ((1 + z) * (-z) ^ (n + 1) - (1 + u) * (-u) ^ (n + 1)) * a (n + 1) := by
      dsimp [v]
      ring
    rw [heq, norm_mul]
    calc
      _ ≤ (‖z - u‖ * (3 / 2 * (n + 1 : ℝ) * r ^ n + r ^ (n + 1))) *
          (M * B ^ (n + 1)) :=
        mul_le_mul (hcoef n) (ha _) (norm_nonneg _) (by positivity)
      _ = M * ‖z - u‖ * ((3 / 2 * B * (n + 1 : ℝ) + 1 / 4) * (1 / 4 : ℝ) ^ n) := by
        rw [← hrB, mul_pow, pow_succ r, pow_succ B]
        ring
      _ ≤ M * ‖z - u‖ * ((3 / 2 * B + 1 / 4) * (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have hn' : (1 / 4 : ℝ) ≤ 1 / 4 * 2 ^ n := by linarith
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hcount n) (by positivity)) hn'
      _ = _ := by rw [mul_assoc (3 / 2 * B + 1 / 4), ← mul_pow]; norm_num; ring
  have htail' := htail.norm_le_of_bounded
    (hasSum_geometric_two.mul_left ((3 / 2 * B + 1 / 4) * M * ‖z - u‖)) hmajor
  calc
    ‖G - H‖ ≤ ‖v 0‖ + ‖(G - H) - v 0‖ := by
      simpa using norm_add_le (v 0) ((G - H) - v 0)
    _ ≤ M * ‖z - u‖ + ((3 / 2 * B + 1 / 4) * M * ‖z - u‖) * 2 :=
      add_le_add hv0 htail'
    _ ≤ (2 + 3 * B) * M * ‖z - u‖ := by
      rw [show M * ‖z - u‖ + ((3 / 2 * B + 1 / 4) * M * ‖z - u‖) * 2 =
        (3 / 2 + 3 * B) * M * ‖z - u‖ by ring]
      gcongr
      norm_num

open GMT20Parameters TiltedIsing.Impl.RG

/-- An absorbed line marked at a ratio change retains all prescribed
localization moments in shell units, uniformly in the period and shell. -/
theorem positionPropagator_sub_moment_le (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ z u : ℂ, ‖z‖ ≤ r → ‖u‖ ≤ r → ∀ (k : ℕ) {L : ℝ}, 0 < L →
        ∀ (w : ℤˣ) (x : ℝ × ℝ),
          ‖P.positionPropagator c L k z w x - P.positionPropagator c L k u w x‖ *
              ((1 + circDist L x.1 / 2 ^ k) ^ p * (1 + circDist L x.2 / 2 ^ k) ^ p) ≤
            C * ‖z - u‖ / 2 ^ k := by
  obtain ⟨K, B, hK, hB, hpow⟩ := P.norm_powerPropagator_le c hc p
  have hBpos : 0 < B := by linarith
  have hr : 1 / (4 * B) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨1 / (4 * B), (2 + 3 * B) * K, by positivity, hr, by positivity, ?_⟩
  intro z u hz hu k L hL w x
  let W := (1 + circDist L x.1 / 2 ^ k) ^ p * (1 + circDist L x.2 / 2 ^ k) ^ p
  have hW : 0 ≤ W := by
    dsimp [W]
    positivity [circDist_nonneg L x.1, circDist_nonneg L x.2]
  have hz₁ : ‖z‖ < 1 := (hz.trans hr).trans_lt (by norm_num)
  have hu₁ : ‖u‖ < 1 := (hu.trans hr).trans_lt (by norm_num)
  have series (v : ℂ) (hv : ‖v‖ < 1) :
      HasSum (fun n => (1 + v) * ((-v) ^ n * (P.powerPropagator c L k n w x * (W : ℂ))))
        (P.positionPropagator c L k v w x * (W : ℂ)) := by
    simpa only [mul_assoc] using (P.hasSum_positionPropagator c L k hv w x).mul_right (W : ℂ)
  have hnorm := norm_absorbed_sub_le_of_hasSum (div_nonneg hK (by positivity : 0 ≤ (2 : ℝ)^k))
    hB hz hu (a := fun n => P.powerPropagator c L k n w x * (W : ℂ)) (fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW,
        div_mul_eq_mul_div]
      exact hpow n k L hL w x) (series z hz₁) (series u hu₁)
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW] at hnorm
  convert hnorm using 1
  ring

/-- The ratio change of the absorbed Fourier multiplier has an exact
factorization. The unmarked factor is the zero-ratio multiplier at the
same shell and momentum. -/
theorem shellMultiplier_sub_eq_ratio_mark (P : GMT20Parameters) (c : ℝ) (k : ℕ)
    {z u : ℂ} {w : ℤˣ} {q : ℝ × ℝ}
    (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1 / 2) :
    let χ := (P.irCutoff c k q : ℂ)
    P.shellMultiplier c k z w q - P.shellMultiplier c k u w q =
      ((z - u) * (1 - χ) / ((1 + z * χ) * (1 + u * χ))) *
        P.shellMultiplier c k 0 w q := by
  dsimp only
  let χ := (P.irCutoff c k q : ℂ)
  have hχ : ‖χ‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.irCutoff_mem c k q).1]
    exact (P.irCutoff_mem c k q).2
  have hden (v : ℂ) (hv : ‖v‖ ≤ 1 / 2) : 1 + v * χ ≠ 0 := by
    have hb : ‖v * χ‖ ≤ 1 / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg v) hχ).trans hv
    intro he
    have he' : v * χ = -1 := by linear_combination he
    rw [he', norm_neg, norm_one] at hb
    norm_num at hb
  have hratio : (1 + z) / (1 + z * χ) - (1 + u) / (1 + u * χ) =
      (z - u) * (1 - χ) / ((1 + z * χ) * (1 + u * χ)) := by
    field_simp [hden z hz, hden u hu, mul_comm χ z, mul_comm χ u]
    ring
  let f : ℂ := P.irShell c k q
  let d := P.dispersion w (P.chart q)
  change f * (1 + z) / (1 + z * χ) / d - f * (1 + u) / (1 + u * χ) / d =
    ((z - u) * (1 - χ) / ((1 + z * χ) * (1 + u * χ))) * (f * (1 + 0) / (1 + 0 * χ) / d)
  calc
    _ = f * ((1 + z) / (1 + z * χ) - (1 + u) / (1 + u * χ)) / d := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [hratio]; simp only [zero_mul, add_zero, mul_one, div_eq_mul_inv]; ring

/-- The absolute multiplier of the marked line pays the ratio change
before its Gram vectors are constructed. -/
theorem norm_shellMultiplier_sub_le_ratio_mark (P : GMT20Parameters) (c : ℝ) (k : ℕ)
    {z u : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1 / 2) (w : ℤˣ) (q : ℝ × ℝ) :
    ‖P.shellMultiplier c k z w q - P.shellMultiplier c k u w q‖ ≤
      (4 * ‖z - u‖) * ‖P.shellMultiplier c k 0 w q‖ := by
  let χ := (P.irCutoff c k q : ℂ)
  have hχ := P.irCutoff_mem c k q
  have hχn : ‖χ‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1]
    exact hχ.2
  have h1χ : ‖1 - χ‖ ≤ 1 := by
    change ‖((1 : ℝ) : ℂ) - ((P.irCutoff c k q : ℝ) : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [hχ.1]
  have hden (v : ℂ) (hv : ‖v‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 + v * χ‖ := by
    have hb : ‖v * χ‖ ≤ 1 / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg v) hχn).trans hv
    have h := norm_sub_norm_le (1 : ℂ) (-(v * χ))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h
    linarith
  rw [shellMultiplier_sub_eq_ratio_mark P c k hz hu, norm_mul, norm_div, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ (mul_pos (by linarith [hden z hz]) (by linarith [hden u hu]))]
  calc
    ‖z - u‖ * ‖1 - χ‖ ≤ ‖z - u‖ := mul_le_of_le_one_right (norm_nonneg _) h1χ
    _ = (4 * ‖z - u‖) * ((1 / 2) * (1 / 2)) := by ring
    _ ≤ _ := by gcongr <;> first | exact hden z hz | exact hden u hu

/-- The changed covariance has Gram vectors in the discrete momentum
space with the ratio loss in the squared norms of both vectors. -/
theorem positionPropagator_sub_gram (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (k : ℕ) {z u : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1 / 2) (w : ℤˣ) :
    ∃ A B : (ℝ × ℝ) → MeasureTheory.Lp ℂ 2
        (TiltedIsing.Impl.RG.infraredDiscreteMomentumMeasure (irModes c L) (adaptedMode L) (L ^ 2)⁻¹),
      (∀ x y, P.positionPropagator c L k z w (x - y) -
        P.positionPropagator c L k u w (x - y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 ≤ (4 * ‖z - u‖) * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k)) ∧
      (∀ y, ‖B y‖ ^ 2 ≤ (4 * ‖z - u‖) * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k)) := by
  let m := fun q => P.shellMultiplier c k z w q - P.shellMultiplier c k u w q
  obtain ⟨A, B, hAB, hA, hB⟩ := TiltedIsing.Impl.RG.infraredDiscreteGram_representation
    (irModes c L) (adaptedMode L) (L ^ 2)⁻¹ (by positivity) m
  have hK := P.sum_norm_shellMultiplier_le_scale c hc hL k
    (z := 0) (by simp) w
  have hb : (L ^ 2)⁻¹ * ∑ n ∈ irModes c L, ‖m (adaptedMode L n)‖ ≤
      (4 * ‖z - u‖) * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k) := by
    calc
      _ ≤ (L ^ 2)⁻¹ * ∑ n ∈ irModes c L,
          (4 * ‖z - u‖) * ‖P.shellMultiplier c k 0 w (adaptedMode L n)‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n _ => norm_shellMultiplier_sub_le_ratio_mark P c k hz hu w _)
          (by positivity)
      _ = (4 * ‖z - u‖) * ((L ^ 2)⁻¹ *
          ∑ n ∈ irModes c L, ‖P.shellMultiplier c k 0 w (adaptedMode L n)‖) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  refine ⟨A, B, ?_, fun x => (hA x).le.trans hb, fun y => (hB y).le.trans hb⟩
  intro x y
  rw [← hAB]
  simp only [positionPropagator, m, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- The marked line is summable on each resolving grid with all prescribed
localization moments. The grid constant precedes the ratios and shell. -/
theorem shellGridDecay_sub_moment (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ z u : ℂ, ‖z‖ ≤ r → ‖u‖ ≤ r → ∀ (k : ℕ) {L : ℝ}, 0 < L →
        ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c) → ∀ (w : ℤˣ) (j : Fin N × Fin N),
          let F (x : ℝ × ℝ) :=
            ‖P.positionPropagator c L k z w x - P.positionPropagator c L k u w x‖ *
              ((1 + circDist L x.1 / 2 ^ k) ^ p * (1 + circDist L x.2 / 2 ^ k) ^ p)
          (L / N) ^ 2 * ∑ i : Fin N × Fin N,
            (F (samplePoint L N i - samplePoint L N j) +
              F (samplePoint L N j - samplePoint L N i)) ≤ C * ‖z - u‖ * 2 ^ k := by
  obtain ⟨r, K, hr, hr', hK, hmoment⟩ := positionPropagator_sub_moment_le P hc (p + 2)
  refine ⟨r, 2 * K * (2 * (1 + Real.pi / c)) ^ 2, hr, hr', by positivity, ?_⟩
  intro z u hz hu k L hL N hN hsp w j
  dsimp only
  let F (x : ℝ × ℝ) :=
    ‖P.positionPropagator c L k z w x - P.positionPropagator c L k u w x‖ *
      ((1 + circDist L x.1 / 2 ^ k) ^ p * (1 + circDist L x.2 / 2 ^ k) ^ p)
  let L' := L / (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hL' : 0 < L' := div_pos hL h2k
  have hrow (x : ℝ × ℝ) :
      F x ≤ K * ‖z - u‖ / 2 ^ k *
        (imageRow L' (x.1 / 2 ^ k) * imageRow L' (x.2 / 2 ^ k)) := by
    let a := 1 + circDist L x.1 / (2 : ℝ) ^ k
    let b := 1 + circDist L x.2 / (2 : ℝ) ^ k
    have ha : 0 < a := by dsimp [a]; positivity [circDist_nonneg L x.1]
    have hb : 0 < b := by dsimp [b]; positivity [circDist_nonneg L x.2]
    have hweight (s : ℝ) :
        ((1 + circDist L s / (2 : ℝ) ^ k) ^ 2)⁻¹ ≤ imageRow L' (s / 2 ^ k) := by
      have h := latticeWeight_circDist_le_imageRow' hL' (s / 2 ^ k)
      rw [latticeWeight, abs_of_nonneg (circDist_nonneg _ _), circDist_div L s h2k] at h
      exact h
    calc
      F x ≤ K * ‖z - u‖ / 2 ^ k * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) := by
        rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        change ‖P.positionPropagator c L k z w x - P.positionPropagator c L k u w x‖ *
            (a ^ p * b ^ p) * (a ^ 2 * b ^ 2) ≤ _
        rw [show ∀ d : ℝ, d * (a ^ p * b ^ p) * (a ^ 2 * b ^ 2) =
            d * (a ^ (p + 2) * b ^ (p + 2)) by intro d; simp only [pow_add]; ring]
        exact hmoment z u hz hu k hL w x
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (hweight x.1) (hweight x.2) (by positivity) (imageRow_nonneg _ _)
  convert gridSum_le_of_imageRow c hc (F := F) (K := K * ‖z - u‖)
    (by positivity) k hL hN hsp hrow j using 1
  ring

/-- Dyadic alignment of the complete position-space line. At equal ratios
the two lines agree with the engineering factor one half, on the exact
doubled antiperiodic period. -/
theorem positionPropagator_succ_double_period (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (k : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    P.positionPropagator c (2 * L) (k + 1) z w ((2 : ℝ) • x) =
      (1 / 2 : ℂ) * P.positionPropagator c L k z w x := by
  rw [P.positionPropagator_scale c hc (by positivity : 0 < 2 * L),
    P.positionPropagator_scale c hc hL]
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  simp only [hpow, smul_smul]
  rw [show 2 * L / (2 * (2 : ℝ) ^ k) = L / 2 ^ k by field_simp]
  rw [show (2 * (2 : ℝ) ^ k)⁻¹ * 2 = (2 ^ k)⁻¹ by field_simp]
  push_cast
  ring

/-- Removing the period commutes with a signed change of ratio. On the
central square the image error retains the factor for the changed entry. -/
theorem positionPropagator_sub_planar_ratio_mark_le (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ z u : ℂ, ‖z‖ ≤ r → ‖u‖ ≤ r → ∀ (k : ℕ) {L : ℝ}, 0 < L →
        ∀ (w : ℤˣ) (x : ℝ × ℝ), |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
          ‖(P.positionPropagator c L k z w x - P.positionPropagator c L k u w x) -
            (shellInverseFourierInterpolation (P.shellMultiplier c k z w) x -
              shellInverseFourierInterpolation (P.shellMultiplier c k u w) x)‖ ≤
            C * ‖z - u‖ * (2 ^ k / L ^ 2) := by
  obtain ⟨K, B, hK, hB, hpower⟩ := P.norm_powerPropagator_sub_planar_le c hc
  have hBpos : 0 < B := by linarith
  have hr : 1 / (4 * B) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨1 / (4 * B), (2 + 3 * B) * K, by positivity, hr, by positivity, ?_⟩
  intro z u hz hu k L hL w x hx hy
  let a (n : ℕ) := P.powerPropagator c L k n w x -
    shellInverseFourierInterpolation (P.powerMultiplier c k n w) x
  have hseries (v : ℂ) (hv : ‖v‖ < 1) :
      HasSum (fun n => (1 + v) * ((-v) ^ n * a n))
        (P.positionPropagator c L k v w x -
          shellInverseFourierInterpolation (P.shellMultiplier c k v w) x) := by
    simpa only [a, mul_sub] using
      (P.hasSum_positionPropagator c L k hv w x).sub (P.hasSum_planarShell c hc k hv w x)
  have hmajor (n : ℕ) : ‖a n‖ ≤ (K * (2 ^ k / L ^ 2)) * B ^ n := by
    simpa only [a, mul_right_comm] using hpower n k L hL w x hx hy
  have h := norm_absorbed_sub_le_of_hasSum (by positivity : 0 ≤ K * ((2 : ℝ)^k / L^2))
    hB hz hu hmajor (hseries z ((hz.trans hr).trans_lt (by norm_num)))
    (hseries u ((hu.trans hr).trans_lt (by norm_num)))
  convert h using 1
  · congr 1
    abel
  · ring

end TiltedIsing.Impl.Reference.Packet7R1

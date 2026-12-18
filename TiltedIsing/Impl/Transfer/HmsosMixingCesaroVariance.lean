-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic

/-! # Variance estimate for a mixing Cesàro field

This is the elementary covariance-splitting estimate used by the affine interpolation argument
in the proof of Theorem 5.58 [`thm:dimer-height-gff`]. The input `c` is the covariance function of the
centered translated cell observable. The finite-pair-count hypothesis records that a bounded
number of relative displacements contributes only `O(k²)` pairs in a support box of area `O(k²)`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology

/-- A finite-support weighted covariance sum, normalized by the square area scale. -/
noncomputable def hmsosNormalizedCovarianceAverage
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (c : (ℤ × ℤ) → ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ 2)⁻¹ ^ 2 *
    ∑ x ∈ S n, ∑ y ∈ S n, w n x * w n y * c (y - x)

/-- Covariances tending to zero at large displacement make the normalized weighted covariance
sum vanish. The two counting assumptions are the finite support estimate `O(k²)` and, for each
finite set of exceptional displacements, the near-pair estimate `O(k²)`. -/
theorem hmsos_normalizedCovarianceAverage_tendsto_zero
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (c : (ℤ × ℤ) → ℝ)
    (B W C : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hcovBound : ∀ z, |c z| ≤ B)
    (hcov : Tendsto c cofinite (𝓝 0))
    (hweight : ∀ n x, x ∈ S n → |w n x| ≤ W)
    (hcard : ∀ n, ((S n).card : ℝ) ≤ C * (n + 1 : ℝ) ^ 2)
    (hnear : ∀ D : Finset (ℤ × ℤ), ∃ CD : ℝ, 0 ≤ CD ∧
      ∀ n, (((S n).product (S n)).filter
        (fun p => p.2 - p.1 ∈ D)).card ≤ CD * (n + 1 : ℝ) ^ 2) :
    Tendsto (hmsosNormalizedCovarianceAverage S w c) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (2 * W ^ 2 * C ^ 2 + 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have htail : ∀ᶠ z : ℤ × ℤ in cofinite, |c z| < δ := by
    have h := (Metric.tendsto_nhds.mp hcov) δ hδ
    simpa [dist_eq_norm, Real.norm_eq_abs] using h
  have hfinite : {z : ℤ × ℤ | ¬ |c z| < δ}.Finite := by
    exact Filter.eventually_cofinite.mp htail
  let D : Finset (ℤ × ℤ) := hfinite.toFinset
  have hD : ∀ z, z ∉ D → |c z| < δ := by
    intro z hz
    have hz' : z ∉ hfinite.toFinset := hz
    have hz'' : z ∉ {z : ℤ × ℤ | ¬ |c z| < δ} := by
      simpa [Set.Finite.mem_toFinset] using hz'
    exact lt_of_not_ge (by simpa [not_lt] using hz'')
  obtain ⟨CD, hCD, hnearD⟩ := hnear D
  let nearConst : ℝ := W ^ 2 * B * CD
  have hnearConst : 0 ≤ nearConst := by
    dsimp [nearConst]
    positivity
  let tailConst : ℝ := W ^ 2 * C ^ 2 * δ
  have htailConst : 0 ≤ tailConst := by
    dsimp [tailConst]
    positivity
  have hnearSmall : ∀ᶠ n : ℕ in atTop,
      nearConst / (n + 1 : ℝ) ^ 2 < ε / 2 := by
    have hden : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ 2) atTop atTop := by
      have hNat : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
        tendsto_add_atTop_nat 1
      have hlin : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
        have hlin' : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hNat
        convert hlin' using 1
        norm_num
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    have hlim : Tendsto (fun n : ℕ => nearConst / (n + 1 : ℝ) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hden)
    exact hlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))
  have htailSmall : tailConst < ε / 2 := by
    let q : ℝ := W ^ 2 * C ^ 2
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hfrac : q / (2 * q + 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * q + 2)]
      nlinarith
    calc
      tailConst = ε * (q / (2 * q + 2)) := by
        dsimp [tailConst, δ, q]
        ring
      _ < ε * (1 / 2) := mul_lt_mul_of_pos_left hfrac hε
      _ = ε / 2 := by ring
  filter_upwards [hnearSmall] with n hn
  have hscale_nonneg : 0 ≤ ((n + 1 : ℝ) ^ 2)⁻¹ ^ 2 := by positivity
  have hsumBound :
      |∑ x ∈ S n, ∑ y ∈ S n, w n x * w n y * c (y - x)| ≤
        nearConst * (n + 1 : ℝ) ^ 2 +
          tailConst * (n + 1 : ℝ) ^ 4 := by
    classical
    let P := (S n).product (S n)
    let q : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun p =>
      w n p.1 * w n p.2 * c (p.2 - p.1)
    have hdouble : (∑ x ∈ S n, ∑ y ∈ S n,
        w n x * w n y * c (y - x)) = ∑ p ∈ P, q p := by
      simp [P, q, Finset.sum_product]
    rw [hdouble]
    have hsplit := Finset.sum_filter_add_sum_filter_not P
      (fun p => p.2 - p.1 ∈ D) q
    rw [← hsplit]
    have hnearBound :
        |∑ p ∈ P.filter (fun p => p.2 - p.1 ∈ D), q p| ≤
          nearConst * (n + 1 : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ p ∈ P.filter (fun p => p.2 - p.1 ∈ D), |q p| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P.filter (fun p => p.2 - p.1 ∈ D), W ^ 2 * B := by
          apply Finset.sum_le_sum
          intro p hp
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
          have hwx := hweight n p.1 hx
          have hwy := hweight n p.2 hy
          calc
            |q p| = |w n p.1| * |w n p.2| * |c (p.2 - p.1)| := by
              simp [q, abs_mul, mul_assoc]
            _ ≤ W * W * B := by
              calc
                _ ≤ W * W * |c (p.2 - p.1)| := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hwx hwy (abs_nonneg _) hW) (abs_nonneg _)
                _ ≤ W * W * B :=
                  mul_le_mul_of_nonneg_left (hcovBound _) (mul_nonneg hW hW)
            _ = W ^ 2 * B := by ring
        _ = (((P.filter (fun p => p.2 - p.1 ∈ D)).card : ℝ) * (W ^ 2 * B)) := by
          simp [mul_comm]
        _ ≤ nearConst * (n + 1 : ℝ) ^ 2 := by
          have hcard' :
              ((P.filter (fun p => p.2 - p.1 ∈ D)).card : ℝ) ≤
                CD * (n + 1 : ℝ) ^ 2 := by
            simpa [P] using hnearD n
          have := mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ W ^ 2 * B)
          dsimp [nearConst]
          nlinarith
    have hfarBound :
        |∑ p ∈ P.filter (fun p => p.2 - p.1 ∉ D), q p| ≤
          tailConst * (n + 1 : ℝ) ^ 4 := by
      calc
        _ ≤ ∑ p ∈ P.filter (fun p => p.2 - p.1 ∉ D), |q p| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P.filter (fun p => p.2 - p.1 ∉ D), W ^ 2 * δ := by
          apply Finset.sum_le_sum
          intro p hp
          have hmem : p.2 - p.1 ∉ D := Finset.mem_filter.mp hp |>.2
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
          have hwx := hweight n p.1 hx
          have hwy := hweight n p.2 hy
          have hc' := hD (p.2 - p.1) hmem
          calc
            |q p| = |w n p.1| * |w n p.2| * |c (p.2 - p.1)| := by
              simp [q, abs_mul, mul_assoc]
            _ ≤ W * W * δ := by
              calc
                _ ≤ W * W * |c (p.2 - p.1)| := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hwx hwy (abs_nonneg _) hW) (abs_nonneg _)
              _ ≤ W * W * δ :=
                mul_le_mul_of_nonneg_left hc'.le (mul_nonneg hW hW)
            _ = W ^ 2 * δ := by ring
        _ = (((P.filter (fun p => p.2 - p.1 ∉ D)).card : ℝ) * (W ^ 2 * δ)) := by
          simp [mul_comm]
        _ ≤ tailConst * (n + 1 : ℝ) ^ 4 := by
          dsimp [tailConst]
          have hPcard : (P.card : ℝ) ≤ C ^ 2 * (n + 1 : ℝ) ^ 4 := by
            have hPcardNat : P.card = (S n).card * (S n).card := by simp [P]
            rw [hPcardNat, Nat.cast_mul]
            have hc := hcard n
            calc
              ((S n).card : ℝ) * (S n).card ≤
                  (C * (n + 1 : ℝ) ^ 2) * (C * (n + 1 : ℝ) ^ 2) :=
                mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
              _ = C ^ 2 * (n + 1 : ℝ) ^ 4 := by ring
          have hfilter :
              ((P.filter (fun p => p.2 - p.1 ∉ D)).card : ℝ) ≤ P.card := by
            exact_mod_cast Finset.card_filter_le P _
          calc
            ((P.filter (fun p => p.2 - p.1 ∉ D)).card : ℝ) * (W ^ 2 * δ) ≤
                (C ^ 2 * (n + 1 : ℝ) ^ 4) * (W ^ 2 * δ) :=
              mul_le_mul_of_nonneg_right (hfilter.trans hPcard) (by positivity)
            _ = W ^ 2 * C ^ 2 * δ * (n + 1 : ℝ) ^ 4 := by ring
    calc
      |(∑ p ∈ P.filter (fun p => p.2 - p.1 ∈ D), q p) +
          (∑ p ∈ P.filter (fun p => p.2 - p.1 ∉ D), q p)| ≤
          |∑ p ∈ P.filter (fun p => p.2 - p.1 ∈ D), q p| +
            |∑ p ∈ P.filter (fun p => p.2 - p.1 ∉ D), q p| := abs_add_le _ _
      _ ≤ nearConst * (n + 1 : ℝ) ^ 2 + tailConst * (n + 1 : ℝ) ^ 4 :=
        add_le_add hnearBound hfarBound
  have hmain : |hmsosNormalizedCovarianceAverage S w c n| < ε := by
    rw [hmsosNormalizedCovarianceAverage]
    rw [abs_mul, abs_of_nonneg hscale_nonneg]
    have hbound := mul_le_mul_of_nonneg_left hsumBound hscale_nonneg
    have hnpos : 0 < (n + 1 : ℝ) := by positivity
    have hnearPiece : ((n + 1 : ℝ) ^ 2)⁻¹ ^ 2 *
        (nearConst * (n + 1 : ℝ) ^ 2) = nearConst / (n + 1 : ℝ) ^ 2 := by
      field_simp
    have hfarPiece : ((n + 1 : ℝ) ^ 2)⁻¹ ^ 2 *
        (tailConst * (n + 1 : ℝ) ^ 4) = tailConst := by
      field_simp
    rw [mul_add, hnearPiece, hfarPiece] at hbound
    calc
      ((n + 1 : ℝ) ^ 2)⁻¹ ^ 2 *
          |∑ x ∈ S n, ∑ y ∈ S n, w n x * w n y * c (y - x)| ≤
        nearConst / (n + 1 : ℝ) ^ 2 + tailConst := hbound
      _ < ε / 2 + ε / 2 := add_lt_add hn htailSmall
      _ = ε := by ring
  simpa [dist_eq_norm, Real.norm_eq_abs] using hmain

/-! ### Statement

`hmsos_normalizedCovarianceAverage_tendsto_zero` is the variance-splitting conclusion from the
interpolation argument:

* The support and uniform test bound are `hcard` and `hweight`.
* The finitely many near displacements contribute `O((n+1)^{-2})`, from `hnear` and `hcovBound`.
* The far displacements contribute at most the covariance tail times a uniform squared support
  bound, from `hcov` and `hcard`.
* The limit is `L²` variance zero once the covariance identity for the random average is
  substituted. This helper states the deterministic covariance-sum limit itself; the source
  residual identification is a separate theorem.
-/

end TiltedIsing.Impl.Transfer

end

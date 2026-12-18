-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusRemainderFourier
public import TiltedIsing.Impl.RG.InfraredTorusBasisGram
import Mathlib.Tactic

/-! # Gram vectors of the actual curvature image sum

Corollary 5.35 [`cor:infrared-torus`]; the proof of Corollary 5.35 [`cor:infrared-torus`]. Fourier identification precedes the
Gram factorization, and the counting hypotheses concern direct periods.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- An actual image kernel inherits the exact discrete Fourier Gram
factorization when its lattice Fourier series equals the specified symbol.
This helper makes the analytic proof ingredient explicit. -/
theorem infraredTorusImageCovariance_gram_of_lattice_fourier
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖)) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : ℤ × ℤ, f z * Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p) :
    let point := fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
      infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
    let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
    ∃ A W : (ℤ × ℤ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure Finset.univ point v),
      (∀ x y, infraredTorusImageCovariance Γ τ f (x - y) = ⟪A x, W y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = v * ∑ χ, ‖m (point χ)‖) ∧
      (∀ y, ‖W y‖ ^ 2 = v * ∑ χ, ‖m (point χ)‖) := by
  intro point v
  obtain ⟨A, W, hi, hA, hW⟩ := infraredDiscreteGram_representation Finset.univ point v
    (by positivity) m
  refine ⟨fun x => A (x.1, x.2), fun y => W (y.1, y.2), ?_, ?_, ?_⟩
  · intro x y
    rw [infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ hτ f hf m hfourier]
    convert hi (x.1, x.2) (y.1, y.2) using 1 <;> simp [v, point, Int.cast_sub]
  · exact fun x => hA (x.1, x.2)
  · exact fun y => hW (y.1, y.2)

/-- Normalized absolute spectral mass for any symbol supported in the
radius-`2s` infrared ball. All counting and normalization estimates are
derived from the actual direct-period basis. -/
theorem infraredTorus_basis_symbol_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (B b n s cstar cap : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hn : 0 < n) (hs : 0 < s) (hc : 0 < cstar)
    (hcap : 0 ≤ cap) (hstop : cstar ≤ n * s)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x)
    (hlower : ∀ x, b * n * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (m : ℝ × ℝ → ℂ) (hm : ∀ q, ‖m q‖ ≤ cap)
    (hzero : ∀ q, 2 * s < momentumNorm q → m q = 0) :
    let point := fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
      infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
    (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ * ∑ χ, ‖m (point χ)‖ ≤
      (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * s ^ 2 * cap := by
  intro point
  let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
  let S := Finset.univ.filter (fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ => momentumNorm (point χ) ≤ 2 * s)
  have hcard := infraredTorus_actual_frequency_ball_card Γ τ hτ P.first P.second
    P.pairing_injective B n (2 * s) hB hn.le (by positivity) (P.pairing_bound B n hupper)
    S (fun χ hχ => (Finset.mem_filter.mp hχ).2)
  have hnorm := infraredTorus_normalization_of_separation Γ b n hb hn
    (P.separation b n hb.le hn.le hlower)
  have hunit : 1 ≤ cstar⁻¹ * (n * s) := by
    exact (one_le_div hc).mpr hstop |>.trans_eq (by ring)
  have hbase : B * n * (2 * s) / Real.pi + 1 ≤
      (2 * B / Real.pi + cstar⁻¹) * (n * s) := by
    calc
      _ = (2 * B / Real.pi) * (n * s) + 1 := by ring
      _ ≤ _ := by nlinarith
  have hmass : v * S.card ≤ (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * s ^ 2 := by
    calc
      _ ≤ v * ((2 * B / Real.pi + cstar⁻¹) * (n * s)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hcard.trans (pow_le_pow_left₀ (by positivity) hbase 2)) (by positivity)
      _ = (v * n ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * s ^ 2 := by ring
      _ ≤ _ := by gcongr
  have he : (∑ χ, ‖m (point χ)‖) = ∑ χ ∈ S, ‖m (point χ)‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro χ hχ hnχ
    have hlarge : 2 * s < momentumNorm (point χ) := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnχ
    rw [hzero _ hlarge, norm_zero]
  rw [he]
  calc
    _ ≤ v * ∑ _χ ∈ S, cap :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hm (point χ))) (by positivity)
    _ = v * S.card * cap := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass hcap

/-- The actual curvature image sum has squared Gram norm `O(s_j²)`,
for every unitary boundary character and actual direct-period basis. -/
theorem infraredTorus_basis_remainder_gram
    (D : InfraredShellData) (B b cstar : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (P : InfraredTorusPeriodBasis Γ) (n : ℝ), 0 < n →
      (∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x) →
      (∀ x, b * n * momentumNorm x ≤ momentumNorm (P.linear x)) →
      ∀ (η : AddChar Γ ℂ), (∀ γ, ‖η γ‖ = 1) →
      ∀ j flavor, cstar ≤ n * infraredScale D j →
      let τ := infraredTorusBoundaryExtension P η
      let point := fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
        infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
      let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
      ∃ A W : (ℤ × ℤ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure Finset.univ point v),
        (∀ x y, (∑' γ : Γ, η γ * (shellCovariance D j flavor (x - y + γ.val) -
          linearShellCovariance D j flavor (x - y + γ.val))) = ⟪A x, W y⟫_ℂ) ∧
        (∀ x, ‖A x‖ ^ 2 ≤ C * infraredScale D j ^ 2) ∧
        (∀ y, ‖W y‖ ^ 2 ≤ C * infraredScale D j ^ 2) := by
  obtain ⟨C₀, hC₀, hm⟩ := shellMultiplier_sub_linear_uniform_bound D
  let K := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2
  refine ⟨K * C₀, by dsimp [K]; positivity, ?_⟩
  intro Γ inst P n hn hupper hlower η hη j flavor hstop τ point v
  let f := fun x => shellCovariance D j flavor x - linearShellCovariance D j flavor x
  let m := fun q => shellMultiplier D j flavor q - linearShellMultiplier D j flavor q
  have hτ := infraredTorusBoundaryExtension_unitary P η
  obtain ⟨A, W, hi, hA, hW⟩ := infraredTorusImageCovariance_gram_of_lattice_fourier
    Γ τ hτ f (shellCovarianceRemainder_summable_norm D j flavor) m
    (shellCovarianceRemainder_lattice_fourier D j flavor)
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have hmass := infraredTorus_basis_symbol_mass Γ P B b n (infraredScale D j) cstar C₀
    hB hb hn hs hc hC₀.le hstop hupper hlower τ hτ m (hm j flavor) (by
      intro q hq
      have hnot : q ∉ infraredMomentumAnnulus D j := fun hmem => (not_le_of_gt hq) hmem.2
      rw [show m q = shellMultiplier D j flavor q - linearShellMultiplier D j flavor q from rfl,
        shellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hnot,
        linearShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hnot, sub_self])
  have hbound : v * ∑ χ, ‖m (point χ)‖ ≤ K * C₀ * infraredScale D j ^ 2 :=
    hmass.trans_eq (by dsimp [K]; ring)
  refine ⟨A, W, ?_, fun x => (hA x).le.trans hbound, fun y => (hW y).le.trans hbound⟩
  intro x y
  have he := hi x y
  rw [infraredTorusImageCovariance_eq_image_sum] at he
  simpa only [τ, infraredTorusBoundaryExtension_restrict P η hη] using he

end TiltedIsing.Impl.RG

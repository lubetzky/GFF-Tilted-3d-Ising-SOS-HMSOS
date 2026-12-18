-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusBoundaryExtension
public import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
public import TiltedIsing.Impl.RG.InfraredTorusImages
import Mathlib.Tactic

/-! # Torus-distance decay for the actual basis image sum

See the proof of Corollary 5.35 [`cor:infrared-torus`]. A closest lift is used in the image estimate, and
unitarity transports the bound to every other lift.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Complex coordinates give the Euclidean norm, rather than the maximum
norm of Mathlib's plain real product. -/
@[expose] def infraredEuclideanComplex (q : ℝ × ℝ) : ℂ := ⟨q.1, q.2⟩

theorem infraredEuclideanComplex_norm (q : ℝ × ℝ) :
    ‖infraredEuclideanComplex q‖ = momentumNorm q := by
  simp [infraredEuclideanComplex, momentumNorm, Complex.norm_def, Complex.normSq]
  congr 1 <;> ring

/-- The absolute covariance depends only on its quotient class. -/
theorem infraredTorusImageCovariance_norm_eq_of_same_class
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (x y : ℤ × ℤ)
    (hxy : (x : (ℤ × ℤ) ⧸ Γ) = (y : (ℤ × ℤ) ⧸ Γ)) :
    ‖infraredTorusImageCovariance Γ τ f x‖ = ‖infraredTorusImageCovariance Γ τ f y‖ := by
  let γ : Γ := ⟨x - y, QuotientAddGroup.eq_iff_sub_mem.mp hxy⟩
  have hx : x = y + γ.val := by change x = y + (x - y); abel
  rw [hx, infraredTorusImageCovariance_period, norm_mul, norm_inv, hτ, inv_one, one_mul]

/-- Uniform torus-distance image decay for any planar kernel with the
specified Euclidean bound. This helper separates the source planar
estimate from the period geometry, and proves absolute convergence. -/
theorem infraredTorus_basis_image_bound_of_decay
    (a b cstar : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ)
      (n s A : ℝ), 0 < n → 0 < s → 0 ≤ A → cstar ≤ n * s →
      (∀ u, b * n * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (η : AddChar Γ ℂ), (∀ γ, ‖η γ‖ = 1) →
      ∀ F : ℝ × ℝ → ℂ,
      (∀ u, ‖F u‖ ≤ A * Real.exp (-a * Real.sqrt (s * momentumNorm u))) →
      ∀ x : ℤ × ℤ,
        Summable (fun γ : Γ => η γ * F (((x + γ.val).1 : ℝ), ((x + γ.val).2 : ℝ))) ∧
        ‖∑' γ : Γ, η γ * F (((x + γ.val).1 : ℝ), ((x + γ.val).2 : ℝ))‖ ≤
          K * A * Real.exp (-(a / 2) * Real.sqrt
            (s * infraredTorusDistance Γ (x : (ℤ × ℤ) ⧸ Γ))) := by
  obtain ⟨K, hK, hbnd⟩ := infraredTorus_image_sum_bound (E := ℂ) a b cstar ha hb hc
  refine ⟨K, hK, ?_⟩
  intro Γ P n s A hn hs hA hstop hlower η hη F hF x
  let f := fun z : ℤ × ℤ => F (z.1, z.2)
  obtain ⟨C, hC, hseries⟩ := infrared_exp_sqrt_lattice_sum a s ha hs
  have hfull : Summable (fun z : ℤ × ℤ => ‖f z‖) :=
    ((hseries s hs le_rfl).1.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => hF (z.1, z.2))
  have hinj : Function.Injective (fun γ : Γ => x + γ.val) := by
    intro γ δ h
    exact Subtype.ext (add_left_cancel h)
  have habs : Summable (fun γ : Γ => ‖η γ * f (x + γ.val)‖) := by
    simpa only [norm_mul, hη, one_mul, Function.comp_def] using hfull.comp_injective hinj
  refine ⟨habs.of_norm, ?_⟩
  obtain ⟨y, hy, hdist⟩ := infraredTorusDistance_attained Γ (x : (ℤ × ℤ) ⧸ Γ)
  let period := fun z : ℤ × ℤ => infraredEuclideanComplex
    (((P.period z).val).1, ((P.period z).val).2)
  let yC := infraredEuclideanComplex ((y.1 : ℝ), (y.2 : ℝ))
  have hper (z : ℤ × ℤ) : b * n * momentumNorm (z.1, z.2) ≤ ‖period z‖ := by
    simpa only [period, infraredEuclideanComplex_norm, P.integral] using
      hlower ((z.1 : ℝ), (z.2 : ℝ))
  have hmin (z : ℤ × ℤ) : ‖yC‖ ≤ ‖yC + period z‖ := by
    have hγ : (((P.period z).val : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (P.period z).property
    have heq : ((y + (P.period z).val : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = (x : (ℤ × ℤ) ⧸ Γ) := by
      rw [QuotientAddGroup.mk_add, hγ, add_zero, hy]
    have hh := infraredTorusDistance_le_lift Γ (y + (P.period z).val)
    rw [heq, hdist] at hh
    convert hh using 1
    · exact infraredEuclideanComplex_norm _
    · rw [← infraredEuclideanComplex_norm]
      congr 1
      apply Complex.ext <;> simp [yC, period, infraredEuclideanComplex]
  have hFC (z : ℂ) : ‖F (z.re, z.im)‖ ≤ A * Real.exp (-a * Real.sqrt (s * ‖z‖)) := by
    have hnz : momentumNorm (z.re, z.im) = ‖z‖ := by
      simpa only [infraredEuclideanComplex, Complex.eta] using
        (infraredEuclideanComplex_norm (z.re, z.im)).symm
    simpa only [hnz] using hF (z.re, z.im)
  obtain ⟨_, hbound⟩ := hbnd period n s A hn hs hA hstop hper yC hmin
    (fun z => η (P.period z)) (fun z => F (z.re, z.im)) (fun z => hη _) hFC
  have he (z : ℤ × ℤ) : F ((yC + period z).re, (yC + period z).im) = f (y + (P.period z).val) := by
    simp [yC, period, infraredEuclideanComplex, f]
  simp_rw [he] at hbound
  have hsumeq := P.period.toEquiv.tsum_eq (fun γ : Γ => η γ * f (y + γ.val))
  change (∑' z : ℤ × ℤ, η (P.period z) * f (y + (P.period z).val)) =
    ∑' γ : Γ, η γ * f (y + γ.val) at hsumeq
  rw [hsumeq] at hbound
  rw [show ‖yC‖ = momentumNorm (y.1, y.2) from infraredEuclideanComplex_norm _, ← hdist] at hbound
  let τ := infraredTorusBoundaryExtension P η
  have hrestrict := infraredTorusBoundaryExtension_restrict P η hη
  have hnorm := infraredTorusImageCovariance_norm_eq_of_same_class Γ τ
    (infraredTorusBoundaryExtension_unitary P η) f x y hy.symm
  simp only [infraredTorusImageCovariance_eq_image_sum, τ, hrestrict] at hnorm
  change ‖∑' γ : Γ, η γ * f (x + γ.val)‖ ≤ _
  rw [hnorm]
  exact hbound

end TiltedIsing.Impl.RG

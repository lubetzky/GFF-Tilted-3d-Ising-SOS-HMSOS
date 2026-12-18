-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusBasisDecay
public import TiltedIsing.Impl.RG.InfraredCovarianceNode
import Mathlib.Tactic

/-! # Periodized spatial derivatives and weighted torus bounds

The periodized bounds of Corollary 5.35 [`cor:infrared-torus`]. Each derivative kernel is the
absolutely convergent periodization of the corresponding actual planar
Fourier interpolation derivative, with its original boundary character.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The existing local-gauge periodization is the actual period image sum
at its chosen lift. -/
theorem infraredTwistedPeriodization_eq_image_sum
    (Γ : AddSubgroup (ℤ × ℤ)) (η : Γ → ℂ) (f : ℤ × ℤ → ℂ)
    (q : (ℤ × ℤ) ⧸ Γ) :
    infraredTwistedPeriodization Γ η f q = ∑' γ : Γ,
      η γ * f (infraredTorusImageEquiv Γ (q, 0) + γ.val) := by
  unfold infraredTwistedPeriodization
  apply tsum_congr
  intro γ
  rw [infraredTorusImageEquiv_add Γ q γ]

/-- The actual planar partial derivative restricted to lattice sites,
for the full (`false`) or curvature (`true`) shell. -/
@[expose] noncomputable def infraredTorusPlanarPartial (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (a b : ℕ) (rem : Bool) (x : ℤ × ℤ) : ℂ :=
  shellMultiPartial (if rem then shellCovarianceRemainderInterpolation D j flavor
    else shellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)

/-- Source torus spatial and weighted bounds, with every partial order and
both actual kernels sharing the stated constants. -/
@[expose] def InfraredTorusSpatialEstimates (D : InfraredShellData)
    (B b cstar : ℝ) (m : ℕ) (C c : ℝ) : Prop :=
  ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (n : ℝ), 0 < n →
    (∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x) →
    (∀ x, b * n * momentumNorm x ≤ momentumNorm (P.linear x)) →
    ∀ (η : AddChar Γ ℂ), (∀ γ, ‖η γ‖ = 1) →
    ∀ a d : ℕ, a + d = m → ∀ j flavor, cstar ≤ n * infraredScale D j → ∀ rem : Bool,
      let f := infraredTorusPlanarPartial D j flavor a d rem
      (∀ q, Summable (fun γ : Γ => η γ * f (infraredTorusImageEquiv Γ (q, γ))) ∧
        ‖infraredTwistedPeriodization Γ η f q‖ ≤
          C * infraredScale D j ^ ((if rem then 2 else 1) + m) *
            Real.exp (-c * Real.sqrt (infraredScale D j * infraredTorusDistance Γ q))) ∧
      (∑ q : (ℤ × ℤ) ⧸ Γ,
        Real.exp ((c / 2) * Real.sqrt (infraredScale D j * infraredTorusDistance Γ q)) *
          ‖infraredTwistedPeriodization Γ η f q‖) ≤
        C * infraredScale D j ^ m / (if rem then 1 else infraredScale D j)

/-- All periodized spatial derivative bounds and weighted ℓ¹ bounds from
the actual planar node, uniformly in the direct-period basis and twist.
-/
theorem infraredTorus_uniform_spatial_estimates
    (D : InfraredShellData) (B b cstar : ℝ) (hb : 0 < b) (hcstar : 0 < cstar) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ InfraredTorusSpatialEstimates D B b cstar m C c := by
  obtain ⟨A, c, hA, hc, hplane⟩ := (infraredCovarianceNode D).1 m
  obtain ⟨K, hK, himage⟩ := infraredTorus_basis_image_bound_of_decay c b cstar hc hb hcstar
  refine ⟨(K + 1) * A, c / 2, by positivity, by positivity, ?_⟩
  intro Γ inst P n hn hupper hlower η hη a d had j flavor hstop rem
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hp := hplane a d had j flavor
  have hraw (rem : Bool) :
      Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (s * momentumNorm (x.1, x.2))) * ‖infraredTorusPlanarPartial D j flavor a d rem x‖) ∧
      infraredWeightedL1 s c (infraredTorusPlanarPartial D j flavor a d rem) ≤
        A * s ^ m / (if rem then 1 else s) := by
    cases rem
    · exact ⟨hp.2.1, hp.2.2.1⟩
    · constructor
      · exact hp.2.2.2.1
      · change infraredWeightedL1 s c
          (fun x : ℤ × ℤ => shellMultiPartial (shellCovarianceRemainderInterpolation D j flavor)
            (a, d) (x.1, x.2)) ≤ A * s ^ m / 1
        simpa only [div_one] using hp.2.2.2.2
  have hbound (rem : Bool) (u : ℝ × ℝ) :
      ‖shellMultiPartial (if rem then shellCovarianceRemainderInterpolation D j flavor
        else shellCovarianceInterpolation D j flavor) (a, d) u‖ ≤
        (A * s ^ ((if rem then 2 else 1) + m)) *
          Real.exp (-c * Real.sqrt (s * momentumNorm u)) := by
    cases rem
    · exact (hp.1 u).1
    · exact (hp.1 u).2
  have habs : Summable (fun x => ‖infraredTorusPlanarPartial D j flavor a d rem x‖) := by
    apply (hraw rem).1.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  constructor
  · intro q
    have hr := infraredTorusImageEquiv_quotient Γ q 0
    have hh := himage Γ P n s (A * s ^ ((if rem then 2 else 1) + m)) hn hs
      (by positivity) hstop hlower η hη _ (hbound rem) (infraredTorusImageEquiv Γ (q, 0))
    rw [hr] at hh
    refine ⟨infraredTwistedPeriodization_summable Γ η hη _ habs q, ?_⟩
    rw [infraredTwistedPeriodization_eq_image_sum]
    have hKA : K * A ≤ (K + 1) * A := by nlinarith
    apply hh.2.trans
    change K * (A * s ^ ((if rem then 2 else 1) + m)) *
      Real.exp (-(c / 2) * Real.sqrt (s * infraredTorusDistance Γ q)) ≤
      ((K + 1) * A) * s ^ ((if rem then 2 else 1) + m) *
        Real.exp (-(c / 2) * Real.sqrt (s * infraredTorusDistance Γ q))
    calc
      _ = (K * A) * s ^ ((if rem then 2 else 1) + m) *
        Real.exp (-(c / 2) * Real.sqrt (s * infraredTorusDistance Γ q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKA (by positivity)) (Real.exp_pos _).le
  · have hw := infraredTwistedPeriodization_distance_weighted_l1_le Γ η hη s c hs.le hc.le
      (infraredTorusPlanarPartial D j flavor a d rem) (hraw rem).1
    apply le_trans _ (hw.trans ((hraw rem).2.trans ?_))
    · apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hnq := Real.sqrt_nonneg (s * infraredTorusDistance Γ q)
      nlinarith
    · apply div_le_div_of_nonneg_right _ (by split_ifs <;> positivity)
      gcongr
      nlinarith

end TiltedIsing.Impl.RG

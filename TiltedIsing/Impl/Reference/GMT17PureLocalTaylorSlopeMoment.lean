-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTransport
import TiltedIsing.Impl.RG.ShortMemorySpatialMoments
import Mathlib.Tactic

/-! # Diameter reserve for the anchored quadratic slope

The displacement in the affine Taylor term is compensated by the
engineering factor of the additional derivative. This bound is
uniform in the scale and the size of the torus.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The first Taylor moment, in shell-scale units, spends only the
specified positive part of the input diameter reserve. -/
theorem norm_taylorTrimSlopeDisplacement_le_of_mem {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 0 < L → ∀ {N k : ℕ}
      (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N),
      a.point ∈ S → b.point ∈ S →
      ‖nearestTaylorDisplacement L (a.displacement L b)‖ / (2 : ℝ)^k ≤
        C * Real.exp (κ * Real.sqrt (Metric.diam
          (↑(S.image (scaleTorusPoint L N k)) :
            Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C, hC, hCbound⟩ := shortMemory_polynomial_le_stretched_exp κ hκ
  refine ⟨C, hC, ?_⟩
  intro L hL N k S a b ha hb
  let F := scaleTorusPoint L N k
  let D := Metric.diam (↑(S.image F) : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))
  have hd : ‖nearestTaylorDisplacement L (a.displacement L b)‖ / (2 : ℝ)^k =
      dist (F a.point) (F b.point) := by
    rw [dist_scaleTorusPoint_eq_div hL, dist_taylorTorusPoint hL,
      norm_nearestTaylorDisplacement hL]
    rfl
  have hD : dist (F a.point) (F b.point) ≤ D :=
    Metric.dist_le_diam_of_mem (S.image F).finite_toSet.isBounded
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem F ha))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem F hb))
  rw [hd]
  have hD₀ : 0 ≤ D := Metric.diam_nonneg
  exact hD.trans ((by nlinarith : D ≤ (1+D)^2).trans (hCbound D hD₀))

/-- An anchored slope term spends the first displacement moment.
A uniform bound for the coordinate probes therefore gives a bound
for its linear readout using only the spare diameter weight. -/
theorem norm_taylorTrimSlopeField_readout_le_of_coordinates {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 0 < L → ∀ {N k : ℕ}
      (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N),
      a.point ∈ S → b.point ∈ S →
      ∀ (p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ) {B : ℝ}, 0 ≤ B →
      ‖p (a.field * taylorJetGenerator N b.plus ((a.point, b.site.1.2), (1,0)))‖ ≤ B →
      ‖p (a.field * taylorJetGenerator N b.plus ((a.point, b.site.1.2), (0,1)))‖ ≤ B →
      ‖p (a.field * taylorTrimSlopeField L a b)‖ / (2 : ℝ)^k ≤
        (C * B) * Real.exp (κ * Real.sqrt (Metric.diam
          (↑(S.image (scaleTorusPoint L N k)) :
            Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨K, hK, hmoment⟩ := norm_taylorTrimSlopeDisplacement_le_of_mem hκ
  refine ⟨2*K, by positivity, ?_⟩
  intro L hL N k S a b ha hb p B hB hx hy
  let d := nearestTaylorDisplacement L (a.displacement L b)
  let X := p (a.field * taylorJetGenerator N b.plus ((a.point, b.site.1.2), (1,0)))
  let Y := p (a.field * taylorJetGenerator N b.plus ((a.point, b.site.1.2), (0,1)))
  have hsign : ‖a.liftSign L b‖ = 1 := by
    unfold TaylorTrimLeg.liftSign
    exact norm_imageSign _
  have hi : ‖if b.plus then Complex.I else -Complex.I‖ = 1 := by
    cases b.plus <;> simp
  have hform : p (a.field * taylorTrimSlopeField L a b) =
      (a.liftSign L b * (if b.plus then Complex.I else -Complex.I)) *
        ((d.1 : ℂ)*X + (d.2 : ℂ)*Y) := by
    simp only [taylorTrimSlopeField, directionalJetOne, mul_smul_comm, mul_add, map_smul,
      map_add, smul_eq_mul, d, X, Y]
    ring
  have hp : ‖p (a.field * taylorTrimSlopeField L a b)‖ ≤ 2 * B * ‖d‖ := by
    rw [hform, norm_mul, norm_mul, hsign, hi, one_mul, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    rw [Prod.norm_def] at *
    have h₁ := mul_le_mul (le_max_left ‖d.1‖ ‖d.2‖) hx (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul (le_max_right ‖d.1‖ ‖d.2‖) hy (norm_nonneg _) (by positivity)
    nlinarith only [h₁,h₂]
  calc
    _ ≤ 2 * B * (‖d‖ / (2 : ℝ)^k) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hp (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hmoment hL S a b ha hb) (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT20Parameters

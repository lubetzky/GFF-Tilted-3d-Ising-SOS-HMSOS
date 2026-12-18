-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureTaylor

import TiltedIsing.Impl.Sector.FreeCentralSectorTiltLiquid
import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform change of the winding center under the period-dual tilt -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Matrix TiltedIsing.Impl.Lozenge
open scoped ContDiff

noncomputable section

/-- The matched logarithmic weights depend continuously on the density. -/
theorem freeSectorLogWeights_continuous : Continuous freeSectorLogWeights :=
  ((Transfer.continuous_freeWeights 1).log (fun ρ => (Transfer.freeWeights_positive ρ 1).ne')).prodMk
    ((Transfer.continuous_freeWeights 2).log (fun ρ => (Transfer.freeWeights_positive ρ 2).ne'))

private theorem logWeights_mem (ρ : OpenDensitySimplex) :
    freeSectorLogWeights ρ ∈ freeSectorLogWeightLiquidDomain := by
  have h₁ := Transfer.freeWeights_positive ρ 1
  have h₂ := Transfer.freeWeights_positive ρ 2
  change (Real.exp (Real.log (freeWeights ρ 1)), Real.exp (Real.log (freeWeights ρ 2))) ∈
    freeSectorLiquidPairDomain
  rw [Real.exp_log h₁, Real.exp_log h₂]
  obtain ⟨ha, hb, hc⟩ := freeSectorWeights_triangle ρ
  exact ⟨h₁, h₂, ha, hb, hc⟩

/-- The gradient linearization has a remainder bounded by any prescribed
multiple of the increment, uniformly on each compact set of matched
logarithmic weights for sufficiently small increments. -/
theorem freeSectorLogWeightGradient_uniform_linearization
    (K : Set OpenDensitySimplex) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ K, ∀ v : ℝ × ℝ, ‖v‖ ≤ δ →
      let s := freeSectorLogWeights ρ
      ‖freeSectorLogWeightGradient (s + v) - freeSectorLogWeightGradient s -
        fderiv ℝ freeSectorLogWeightGradient s v‖ ≤ ε * ‖v‖ := by
  let G := freeSectorLogWeightGradient
  let D := fderiv ℝ G
  let S := freeSectorLogWeights '' K
  let U := freeSectorLogWeightLiquidDomain
  have hS : IsCompact S := hK.image freeSectorLogWeights_continuous
  have hSU : S ⊆ U := by
    rintro _ ⟨ρ, _, rfl⟩
    exact logWeights_mem ρ
  obtain ⟨r, hr, hΩU⟩ := hS.exists_cthickening_subset_open
    isOpen_freeSectorLogWeightLiquidDomain hSU
  let Ω := Metric.cthickening r S
  have hΩ : IsCompact Ω := hS.cthickening
  have hG : ContDiffOn ℝ 1 G U := fun z hz =>
    (freeSectorLogWeightGradient_contDiffAt z hz).contDiffWithinAt
  have hD : ContinuousOn D U :=
    hG.continuousOn_fderiv_of_isOpen isOpen_freeSectorLogWeightLiquidDomain le_rfl
  obtain ⟨d, hd, hcont⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hΩ.uniformContinuousOn_of_continuous (hD.mono hΩU)) ε hε
  refine ⟨min d r, lt_min hd hr, fun ρ hρ v hv => ?_⟩
  let s := freeSectorLogWeights ρ
  let B := Metric.closedBall s (min d r)
  have hsS : s ∈ S := ⟨ρ, hρ, rfl⟩
  have hBΩ : B ⊆ Ω := by
    intro z hz
    apply Metric.mem_cthickening_of_dist_le _ s _ _ hsS
    exact (Metric.mem_closedBall.mp hz).trans (min_le_right _ _)
  have hs : s ∈ B := Metric.mem_closedBall_self (le_min hd.le hr.le)
  have hsv : s + v ∈ B := by
    apply Metric.mem_closedBall.mpr
    rwa [dist_eq_norm, add_sub_cancel_left]
  have hdiff (z : ℝ × ℝ) (hz : z ∈ B) :
      HasFDerivWithinAt (fun z => G z - D s (z - s)) (D z - D s) B z := by
    have hGa := freeSectorLogWeightGradient_contDiffAt z (hΩU (hBΩ hz)) (n := 1)
    have hGz := hGa.differentiableAt one_ne_zero
    exact (hGz.hasFDerivAt.sub (((D s).hasFDerivAt).comp z
      ((hasFDerivAt_id z).sub_const s))).hasFDerivWithinAt
  have hnorm (z : ℝ × ℝ) (hz : z ∈ B) : ‖D z - D s‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact hcont z (hBΩ hz) s (hBΩ hs)
      ((Metric.mem_closedBall.mp hz).trans (min_le_left _ _))
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hnorm
    (convex_closedBall s (min d r)) hs hsv
  simpa only [G, D, add_sub_cancel_left, sub_self, map_zero, sub_zero, sub_right_comm] using hmv

/-- The linear displacement of the discrete Gaussian center that
completes the square for a winding tilt. -/
def freeSectorGaussianTiltCenter (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) : ℝ × ℝ :=
  let v := freeSectorGaussianScale T ρ *ᵥ ![t.1, t.2]
  (v 0 / Real.pi, v 1 / Real.pi)

private def reflectedCenterMap (T : RGTorusShape) (v : ℝ × ℝ) : ℝ × ℝ :=
  torusCutCoordinates T.basis (freeSectorVolume T * v.1, -(freeSectorVolume T * v.2))

private theorem reflectedCenterMap_sub (T : RGTorusShape) (u v : ℝ × ℝ) :
    reflectedCenterMap T (u - v) = reflectedCenterMap T u - reflectedCenterMap T v := by
  apply Prod.ext <;> simp [reflectedCenterMap, torusCutCoordinates] <;> ring

/-- The bounded period shape controls the volume by a constant times the squared scale. -/
theorem freeSectorVolume_le_shape_bound (T : RGTorusShape) (H : ℝ) (hT : rgTorusShapeNorm T ≤ H) :
    freeSectorVolume T ≤ 2 * (H * (T.scale : ℝ)) ^ 2 := by
  let n := (T.scale : ℝ)
  let B := T.basis
  have hn : 0 < n := by dsimp [n]; positivity
  let F := rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n) ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hF : F ≤ H := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hT
  obtain ⟨ha, hb, hc, hd⟩ := abs_le_rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n)
    ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hentry (x : ℝ) (hx : |x / n| ≤ F) : |x| ≤ H * n := by
    rw [abs_div, abs_of_pos hn] at hx
    exact (div_le_iff₀ hn).mp (hx.trans hF)
  have hnonneg := (abs_nonneg _).trans (hentry B.a ha)
  rw [freeSectorVolume_eq_abs_det]
  change |(B.a : ℝ) * B.d - (B.b : ℝ) * B.c| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, pow_two]
  exact add_le_add
    (mul_le_mul (hentry _ ha) (hentry _ hd) (abs_nonneg _) hnonneg)
    (mul_le_mul (hentry _ hb) (hentry _ hc) (abs_nonneg _) hnonneg)

private theorem reflectedCenterMap_norm_le (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hT : rgTorusShapeNorm T ≤ H) (v : ℝ × ℝ) :
    ‖reflectedCenterMap T v‖ ≤ (4 * H ^ 3 * (T.scale : ℝ)) * ‖v‖ := by
  let n := (T.scale : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := torusCut_inverse_bounds T H hT
  have hV : 0 ≤ freeSectorVolume T := by rw [freeSectorVolume_eq_abs_det]; positivity
  have hVm := freeSectorVolume_le_shape_bound T H hT
  have hv₁ : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hv₂ : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have h (a b : ℝ) (ha : |a| ≤ H / n) (hb : |b| ≤ H / n) :
      |a * (freeSectorVolume T * v.1) + b * -(freeSectorVolume T * v.2)| ≤
        (4 * H ^ 3 * n) * ‖v‖ := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_of_nonneg hV]
    calc
      _ ≤ (H / n) * ((2 * (H * n) ^ 2) * ‖v‖) +
          (H / n) * ((2 * (H * n) ^ 2) * ‖v‖) :=
        add_le_add
          (mul_le_mul ha (mul_le_mul hVm hv₁ (abs_nonneg _) (by positivity)) (by positivity)
            (by positivity))
          (mul_le_mul hb (mul_le_mul hVm hv₂ (abs_nonneg _) (by positivity)) (by positivity)
            (by positivity))
      _ = _ := by field_simp [hn.ne']; ring
  exact norm_prod_le_iff.mpr
    ⟨by simpa [reflectedCenterMap, torusCutCoordinates] using h _ _ h₁₁ h₁₂,
      by simpa [reflectedCenterMap, torusCutCoordinates] using h _ _ h₂₁ h₂₂⟩

private theorem gradient_fderiv_eq (ρ : OpenDensitySimplex) (v : ℝ × ℝ) :
    let H := freeSectorNodeHessian ρ
    fderiv ℝ freeSectorLogWeightGradient (freeSectorLogWeights ρ) v =
      ((H 0 0 * v.1 - H 0 1 * v.2) / (Real.pi * Real.sqrt H.det),
        (H 1 1 * v.2 - H 1 0 * v.1) / (Real.pi * Real.sqrt H.det)) := by
  let G := freeSectorLogWeightGradient
  let s := freeSectorLogWeights ρ
  have h₁ : Real.exp s.1 = freeWeights ρ 1 := Real.exp_log (Transfer.freeWeights_positive ρ 1)
  have h₂ : Real.exp s.2 = freeWeights ρ 2 := Real.exp_log (Transfer.freeWeights_positive ρ 2)
  have hGr := freeSectorLogWeightGradient_contDiffAt s (logWeights_mem ρ) (n := 1)
  have hG := hGr.differentiableAt one_ne_zero
  have ht : HasDerivAt (fun u : ℝ => s + u • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add s
  have hD : HasFDerivAt G (fderiv ℝ G s) (s + (0 : ℝ) • v) := by simpa using hG.hasFDerivAt
  have hcomp : HasDerivAt (fun u : ℝ => G (s + u • v)) (fderiv ℝ G s v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (l := G) (l' := fderiv ℝ G s)
      (f := fun u : ℝ => s + u • v) hD ht
  exact hcomp.deriv.symm.trans (freeSectorLogWeightGradient_hasDerivAt ρ s v h₁ h₂).deriv

private theorem reflectedCenterMap_logWeightDerivative (T : RGTorusShape)
    (ρ : OpenDensitySimplex) (t : ℝ × ℝ) :
    let v := (freeSectorLogWeightTilt T t 1, freeSectorLogWeightTilt T t 2)
    reflectedCenterMap T (fderiv ℝ freeSectorLogWeightGradient (freeSectorLogWeights ρ) v) =
      freeSectorGaussianTiltCenter T ρ t := by
  dsimp only
  rw [gradient_fderiv_eq]
  apply Prod.ext <;>
    simp [reflectedCenterMap, torusCutCoordinates, freeSectorGaussianTiltCenter,
      freeSectorLogWeightTilt, freeSectorGaussianScale, Matrix.mulVec, Matrix.vecMul,
      Matrix.mul_apply, dotProduct, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Under an actual period-dual tilt,
the change in winding center is uniformly approximated by the Gaussian
tilt displacement. The error tolerance and compact set determine a
common size threshold for bounded shapes and unit-ball tilts. -/
theorem freeSectorTiltedCenter_approx (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ t : ℝ × ℝ, ‖t‖ ≤ 1 → ∀ ρ' : OpenDensitySimplex,
        freeWeights ρ' = freeSectorTiltedWeights T ρ t →
        ‖freeSectorCenter T ρ' - freeSectorCenter T ρ - freeSectorGaussianTiltCenter T ρ t‖ ≤ ε := by
  let A := max H 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  let η := ε / (8 * A ^ 4)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hG⟩ := freeSectorLogWeightGradient_uniform_linearization K hK hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * A / δ)
  refine ⟨N₀, fun T hN hT ρ hρ t ht ρ' hw => ?_⟩
  let n := (T.scale : ℝ)
  let s := freeSectorLogWeights ρ
  let v := (freeSectorLogWeightTilt T t 1, freeSectorLogWeightTilt T t 2)
  have hn : 0 < n := by dsimp [n]; positivity
  have hT' := hT.trans (le_max_left H 1)
  have hv : ‖v‖ ≤ 2 * (A / n) := by
    apply norm_prod_le_iff.mpr
    have h (i : Fin 3) : ‖freeSectorLogWeightTilt T t i‖ ≤ 2 * (A / n) := by
      rw [Real.norm_eq_abs]
      exact (freeSectorLogWeightTilt_abs_le T A hT' t i).trans
        (mul_le_of_le_one_right (by positivity) ht)
    exact ⟨h 1, h 2⟩
  have hvδ : ‖v‖ ≤ δ := by
    apply hv.trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).2
    have he : 2 * A < n * δ := (div_lt_iff₀ hδ).1 (hN₀.trans_le (Nat.cast_le.mpr hN))
    simpa only [mul_comm δ n] using he.le
  have hwt (i : Fin 3) :
      freeWeights ρ' i = freeWeights ρ i * Real.exp (freeSectorLogWeightTilt T t i) :=
    congrFun hw i
  have hρexp (i : Fin 3) : Real.exp (Real.log (freeWeights ρ i)) = freeWeights ρ i :=
    Real.exp_log (Transfer.freeWeights_positive ρ i)
  have hG₀ : freeSectorLogWeightGradient s = (ρ.1 1, ρ.1 2) :=
    freeSectorLogWeightGradient_eq ρ s (hρexp 1) (hρexp 2)
  have hG₁ : freeSectorLogWeightGradient (s + v) = (ρ'.1 1, ρ'.1 2) := by
    apply freeSectorLogWeightGradient_eq
    · change Real.exp (Real.log (freeWeights ρ 1) + freeSectorLogWeightTilt T t 1) = _
      rw [Real.exp_add, hρexp, hwt]
    · change Real.exp (Real.log (freeWeights ρ 2) + freeSectorLogWeightTilt T t 2) = _
      rw [Real.exp_add, hρexp, hwt]
  have hC₀ : reflectedCenterMap T (freeSectorLogWeightGradient s) = freeSectorCenter T ρ := by
    rw [hG₀]
    rfl
  have hC₁ : reflectedCenterMap T (freeSectorLogWeightGradient (s + v)) = freeSectorCenter T ρ' := by
    rw [hG₁]
    rfl
  let e := freeSectorLogWeightGradient (s + v) - freeSectorLogWeightGradient s -
    fderiv ℝ freeSectorLogWeightGradient s v
  have he : ‖e‖ ≤ η * ‖v‖ := hG ρ hρ v hvδ
  have hmap : reflectedCenterMap T e =
      freeSectorCenter T ρ' - freeSectorCenter T ρ - freeSectorGaussianTiltCenter T ρ t := by
    dsimp only [e]
    rw [reflectedCenterMap_sub, reflectedCenterMap_sub, hC₁, hC₀]
    rw [reflectedCenterMap_logWeightDerivative T ρ t]
  rw [← hmap]
  calc
    _ ≤ (4 * A ^ 3 * n) * ‖e‖ := reflectedCenterMap_norm_le T A hA hT' e
    _ ≤ (4 * A ^ 3 * n) * (η * (2 * (A / n))) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hv hη.le)) (by positivity)
    _ = ε := by dsimp [η]; field_simp [hn.ne', hA.ne']; ring

end

end TiltedIsing.Impl.RG

end

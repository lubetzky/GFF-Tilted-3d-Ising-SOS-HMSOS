-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsEndpointTail
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedInputMass

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Exhaustion of the joined spatial endpoint norm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal Topology
open Filter

private theorem sqrt_scaled_diameter_le_joined {n : ℕ} (s : ℝ) (hs : 0 < s)
    (x : Fin n → ℤ × ℤ) :
    Real.sqrt (s * jetPositionDiameter x) ≤ wickSpatialLength (wickSpatialSites s x) := by
  apply (Real.sqrt_le_sqrt _).trans (sqrt_diam_le_wickSpatialLength _)
  rw [← le_div_iff₀' hs]
  let A := wickSpatialSites s x
  let d : NNReal := ⟨Metric.diam (A : Set (ℝ × ℝ)) / s, by positivity⟩
  change (jetPositionDiameter x : ℝ) ≤ (d : ℝ)
  apply NNReal.coe_le_coe.mpr
  unfold jetPositionDiameter
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  apply NNReal.coe_le_coe.mp
  change ‖rgIntegerDisplacement (x i - x j)‖ ≤ Metric.diam (A : Set (ℝ × ℝ)) / s
  rw [le_div_iff₀' hs]
  have he : s * ‖rgIntegerDisplacement (x i - x j)‖ =
      dist (s • rgIntegerDisplacement (x i)) (s • rgIntegerDisplacement (x j)) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le,
      jetIntegerDisplacement_sub]
  rw [he]
  exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The actual degree and range mask commutes with the joined weighting. -/
theorem wickJoinedReweight_truncationTail {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (N : ℕ) :
    wickJoinedReweight (K.truncationTail N) κ s =
      (wickJoinedReweight K κ s).truncationTail N := by
  apply JetKernel.ext_value
  funext n a x
  simp only [wickJoinedReweight, JetKernel.truncationTail]
  split_ifs <;> simp

/-- With the endpoint reweighted at the wider spatial rate, its narrower
diameter norm still bounds the physical kernel in the narrower joined
norm. This uses that each joined tree pays the full diameter. -/
theorem wickJoinedNormAt_le_reweight_normAt_of_reserve {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {κ κWide b s : ℝ} (hκ : κ ≤ κWide) (hs : 0 < s) :
    wickJoinedNormAt K κ b s ≤ (wickJoinedReweight K κWide s).normAt κ b s := by
  rw [← wickJoinedReweight_normAt K κ b s hs.le]
  rw [JetKernel.normAt_eq_coefficientMass, JetKernel.normAt_eq_coefficientMass]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hweight :
      Real.exp (κ * wickSpatialLength (wickSpatialSites s i.2.2.val)) /
          jetPositionWeight κ s i.2.2.val ≤
        Real.exp (κWide * wickSpatialLength (wickSpatialSites s i.2.2.val)) /
          jetPositionWeight κWide s i.2.2.val := by
    unfold jetPositionWeight
    rw [← Real.exp_sub, ← Real.exp_sub, ← mul_sub, ← mul_sub]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ
      (sub_nonneg.mpr (sqrt_scaled_diameter_le_joined s hs i.2.2.val)))
  have hnorm (η : ℝ) :
      ‖Real.exp (η * wickSpatialLength (wickSpatialSites s i.2.2.val)) /
          jetPositionWeight η s i.2.2.val‖ =
        Real.exp (η * wickSpatialLength (wickSpatialSites s i.2.2.val)) /
          jetPositionWeight η s i.2.2.val :=
    Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  simp only [JetKernel.coefficientNormMass, wickJoinedReweight, norm_mul, Complex.norm_real, hnorm]
  gcongr
  exact mul_nonneg (pow_nonneg hs.le _) (Real.exp_nonneg _)

/-- The endpoint reserve gives uniform exhaustion in the joined norm on
the genuine physical kernel used by the ordinary and marked estimates. -/
theorem eventually_truncationTail_wickJoinedNormAt_lt_of_reserve
    {p : Fin 2 → ℝ × ℝ} {κ κWide b bWide s B ε : ℝ}
    (hκ : κ < κWide) (hb : 0 ≤ b) (hbWide : b < bWide) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : JetKernel p, wickJoinedNormAt K κWide bWide s ≤ ENNReal.ofReal B →
      wickJoinedNormAt (K.truncationTail N) κ b s < ENNReal.ofReal ε := by
  filter_upwards [JetKernel.eventually_truncationTail_normAt_lt_of_reserve
    (p := p) (B := B) hκ hb hbWide hs hε] with N hN
  intro K hK
  refine (wickJoinedNormAt_le_reweight_normAt_of_reserve (K.truncationTail N) hκ.le hs).trans_lt ?_
  rw [wickJoinedReweight_truncationTail]
  exact hN (wickJoinedReweight K κWide s) (by
    rwa [wickJoinedReweight_normAt K κWide bWide s hs.le])

end TiltedIsing.Impl.RG.Packet3

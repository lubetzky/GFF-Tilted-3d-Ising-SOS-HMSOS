-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopResidualWinding
import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellAlgebra

/-! # Residual winding in the single native shell -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem singleShell_unitPlaneBand (h : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopPlaneBand ⟨1, by norm_num⟩ h (h+1) ω x =
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((h+1 : ℕ) : ℤ) ω) (-x) := by
  have hz : nativeUVC3TopShellPropagator ⟨1, by norm_num⟩ (h+1) ω = 0 := by
    funext q
    simp [nativeUVC3TopShellPropagator]
  unfold nativeUVC3TopPlaneBand
  rw [show h+1-h = 1 by omega, Finset.sum_range_one, Nat.sub_zero, hz]
  simp [shellInverseFourierInterpolation]

private theorem singleShell_unitSpatialBand (L : ℝ) (hL : 0 < L) (h M : ℕ)
    (hM : h+1 ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBand L hL ⟨1, by norm_num⟩ h (h+1) ω x =
      nativeUVC3SpatialBandOn L hL h ((h+1 : ℕ) : ℤ) M ω x := by
  rw [nativeUVC3TopSpatialBand_one L hL h (h+1) (by omega),
    ← nativeUVC3SpatialBandOn_eq_spatialBand]
  exact nativeUVC3SpatialBandOn_eq_of_ambient_le L hL h (h+1 : ℕ) (h+1) M
    (by omega) le_rfl hM ω x

/-- The residual determinant in the common-carrier native shell differs from
its planar value by one nonzero-image gain on the short-displacement region.
Both absolute bounds hold on all displacements. -/
theorem nativeUVC3SingleShellResidualIntegral_sub_plane_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (h M : ℕ), h+1 ≤ M →
      ∀ {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
        (S : Finset (ForestPair V)) (b w : Fin q → V) (hS : S ∈ wickSpanningTrees)
        (H : ContractionHistory q S.toList.length)
        (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ),
      let T := nativeUVC3OccurrenceCovarianceOn L hL h ((h+1 : ℕ) : ℤ) M χ ψ x y
      let P := referenceUV_bandOccurrenceCovariance (fun ω u =>
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((h+1 : ℕ) : ℤ) ω) (-u)) χ ψ x y
      let J (D : Matrix (Fin q) (Fin q) ℂ) := ∫ a in
        Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), (wickResidualMatrix S b w D a H).det
      let Γ := 2700 * (2 : ℝ)^(h+1)
      let m := q-S.toList.length
      ‖J T‖ ≤ Γ^m ∧ ‖J P‖ ≤ Γ^m ∧
        ((∀ i k, ‖x (contractionResidualBlack H i) - y (contractionResidualWhite H k)‖ ≤ L/4) →
          ‖J P - J T‖ ≤ Γ^m * ((m : ℝ)^2 * (C * Real.exp (-c * √L) / Γ))) := by
  obtain ⟨C, c, hC, hc, H⟩ := nativeUVC3TopResidualIntegral_sub_plane_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro L hL hside h M hM V _ _ q S b w hS hist χ ψ x y T P J Γ m
  have hTor : referenceUV_bandOccurrenceCovariance
      (nativeUVC3TopSpatialBand L hL ⟨1, by norm_num⟩ h (h+1)) χ ψ x y = T := by
    ext i k
    simp only [T, referenceUV_bandOccurrenceCovariance, nativeUVC3OccurrenceCovarianceOn,
      Matrix.of_apply, singleShell_unitSpatialBand L hL h M hM]
  have hPlane : referenceUV_bandOccurrenceCovariance
      (nativeUVC3TopPlaneBand ⟨1, by norm_num⟩ h (h+1)) χ ψ x y = P := by
    ext i k
    simp only [P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply, singleShell_unitPlaneBand]
  have hGram :
      (∑ j : Fin (h+1-h), 1000 * (2 : ℝ)^(h+1-j.val)) + 1700 * (2 : ℝ)^(h+1) = Γ := by
    rw [show h+1-h = 1 by omega]
    simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, Γ]
    ring
  have hs := H L hL hside ⟨1, by norm_num⟩ h (h+1) (Nat.le_succ h)
    S b w hS hist χ ψ x y
  dsimp only at hs
  rwa [hTor, hPlane, hGram] at hs

/-- At fixed positions and cutoff, the unfolded residual determinant
tends to the residual determinant of the planar native shell. -/
theorem nativeUVC3SingleShellResidualIntegral_tendsto_plane
    (h M : ℕ) (hM : h+1 ≤ M)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    let T (L : {s : ℝ // 1 ≤ s}) := nativeUVC3OccurrenceCovarianceOn L.val
      (zero_lt_one.trans_le L.property) h ((h+1 : ℕ) : ℤ) M χ ψ x y
    let P := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((h+1 : ℕ) : ℤ) ω) (-u)) χ ψ x y
    let J (D : Matrix (Fin q) (Fin q) ℂ) := ∫ a in
      Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), (wickResidualMatrix S b w D a H).det
    Tendsto (fun L => J (T L)) atTop (𝓝 (J P)) := by
  intro T P J
  obtain ⟨C, c, hC, hc, E⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le
  let Side := {s : ℝ // 1 ≤ s}
  have hs : Tendsto (fun L : Side => L.val) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (⟨max 1 b, le_max_left _ _⟩ : Side)] with L hL
    exact (le_max_right _ _).trans hL
  have hlocal : ∀ᶠ L : Side in atTop, ∀ i k,
      ‖x (contractionResidualBlack H i) - y (contractionResidualWhite H k)‖ ≤ L.val/4 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro k
    filter_upwards [hs.eventually (eventually_ge_atTop (4 *
      ‖x (contractionResidualBlack H i) - y (contractionResidualWhite H k)‖))] with L hL
    linarith only [hL]
  let Γ : ℝ := 2700 * (2 : ℝ)^(h+1)
  let m := q-S.toList.length
  let B := Γ^m * (m : ℝ)^2 * (C/Γ)
  have ht : Tendsto (fun L : Side => B * Real.exp (-c * √L.val)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp hs).const_mul_atTop hc)).const_mul B
    simpa only [Function.comp_apply, neg_mul, mul_zero] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun L => norm_nonneg _) ?_ ht
  filter_upwards [hlocal] with L hL
  rw [norm_sub_rev]
  exact ((E L.val (zero_lt_one.trans_le L.property) L.property h M hM
    S b w hS H χ ψ x y).2.2 hL).trans_eq (by unfold B; ring)

end TiltedIsing.Impl.Reference

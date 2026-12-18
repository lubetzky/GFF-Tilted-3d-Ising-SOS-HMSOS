-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowBoxLimit
import all TiltedIsing.Impl.Reference.GMT17NativeTopWindowBoxLimit
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Finite contour limit for the exact clipped ordered coefficient -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster
open Classical Filter Topology
open scoped ENNReal

/-- The signed finite plane contour sum on the common box, with the
full site-union mask applied before integrating the fast fields. -/
noncomputable def topBoxPlaneClippedWord {m : ℕ} (N : ℕ) (v d : ℝ) (s : ℕ)
    (w : Fin (2 * m) → Leg) : ℂ := by
  classical
  exact ∑ σ : Fin (s + 1) → TopBoxContour N,
    if ENNReal.ofReal (1 + Metric.diam (realPosition '' (↑(topBoxContourPositions σ) : Set Position))) <
        ENNReal.ofReal (1 + d)
    then topBoxPlaneContourCoefficient v σ w else 0

private theorem topBoxClippedTerm_eventually_tendsto {N m s : ℕ} (v d : ℝ)
    (σ : Fin (s + 1) → TopBoxContour N) (w : Fin (2 * m) → Leg)
    (b : ∀ n : ℕ, 2 * N + 2 ≤ side n + 1 → Fin (s + 1) → TopFiniteContour n)
    (hb : ∀ n h, b n h = fun i => (σ i).reduce h) :
    Tendsto (fun n : ℕ => if h : 2 * N + 2 ≤ side n + 1 then
      if topContourClip d (b n h) then liftedKernel n w
        (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
          (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
            (fun i => topFiniteContourWord v (b n h i)))) else 0 else 0)
      atTop (𝓝 (if ENNReal.ofReal (1 + Metric.diam (realPosition ''
          (↑(topBoxContourPositions σ) : Set Position))) < ENNReal.ofReal (1 + d)
        then topBoxPlaneContourCoefficient v σ w else 0)) := by
  classical
  obtain ⟨M, hM⟩ := finite_positions_have_box (topBoxContourPositions σ)
  let P := ENNReal.ofReal (1 + Metric.diam (realPosition '' (↑(topBoxContourPositions σ) : Set Position))) <
    ENNReal.ofReal (1 + d)
  have hs (n : ℕ) (hn : N + 2 * M ≤ n) : 2 * N + 1 < side n := by
    unfold side
    omega
  have hp (n : ℕ) (hn : N + 2 * M ≤ n)
      (h : 2 * N + 2 ≤ side n + 1) : topContourClip d (b n h) ↔ P := by
    rw [hb n h]
    exact topBoxContour_clip_of_large_period h (by omega) σ hM
  change Tendsto _ atTop (𝓝 (if P then topBoxPlaneContourCoefficient v σ w else (0 : ℂ)))
  by_cases hP : P
  · rw [ite_eq_left hP]
    apply (topBoxPlaneContourCoefficient_tendsto v σ w).congr'
    filter_upwards [eventually_ge_atTop (N + 2 * M)] with n hn
    have h : 2 * N + 2 ≤ side n + 1 := by have := hs n hn; omega
    have hc : topContourClip d (b n h) := (hp n hn h).mpr hP
    rw [dite_eq_left h, ite_eq_left hc, hb n h]
    simp_rw [topFiniteContourWord_reduce_eq_of_large_period h (hs n hn) _ v]
    simp only [siteMixedLogCoefficient, map_smul, firstTreeCovarianceCumulant_smul_inputs,
      smul_smul, smul_eq_mul]
    ring
  · rw [ite_eq_right hP]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop (N + 2 * M)] with n hn
    have h : 2 * N + 2 ≤ side n + 1 := by have := hs n hn; omega
    have hc : ¬ topContourClip d (b n h) := fun hc => hP ((hp n hn h).mp hc)
    rw [dite_eq_left h, ite_eq_right hc]

/-- The actual clipped Majorana coefficient has a finite signed period
limit on the common contour box. The output phases can subsequently be
stripped by division by the fixed Fermi characters. -/
theorem topClippedLiftedWord_tendsto_boxContour {N m : ℕ} {d : ℝ} (hd : d ≤ N)
    (v : ℝ) (s : ℕ) (w : Fin (2 * m) → Leg) (i : Fin (2 * m)) (a : Fin 4)
    (hroot : w i = (0, a)) (hw : Function.Injective w) :
    Tendsto (fun n : ℕ => liftedKernel n w
      (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
        (topClippedLogCoefficient n v s d))) atTop (𝓝 (topBoxPlaneClippedWord N v d s w)) := by
  classical
  let F (n : ℕ) (σ : Fin (s + 1) → TopBoxContour N) : ℂ :=
    if h : 2 * N + 2 ≤ side n + 1 then
      if topContourClip d (fun j => (σ j).reduce h) then liftedKernel n w
        (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
          (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
            (fun j => topFiniteContourWord v ((σ j).reduce h)))) else 0 else 0
  have hlim : Tendsto (fun n : ℕ => ∑ σ, F n σ) atTop (𝓝 (topBoxPlaneClippedWord N v d s w)) :=
    tendsto_finsetSum _ (fun σ _ => topBoxClippedTerm_eventually_tendsto v d σ w
      (fun _ h j => (σ j).reduce h) (fun _ _ => rfl))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (N + 1), topBoxContour_output_box_of_clip w hw] with n hn hwinj
  have hN : N + 1 < n + 2 := by omega
  have h : 2 * N + 2 ≤ side n + 1 := by unfold side; omega
  let S := Finset.univ.image (fun j => chargedExternalLeg n (w j))
  let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
  let L := liftedKernel n w
  have hS : chargedExternalLeg n (0, a) ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg (chargedExternalLeg n) hroot⟩
  let Q (τ : Fin (s + 1) → TopFiniteContour n) :=
    siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
      (fun j => topFiniteContourWord v (τ j))
  rw [show liftedKernel n w (P (topClippedLogCoefficient n v s d)) =
      (monomialBasis (2 * pairCount n)).coord S (topClippedLogCoefficient n v s d) *
        L (P (monomialBasis (2 * pairCount n) S)) from
    liftedKernel_chargedReturn_eq_coord_of_injective n w hwinj _,
    topClippedLogCoordinate_eq_boxContour_sum hN h hd v s S a hS, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let τ : Fin (s + 1) → TopFiniteContour n := fun j => (σ j).reduce h
  have he : L (P (Q τ)) = (monomialBasis (2 * pairCount n)).coord S (Q τ) *
      L (P (monomialBasis (2 * pairCount n) S)) :=
    liftedKernel_chargedReturn_eq_coord_of_injective n w hwinj _
  simp only [F, dite_eq_left h, topFiniteContourClippedCoordinate]
  change (if topContourClip d τ then L (P (Q τ)) else 0) = _
  rw [he]
  split_ifs with hτ
  · rfl
  · rw [zero_mul]

end TiltedIsing.Impl.Reference.GMT17Native

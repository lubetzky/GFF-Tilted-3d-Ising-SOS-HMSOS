-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyOrderedSource
import Mathlib.Tactic

/-! # Exhaustion of the source-marked Taylor series

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Keep the original input footprints and both kinds of
spatial root when the input windows increase to the plane.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter Lozenge Dimers
open scoped ENNReal NNReal Topology

local instance generalFamilyPlaneFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The unrestricted actual Taylor series, before transporting output
supports to ordered quasiparticle fields. -/
@[expose] noncomputable def firstBulkPlaneTaylorKernel {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ HexCoord)
    (S : Finset FieldOccurrence) (μ : FirstBulkSourceMultiIndex) : ℂ :=
  ∑' i, firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius 1 sites i S μ

private noncomputable def weight
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (z : FieldOccurrence)
    (S : Finset FieldOccurrence) (μ : FirstBulkSourceMultiIndex) : ℝ :=
  if z ∈ firstBulkSourceMarkedSupport S μ then
    c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree μ *
      Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))
  else 0

private theorem weight_nonneg
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (z : FieldOccurrence)
    (S : Finset FieldOccurrence) (μ : FirstBulkSourceMultiIndex) :
    0 ≤ weight a c ρ z S μ := by
  have hc := c.property.le
  have hρ := ρ.property
  unfold weight
  split_ifs <;> positivity

private theorem ofReal_norm_mul_weight
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (z : FieldOccurrence)
    (S : Finset FieldOccurrence) (μ : FirstBulkSourceMultiIndex) (v : ℂ) :
    ENNReal.ofReal ‖(weight a c ρ z S μ : ℂ) * v‖ =
      if z ∈ firstBulkSourceMarkedSupport S μ then ENNReal.ofReal
        (‖v‖ * c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) else 0 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg a c ρ z S μ)]
  unfold weight
  split_ifs
  · congr 1
    ring
  · simp

private theorem windowKernel_enorm_tendsto {I X Y : Type*}
    (fp : I → Finset X) (v : I → Y → ℂ)
    (hs : Summable (fun iy : I × Y => ‖v iy.1 iy.2‖)) :
    Tendsto (fun window : Finset X => ∑' y : Y, ENNReal.ofReal
      ‖(∑' i, if fp i ⊆ window then v i y else 0) - ∑' i, v i y‖)
      atTop (nhds 0) := by
  have hlim := firstBulkWindowKernel_l1_tendsto_of_summable fp v hs
  have hlim' := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hlim
  simp only [ENNReal.ofReal_zero] at hlim'
  refine hlim'.congr' (Eventually.of_forall fun window => ?_)
  let err (y : Y) := ‖(∑' i, if fp i ⊆ window then v i y else 0) - ∑' i, v i y‖
  have hsum : Summable err := by
    apply (hs.prod_symm.prod.mul_left (2 : ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro y
    have hy : Summable (fun i => ‖v i y‖) := hs.prod_symm.prod_factor y
    have hr : ‖∑' i, if fp i ⊆ window then v i y else 0‖ ≤ ∑' i, ‖v i y‖ := by
      apply tsum_of_norm_bounded hy.hasSum
      intro i
      split_ifs
      · exact le_rfl
      · simp
    calc
      err y ≤ ‖∑' i, if fp i ⊆ window then v i y else 0‖ + ‖∑' i, v i y‖ := norm_sub_le _ _
      _ ≤ 2 * ∑' i, ‖v i y‖ := by
        rw [two_mul]
        exact add_le_add hr (norm_tsum_le_tsum_norm hy)
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum

/-- Absolute summability with a fixed source or field root gives
weighted convergence of the actual Taylor kernels to the plane series. -/
theorem firstBulkWindowTaylorKernel_root_tendsto_of_absolute_bound {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (z : FieldOccurrence)
    (B : ℝ≥0∞) (hB : B ≠ ∞)
    (habs : firstBulkSourceMarkedAbsoluteSeries
      (firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius 1 sites) a c ρ ≤ B) :
    Tendsto (fun window : Finset HexVertex => ∑' S : Finset FieldOccurrence,
      ∑' μ : FirstBulkSourceMultiIndex,
      if z ∈ firstBulkSourceMarkedSupport S μ then ENNReal.ofReal
        (‖firstBulkWindowTaylorKernel input coefficient L T D ζ radius sites window S μ -
          firstBulkPlaneTaylorKernel input coefficient L T D ζ radius sites S μ‖ *
          c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) else 0)
      atTop (nhds 0) := by
  let fp := firstBulkInputFootprint input L T
  let V := firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius 1 sites
  let v := fun i (y : Finset FieldOccurrence × FirstBulkSourceMultiIndex) =>
    (weight a c ρ z y.1 y.2 : ℂ) * V i y.1 y.2
  have habs' :
      (∑' i, ∑' y : Finset FieldOccurrence × FirstBulkSourceMultiIndex,
        ENNReal.ofReal ‖v i y‖) ≤ B := by
    unfold firstBulkSourceMarkedAbsoluteSeries at habs
    apply le_trans _ habs
    apply le_trans _ (le_iSup _ z)
    simp only [ENNReal.tsum_prod', v, ofReal_norm_mul_weight, V, le_refl]
  have hs : Summable (fun iy : FirstTreeInputTupleIndex P ×
      (Finset FieldOccurrence × FirstBulkSourceMultiIndex) => ‖v iy.1 iy.2‖) := by
    have hfinite : (∑' iy : FirstTreeInputTupleIndex P ×
        (Finset FieldOccurrence × FirstBulkSourceMultiIndex),
        ENNReal.ofReal ‖v iy.1 iy.2‖) ≠ ∞ := by
      rw [ENNReal.tsum_prod']
      exact ne_top_of_le_ne_top hB habs'
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfinite
  refine (windowKernel_enorm_tendsto fp v hs).congr' (Eventually.of_forall fun window => ?_)
  simp only [ENNReal.tsum_prod']
  refine tsum_congr fun S => tsum_congr fun μ => ?_
  let restricted (i : FirstTreeInputTupleIndex P) := if fp i ⊆ window then v i (S,μ) else 0
  have he : (∑' i, restricted i) = (weight a c ρ z S μ : ℂ) *
        firstBulkWindowTaylorKernel input coefficient L T D ζ radius sites window S μ := by
    rw [firstBulkWindowTaylorKernel, ← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold restricted firstBulkWindowTaylorSummand
    have hiff := firstBulkInputFootprint_subset_iff input L T i window
    dsimp only [fp]
    split_ifs <;> (try simp only [mul_zero]) <;> try rfl
    all_goals
      rename_i hf hg
      first
      | exact (hg (hiff.mp hf)).elim
      | exact (hf (hiff.mpr hg)).elim
  have hg : (∑' i, v i (S,μ)) = (weight a c ρ z S μ : ℂ) *
      firstBulkPlaneTaylorKernel input coefficient L T D ζ radius sites S μ := by
    simp only [v, V, firstBulkPlaneTaylorKernel, tsum_mul_left]
  rw [← ofReal_norm_mul_weight, mul_sub, ← he, ← hg]
  apply congrArg (fun w : ℂ => ENNReal.ofReal ‖w - ∑' i, v i (S,μ)‖)
  apply tsum_congr
  intro i
  by_cases hi : fp i ⊆ window <;> simp [restricted, hi]

/-- The unrestricted Taylor series has the same marked budget as its
absolute majorant. -/
theorem firstBulkPlaneTaylorKernel_norm_le_of_absolute_bound {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (B : ℝ≥0∞)
    (habs : firstBulkSourceMarkedAbsoluteSeries
      (firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius 1 sites) a c ρ ≤ B) :
    firstBulkSourceMarkedNorm
      (firstBulkPlaneTaylorKernel input coefficient L T D ζ radius sites) a c ρ ≤ B :=
  (firstBulkSourceMarkedNorm_tsum_le _ a c ρ).trans habs

/-- The exhaustion in the ordered repeated-source norm, at the same
field-weight reserve and with the root fixed before the window limit. -/
theorem orderedRepeatedSource_root_tendsto_of_absolute_bound {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (B : ℝ≥0∞) (hB : B ≠ ∞)
    (habs : firstBulkSourceMarkedAbsoluteSeries
      (firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius 1 sites) a c ρ ≤ B)
    (m : ℕ) (e : FirstSourceEdge) (z : FieldOccurrence) :
    let n := 2*(m+1)
    let W := fun window μ => initialEndpoint_fermiKernel
      (fun S => firstBulkWindowTaylorKernel input coefficient L T D ζ radius sites window S μ *
        initialEndpoint_supportSign sites S) (initialEndpoint_fermiPoints D.weights)
    let Wplane := fun μ => initialEndpoint_fermiKernel
      (fun S => firstBulkPlaneTaylorKernel input coefficient L T D ζ radius sites S μ *
        initialEndpoint_supportSign sites S) (initialEndpoint_fermiPoints D.weights)
    Tendsto (fun window : Finset HexVertex => ∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
      let S := Finset.univ.image (initialEndpoint_originalTuple l x)
      ∑' μ : FirstBulkSourceMultiIndex,
        if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then
          ENNReal.ofReal (‖W window μ n l x - Wplane μ n l x‖ * (c.val/4)^n *
            (ρ : ℝ)^firstBulkSourceDegree μ *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
            (Nat.factorial (n-1) : ℝ)) else 0) atTop (nhds 0) := by
  dsimp only
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (firstBulkWindowTaylorKernel_root_tendsto_of_absolute_bound input coefficient
      L T D ζ radius sites a c ρ z B hB habs) (fun _ => bot_le) ?_
  intro window
  let E := fun S μ => firstBulkWindowTaylorKernel input coefficient L T D ζ radius sites window S μ -
    firstBulkPlaneTaylorKernel input coefficient L T D ζ radius sites S μ
  have h := orderedRepeatedSource_le_rootedSupportSum E sites (initialEndpoint_fermiPoints D.weights)
    a c ρ (2*(m+1)) (by omega) e z
  dsimp only at h
  have hdiff (μ : FirstBulkSourceMultiIndex) (l : Fin (2*(m+1)) → Fin 4)
      (x : Fin (2*(m+1)) → HexCoord) :
      initialEndpoint_fermiKernel (fun S => E S μ * initialEndpoint_supportSign sites S)
          (initialEndpoint_fermiPoints D.weights) (2*(m+1)) l x =
        initialEndpoint_fermiKernel (fun S =>
          firstBulkWindowTaylorKernel input coefficient L T D ζ radius sites window S μ *
            initialEndpoint_supportSign sites S)
            (initialEndpoint_fermiPoints D.weights) (2*(m+1)) l x -
        initialEndpoint_fermiKernel (fun S =>
          firstBulkPlaneTaylorKernel input coefficient L T D ζ radius sites S μ *
            initialEndpoint_supportSign sites S)
            (initialEndpoint_fermiPoints D.weights) (2*(m+1)) l x := by
    simp only [initialEndpoint_fermiKernel, initialEndpoint_orderedSupport, E, sub_mul, mul_sub]
  refine le_trans (le_of_eq ?_) h
  refine tsum_congr fun l => tsum_congr fun x => tsum_congr fun μ => ?_
  rw [← hdiff μ l x]
  by_cases hz : 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport
      (Finset.univ.image (initialEndpoint_originalTuple l x)) μ
  · simp only [hz]
    congr 7
  · simp only [hz, ite_false]

end TiltedIsing.Impl.RG.Weak51


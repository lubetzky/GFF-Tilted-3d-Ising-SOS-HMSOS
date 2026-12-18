-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedColumn
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedOutputWeight
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchColumns
import Mathlib.Tactic

/-! # Full lifted external row at fixed input period -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped BigOperators Classical

private theorem lastMode_liftedExternal_weight_le (c : ℝ) (hc : 0 ≤ c) (x : HexCoord) :
    Real.exp (c * Real.sqrt (1 + momentumNorm (x.1, x.2))) ≤
      Real.exp c * firstIntegrationSpatialWeight c x := by
  have hroot : Real.sqrt (1 + momentumNorm (x.1, x.2)) ≤
      1 + Real.sqrt (momentumNorm (x.1, x.2)) := by
    have hh := Real.sq_sqrt (momentumNorm_nonneg (x.1, x.2))
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [Real.sqrt_nonneg (momentumNorm (x.1, x.2))]⟩
  rw [firstIntegrationSpatialWeight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hroot hc

/-- At a regular cut-open input the entire black external row,
summed over physical outputs and their period lifts, uses the
same padded node cost as the planar column. The unit in the
chart's edge cost adds a factor `exp c` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletLiftedBlackRow_le
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black = (torusEntropyPatches_cutOpenSelectedPattern T a b P).black)
    (hW : Set.range S.white = (torusEntropyPatches_cutOpenSelectedPattern T a b P).white)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (i : Fin n) (p : rgPeriodLattice T.basis) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ j, S.patch i = some j → ∀ k, S.patch k = some j →
      S.black k ∈ V ∧ S.white k ∈ V)
    (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hf : Summable (fun z => firstIntegrationSpatialWeight c z *
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0 z‖)) :
    let w := D.cutoff.weights
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let R := torusFirstStepModeCoordinates
    let z (x : HexCoord) := firstBalanceBlackCentre S i + R (x - p.val)
    let mass (x : HexCoord) := Real.exp (c * Real.sqrt (1 + momentumNorm ((z x).1, (z x).2))) *
      ‖∑ k, K k i * (-(r / Real.sqrt D.cutoff.d.1 : ℝ) : ℂ) *
        lastModeUltravioletPlanarExternal D y x (S.black k + p.val)‖
    Summable mass ∧
      (∑' x, mass x) ≤ Real.exp c *
        firstNodeBlackExternalCost S w D.profile.toFun D.cutoff.d.1 c r i := by
  intro w ST K R z mass
  let f := firstBalanceBlackKernel S w D.profile.toFun (2 * D.cutoff.d.1) i
  let e : HexCoord ≃ HexCoord :=
    ((Equiv.subRight p.val).trans R.toEquiv).trans (Equiv.addLeft (firstBalanceBlackCentre S i))
  let m (x : HexCoord) := firstIntegrationSpatialWeight c x * ‖f x‖
  have hm : Summable m :=
    (firstStepFamilyBlackKernel_weightedL1_le S w _ i c hc hf).1
  have hr' : 0 ≤ r / Real.sqrt D.cutoff.d.1 := by positivity
  let B := Real.exp c * (r / Real.sqrt D.cutoff.d.1)
  have hd (x : HexCoord) : mass x ≤ B * m (e x) := by
    have he := lastMode_ultravioletLiftedBlackColumn_norm_eq T D a b P S hB hW
      y hy₀ hy₁ hy₂ i x p V hchart hmem
    change ‖∑ k, K k i * lastModeUltravioletPlanarExternal D y x (S.black k + p.val)‖ =
      ‖f (z x)‖ at he
    have hscale :
        (∑ k, K k i * (-(r / Real.sqrt D.cutoff.d.1 : ℝ) : ℂ) *
          lastModeUltravioletPlanarExternal D y x (S.black k + p.val)) =
        (-(r / Real.sqrt D.cutoff.d.1 : ℝ) : ℂ) *
          ∑ k, K k i * lastModeUltravioletPlanarExternal D y x (S.black k + p.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    dsimp only [mass, B, m]
    change _ ≤ _ * (firstIntegrationSpatialWeight c (z x) * ‖f (z x)‖)
    rw [hscale, norm_mul, he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr']
    calc
      _ ≤ (Real.exp c * firstIntegrationSpatialWeight c (z x)) *
          ((r / Real.sqrt D.cutoff.d.1) * ‖f (z x)‖) :=
        mul_le_mul_of_nonneg_right (lastMode_liftedExternal_weight_le c hc (z x)) (by positivity)
      _ = _ := by ring
  have hdom := (e.summable_iff.mpr hm).mul_left B
  have hsum := hdom.of_nonneg_of_le (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hd
  refine ⟨hsum, (hsum.tsum_le_tsum hd hdom).trans_eq ?_⟩
  rw [tsum_mul_left, e.tsum_eq m]
  unfold B firstNodeBlackExternalCost firstIntegrationExternalWeightedL1
  change Real.exp c * (r / Real.sqrt D.cutoff.d.1) * (∑' x, m x) =
    Real.exp c * (r * (∑' x, m x) / Real.sqrt D.cutoff.d.1)
  ring

/-- The white field keeps its original kernel. Its full weighted
lifted output sum is bounded by the matching white node cost with
the same unit-distance factor as for the black column. -/
theorem lastMode_ultravioletLiftedWhiteRow_le
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (p : HexCoord)
    (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hf : Summable (fun z => firstIntegrationSpatialWeight c z *
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0 z‖)) :
    let R := torusFirstStepModeCoordinates
    let z (x : HexCoord) := R (p - x)
    let mass (x : HexCoord) := Real.exp (c * Real.sqrt (1 + momentumNorm ((z x).1, (z x).2))) *
      ‖(↑(r * Real.sqrt D.cutoff.d.1) : ℂ) * lastModeUltravioletPlanarExternal D y p x‖
    Summable mass ∧
      (∑' x, mass x) ≤ Real.exp c *
        firstNodeWhiteExternalCost D.cutoff.weights D.profile.toFun D.cutoff.d.1 c r := by
  intro R z mass
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0
  let e : HexCoord ≃ HexCoord := (Equiv.subLeft p).trans R.toEquiv
  let m (x : HexCoord) := firstIntegrationSpatialWeight c x * ‖f x‖
  let B := Real.exp c * (r * Real.sqrt D.cutoff.d.1)
  have hscale : 0 ≤ r * Real.sqrt D.cutoff.d.1 := by positivity
  have hd (x : HexCoord) : mass x ≤ B * m (e x) := by
    have hnorm : ‖lastModeUltravioletPlanarExternal D y p x‖ = ‖f (z x)‖ := by
      simp only [lastModeUltravioletPlanarExternal, norm_mul, norm_inv,
        torusFirstStepOrientationCharacter_norm, inv_one, one_mul, f, z, R]
    dsimp only [mass, B, m]
    change _ ≤ _ * (firstIntegrationSpatialWeight c (z x) * ‖f (z x)‖)
    rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale]
    calc
      _ ≤ (Real.exp c * firstIntegrationSpatialWeight c (z x)) *
          ((r * Real.sqrt D.cutoff.d.1) * ‖f (z x)‖) :=
        mul_le_mul_of_nonneg_right (lastMode_liftedExternal_weight_le c hc (z x)) (by positivity)
      _ = _ := by ring
  have hdom := (e.summable_iff.mpr (show Summable m from hf)).mul_left B
  have hmass := hdom.of_nonneg_of_le (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hd
  refine ⟨hmass, (hmass.tsum_le_tsum hd hdom).trans_eq ?_⟩
  rw [tsum_mul_left, e.tsum_eq m]
  unfold B firstNodeWhiteExternalCost firstIntegrationExternalWeightedL1
  change Real.exp c * (r * Real.sqrt D.cutoff.d.1) * (∑' x, m x) =
    Real.exp c * (r * (∑' x, m x) * Real.sqrt D.cutoff.d.1)
  ring

end TiltedIsing.Impl.Transfer

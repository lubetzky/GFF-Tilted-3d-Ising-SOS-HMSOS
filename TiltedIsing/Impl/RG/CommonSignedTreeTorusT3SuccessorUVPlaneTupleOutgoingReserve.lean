-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleSpan
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleOutgoingMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedRootMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedTupleBound
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Long-length and spatial weights on every ordered plane emission -/

public section

namespace TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory

open Classical Grassmann Lozenge
open scoped ENNReal

variable {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}

/-- Outgoing lines carry their actual orientation and remain indexed by the
original external slots. -/
@[expose] noncomputable def outgoingDisplacement (h : UVPlaneFastTupleHistory P)
    (y : Fin h.degree → Pt) (i : Fin h.degree) : Pt :=
  uvPlaneEmissionDisplacement (h.emitter i).2.2 (h.emitterSite i) (y i)

/-- The length of the bare child, including every line to its assigned
outgoing position. -/
@[expose] noncomputable def outgoingLength (h : UVPlaneFastTupleHistory P)
    (y : Fin h.degree → Pt) : ℝ :=
  h.length + ∑ i, firstIntegrationLatticeLength (h.outgoingDisplacement y i)

private theorem length_nonneg (h : UVPlaneFastTupleHistory P) : 0 ≤ h.length := by
  simp only [UVPlaneFastTupleHistory.length, UVPlaneFastTupleHistory.selectedLength]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => vacuumInputConnectingLength_nonneg _)
    (vacuumPlanarContractionLength_nonneg _ _ (fun _ _ => momentumNorm_nonneg _))

private theorem norm_outgoingDisplacement (h : UVPlaneFastTupleHistory P)
    (y : Fin h.degree → Pt) (i : Fin h.degree) :
    firstIntegrationLatticeLength (h.outgoingDisplacement y i) =
      firstIntegrationLatticeLength (y i - h.emitterSite i) := by
  unfold outgoingDisplacement uvPlaneEmissionDisplacement
  split
  · rfl
  · rw [← neg_sub (y i) (h.emitterSite i)]
    exact torusFirstStepHexNorm_neg _

/-- The position weight sees the diameter of the whole ordered outgoing
word, including both ends of a correction line when they occur in one
child. Each outgoing edge contributes at most once. -/
theorem outgoingDiameter_le (h : UVPlaneFastTupleHistory P) (y : Fin h.degree → Pt) :
    (jetPositionDiameter y : ℝ) ≤ 2 * h.outgoingLength y := by
  let l i := firstIntegrationLatticeLength (h.outgoingDisplacement y i)
  have hl (i : Fin h.degree) : 0 ≤ l i := momentumNorm_nonneg _
  have hL := length_nonneg h
  have hsum : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ => hl i
  have htotal : 0 ≤ 2 * h.outgoingLength y := by
    change 0 ≤ 2 * (h.length + ∑ i, l i)
    positivity
  have hcoe : ((2 * h.outgoingLength y).toNNReal : ℝ) = 2 * h.outgoingLength y := by
    rw [Real.coe_toNNReal', max_eq_left htotal]
  rw [← hcoe, NNReal.coe_le_coe]
  apply Finset.sup_le
  intro ij _
  rw [← NNReal.coe_le_coe, hcoe, coe_nnnorm]
  obtain ⟨i,j⟩ := ij
  by_cases hij : i = j
  · subst j
    simpa only [sub_self, rgIntegerDisplacement, Prod.fst_zero, Prod.snd_zero,
      Int.cast_zero, Prod.mk_zero_zero, norm_zero] using htotal
  have hline : l i + l j ≤ ∑ k, l k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hl k
  let p := h.emitterSite
  have he : y i - y j = (y i - p i) + (p i - p j) + -(y j - p j) := by abel
  have hdist : ‖rgIntegerDisplacement (y i - y j)‖ ≤ firstIntegrationLatticeLength (y i - y j) := by
    simpa only [← dist_eq_norm, vacuumTree_distance_eq, firstIntegrationLatticeLength, rgIntegerDisplacement] using
      norm_rgIntegerDisplacement_sub_le_jetShellSite (y i) (y j)
  have htri : firstIntegrationLatticeLength (y i - y j) ≤ l i +
      firstIntegrationLatticeLength (p i - p j) + l j := by
    rw [he, show l i = _ from norm_outgoingDisplacement h y i,
      show l j = _ from norm_outgoingDisplacement h y j]
    exact (torusFirstStepHexNorm_add_le _ _).trans
      (add_le_add (torusFirstStepHexNorm_add_le _ _) (torusFirstStepHexNorm_neg _).le)
  have hp := emitterSite_span_le h i j
  change _ ≤ 2 * (h.length + ∑ k, l k)
  linarith only [hdist, htri, hp, hline, hsum]

/-- Simultaneously pay the diameter weight and a long-length reserve.
The first factor is a reserve on the original lower length, and each
remaining factor belongs to one actual ordered outgoing line. -/
theorem outgoingWeight_le (h : UVPlaneFastTupleHistory P) (y : Fin h.degree → Pt)
    {κ s c : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    let a := κ * Real.sqrt 2 + c
    jetPositionWeight κ s y * Real.exp (c * Real.sqrt (s * h.outgoingLength y)) ≤
      Real.exp (a * Real.sqrt (s * h.length)) *
        ∏ i, firstIntegrationSpatialWeight (a * Real.sqrt s) (h.outgoingDisplacement y i) := by
  intro a
  let l i := firstIntegrationLatticeLength (h.outgoingDisplacement y i)
  have hl (i : Fin h.degree) : 0 ≤ s * l i := mul_nonneg hs (momentumNorm_nonneg _)
  have hL := mul_nonneg hs (length_nonneg h)
  have hd : Real.sqrt (s * (jetPositionDiameter y : ℝ)) ≤
      Real.sqrt 2 * Real.sqrt (s * h.outgoingLength y) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_left_comm]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (outgoingDiameter_le h y) hs)
  have hsum := vacuumPlanar_sqrt_sum_le Finset.univ (fun i => s * l i) hl
  rw [← Finset.mul_sum] at hsum
  have hroot :
      Real.sqrt (s * h.outgoingLength y) ≤ Real.sqrt (s * h.length) + ∑ i, Real.sqrt (s * l i) := by
    change Real.sqrt (s * (h.length + ∑ i, l i)) ≤ _
    rw [mul_add]
    exact (vacuumPlanar_sqrt_add_le hL (mul_nonneg hs (Finset.sum_nonneg
      fun i _ => momentumNorm_nonneg _))).trans (add_le_add_right hsum _)
  have hline (i : Fin h.degree) :
      firstIntegrationSpatialWeight (a * Real.sqrt s) (h.outgoingDisplacement y i) =
        Real.exp (a * Real.sqrt (s * l i)) := by
    simp only [firstIntegrationSpatialWeight, firstIntegrationLatticeLength, l, Real.sqrt_mul hs, mul_assoc]
  simp_rw [hline]
  rw [jetPositionWeight, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ a * Real.sqrt (s * h.outgoingLength y) := by
      have h := mul_le_mul_of_nonneg_left hd hκ
      dsimp only [a]
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by dsimp only [a]; positivity)

/-- Reindex outgoing assignments so that the first entry is the actual
marked slot, even when its position in the BBF word is elsewhere. -/
@[expose] noncomputable def outgoingPinEquiv {n : ℕ} (h : UVPlaneFastTupleHistory P)
    (hd : h.degree = n+1) (root : Fin h.degree) : Fin (n+1) ≃ Fin h.degree :=
  (finCongr hd).symm.trans (Equiv.swap (Fin.cast hd.symm 0) root)

@[simp] theorem outgoingPinEquiv_zero {n : ℕ} (h : UVPlaneFastTupleHistory P)
    (hd : h.degree = n+1) (root : Fin h.degree) : h.outgoingPinEquiv hd root 0 = root := by
  change Equiv.swap (Fin.cast hd.symm 0) root (Fin.cast hd.symm 0) = root
  exact Equiv.swap_apply_left _ _

/-- Changing the degree radius multiplies all individual histories by the
same power at their actual emitted degree. -/
theorem mass_mul_radius (h : UVPlaneFastTupleHistory P) (fast selected : Pt → ℂ)
    {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    h.mass fast selected (t*b) = ENNReal.ofReal b ^ h.degree * h.mass fast selected t := by
  unfold UVPlaneFastTupleHistory.mass
  rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg ht _), ENNReal.ofReal_pow hb]
  change ENNReal.ofReal (t ^ h.degree) * ENNReal.ofReal b ^ h.degree * _ =
    ENNReal.ofReal b ^ h.degree * (ENNReal.ofReal (t ^ h.degree) * _)
  rw [mul_comm (ENNReal.ofReal (t ^ h.degree)), mul_assoc]

/-- Summing the reserved mass at one fixed raw position leaves just the
profile of the pinned slot. This works for every positive emitted degree. -/
theorem pinnedOutgoingReserve_le {n : ℕ}
    (h : UVPlaneFastTupleHistory P) (hd : h.degree = n+1) (root : Fin h.degree)
    (pin : Pt) (f : Pt → ℂ) {κ s c : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    let a := κ * Real.sqrt 2 + c
    let yz (x : Fin n → Pt) (i : Fin h.degree) :=
      Fin.cons (α := fun _ => Pt) pin x ((h.outgoingPinEquiv hd root).symm i)
    let g z := ENNReal.ofReal (firstIntegrationSpatialWeight (a * Real.sqrt s) z * ‖f z‖)
    (∑' x : Fin n → Pt,
      ENNReal.ofReal (jetPositionWeight κ s (yz x) * Real.exp (c * Real.sqrt (s * h.outgoingLength (yz x)))) *
        ∏ i, ‖f (h.outgoingDisplacement (yz x) i)‖ₑ) ≤
      ENNReal.ofReal (Real.exp (a * Real.sqrt (s * h.length))) *
        g (uvPlaneEmissionDisplacement (h.emitter root).2.2 (h.emitterSite root) pin) * (∑' z, g z)^n := by
  intro a yz g
  let e := h.outgoingPinEquiv hd root
  let source (i : Fin (n+1)) := (h.emitter (e i)).2
  let E := ENNReal.ofReal (Real.exp (a * Real.sqrt (s * h.length)))
  calc
    _ ≤ ∑' x : Fin n → Pt, E * ∏ i, g (h.outgoingDisplacement (yz x) i) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have hw := ENNReal.ofReal_le_ofReal (outgoingWeight_le h (yz x) hκ hs hc)
      refine (mul_le_mul' hw le_rfl).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_prod_of_nonneg
          (fun (i : Fin h.degree) _ => show 0 ≤ firstIntegrationSpatialWeight _ _ from Real.exp_nonneg _),
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [← ofReal_norm, ← ENNReal.ofReal_mul
        (show 0 ≤ firstIntegrationSpatialWeight (a * Real.sqrt s) (h.outgoingDisplacement (yz x) i)
          from Real.exp_nonneg _)]
    _ = ∑' x : Fin n → Pt, E * ∏ i : Fin (n+1),
        g (uvPlaneEmissionDisplacement (source i).2 (torusFirstStepModeCoordinates (source i).1)
          (Fin.cons (α := fun _ => Pt) pin x i)) := by
      apply tsum_congr
      intro x
      congr 1
      calc
        _ = ∏ i : Fin (n+1), g (h.outgoingDisplacement (yz x) (e i)) :=
          (e.prod_comp _).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [UVPlaneFastTupleHistory.outgoingDisplacement, yz, source, emitterSite,
            show h.outgoingPinEquiv hd root = e from rfl, Equiv.symm_apply_apply]
    _ = _ := by
      have h₀ : source 0 = (h.emitter root).2 := by
        simp only [source, e, outgoingPinEquiv_zero]
      rw [ENNReal.tsum_mul_left, uvPlaneTuple_pinnedOutgoingProduct_tsum source pin g, ← mul_assoc]
      change E * g (uvPlaneEmissionDisplacement (source 0).2 (torusFirstStepModeCoordinates (source 0).1) pin) * _ = _
      rw [h₀]
      rfl

end TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory

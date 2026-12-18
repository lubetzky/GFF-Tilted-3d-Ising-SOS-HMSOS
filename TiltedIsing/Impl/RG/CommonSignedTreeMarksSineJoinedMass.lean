-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineRawMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSummedSample

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Joined spatial estimates for the centered sine covariance marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The positive centered Wick mass charges each selected line and each
ordered residual entry. The ordinary children are evaluated at their
relative positions after the signed sine displacements. -/
@[expose] noncomputable def wickCenteredMarkedMass {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (K : (i : Fin (r + 1)) →
      {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0} → ℂ)
    (N : ℕ) (u : WickCenteredCoordinates d root pivot) : ENNReal :=
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
  let x i := (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
  let y j := (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
  ENNReal.ofReal (∏ i, ‖K i (u.1 i)‖) *
    wickSineNormalizedMarkMass d h
      (fun i j => sineWickCovariance g (a i) (b j) (x i) (y j))
      (fun i j => sineWickCovariance dg (a i) (b j) (x i) (y j)) N

/-- Sum the joined mass at one complete label. Restoring all contracted
slot factors yields the ordinary power of the Gram constant and one
line budget per selected edge. The common line envelope has twice the
ordinary line constant. The relative direction activity occurs once. -/
theorem wickCenteredMarkedMass_joined_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ s c₁ cΓ R η : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R)
    (hκ : 0 ≤ κ) (hR : 0 < R) (hη : 0 < η)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (K : (i : Fin (r + 1)) →
      {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0} → ℂ)
    (N : ℕ) (hN : q ≤ N) (B : Fin (r + 1) → ℝ) :
    let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
    let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
    let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) i j (x : Pt) :=
      ‖sineWickCovariance G (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    (∀ i j, Summable (F g.value i j) ∧ (∑' x, F g.value i j x) ≤ (c₁ / s) * f i * f' j) →
    (∀ i j, Summable (F dg.value i j) ∧ (∑' x, F dg.value i j x) ≤ ((η * c₁) / s) * f i * f' j) →
    let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) * ‖K i y‖
    (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ B i) →
    (∑' u : WickCenteredCoordinates d root pivot,
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
      ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val (fun k => (z k).2) s)) *
        wickCenteredMarkedMass d h root pivot g.value dg.value a b l m K N u) ≤
      ENNReal.ofReal (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
        ((∏ i, f i) * ∏ j, f' j) * ∏ i, B i) := by
  intro f f' F hg hdg A hAs hB
  have hA i y : 0 ≤ A i y := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let W := (cΓ * s) ^ q * ((∏ i, f i) * ∏ j, f' j)
  have hoption (o : Option (Fin 2)) : 0 ≤ o.elim (1 : ℝ) (fun _ => R) := by
    cases o
    · exact zero_le_one
    · exact hR.le
  have hf i : 0 ≤ f i := mul_nonneg (hoption (a i)) (pow_nonneg S.scale_pos.le _)
  have hf' j : 0 ≤ f' j := mul_nonneg (hoption (b j)) (pow_nonneg S.scale_pos.le _)
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
    (mul_nonneg (Finset.prod_nonneg fun i _ => hf i) (Finset.prod_nonneg fun i _ => hf' i))
  have mass := wickHistory_sineNormalizedMarks_spatialMass_le_of_rows S T hS hT hκ hR hη
    d h root pivot a b l m N hN A B hA hAs hB hg hdg
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot
  let J (u : WickCenteredCoordinates d root pivot) :=
    let z := (e.symm u).val
    let x i := (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
    let y j := (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
    ENNReal.ofReal ((∏ i, A i (u.1 i)) * ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (fun j => (z j).2) k).1 (wickLineSites h.2.val (fun j => (z j).2) k).2)) *
      wickSineNormalizedMarkMass d h (sineMarkUnitMatrix g.value s cΓ R a b x y)
        (sineMarkUnitMatrix dg.value s cΓ R a b x y) N
  change (∑' u, J u) ≤ ENNReal.ofReal (250 * η * (∏ i, B i) *
    (2 * (c₁ / cΓ) / s ^ 2) ^ r) at mass
  have hterm (u : WickCenteredCoordinates d root pivot) :
      ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val
        (fun k => ((e.symm u).val k).2) s)) *
        wickCenteredMarkedMass d h root pivot g.value dg.value a b l m K N u =
          ENNReal.ofReal W * J u := by
    let z := (e.symm u).val
    let x i := (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
    let y j := (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
    have hfactor :
        wickSineNormalizedMarkMass d h
          (fun i j => sineWickCovariance g.value (a i) (b j) (x i) (y j))
          (fun i j => sineWickCovariance dg.value (a i) (b j) (x i) (y j)) N =
          ENNReal.ofReal W * wickSineNormalizedMarkMass d h
            (sineMarkUnitMatrix g.value s cΓ R a b x y)
            (sineMarkUnitMatrix dg.value s cΓ R a b x y) N :=
      wickSineNormalizedMarkMass_raw_sine d h g.value dg.value S.scale_pos S.gram_pos hR a b x y N
    have hweight :
        ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val (fun k => (z k).2) s)) *
            ENNReal.ofReal (∏ i, ‖K i (u.1 i)‖) =
          ENNReal.ofReal ((∏ i, A i (u.1 i)) * ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
            (wickLineSites h.2.val (fun j => (z j).2) k).1
            (wickLineSites h.2.val (fun j => (z j).2) k).2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      have hchild (i : Fin (r + 1)) :
          wickSpatialLength (wickSpatialSites s (fun j => (z ((d.words i).get j)).2)) =
            wickSpatialLength (wickSpatialSites s (fun j => ((u.1 i).val j).2)) := by
        obtain ⟨u, v⟩ := u
        dsimp only [z, e]
        simp_rw [jetKernelOneStepSpatialEquiv_symm_word]
        exact wickSpatialLength_sites_translate s _ _
      simp only [joinedWickSpatialCost, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum, A,
        Finset.prod_mul_distrib]
      simp_rw [hchild]
      ac_rfl
    unfold wickCenteredMarkedMass
    change ENNReal.ofReal _ * (ENNReal.ofReal _ * wickSineNormalizedMarkMass d h
      (fun i j => sineWickCovariance g.value (a i) (b j) (x i) (y j))
      (fun i j => sineWickCovariance dg.value (a i) (b j) (x i) (y j)) N) = _
    rw [hfactor, ← mul_assoc, ← mul_assoc, hweight]
    dsimp only [J]
    ac_rfl
  have hrq : r ≤ q := by
    have hk := contractionHistory_le h.2.val
    have he := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
    omega
  have hscale : (cΓ * s) ^ q * (2 * (c₁ / cΓ) / s ^ 2) ^ r =
      (cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r := by
    have he : (q - r) + r = q := Nat.sub_add_cancel hrq
    conv_lhs => rw [← he, pow_add, mul_assoc, ← mul_pow]
    congr 2
    field_simp [S.gram_pos.ne', S.scale_pos.ne']
  calc
    _ = ∑' u, ENNReal.ofReal W * J u := tsum_congr hterm
    _ = ENNReal.ofReal W * ∑' u, J u := ENNReal.tsum_mul_left
    _ ≤ _ := ?_
  refine (mul_le_mul_right mass _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hW]
  congr 1
  dsimp only [W]
  linear_combination (250 * η * (∏ i, B i) * ((∏ i, f i) * ∏ j, f' j)) * hscale

end TiltedIsing.Impl.RG.Packet3

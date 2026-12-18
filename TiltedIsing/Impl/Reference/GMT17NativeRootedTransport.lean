-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
import TiltedIsing.Impl.RG.FirstTreesExternalRoot
import Mathlib.Tactic

/-! # Rooted spatial mass under linear changes of exterior generators

For a site-preserving map, the diameter weight is unchanged on each
nonzero term. The column norm is paid for by increasing the input
degree weight. This allows the outgoing Majorana projection and the
next shell's charged lift to be composed before estimating their mass.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

section Rooted

variable {d : ℕ} {X : Type*} [PseudoMetricSpace X]

/-- Diameter moment of the sites occupied by an exterior support. -/
@[expose] noncomputable def supportDiameterWeight (p : Fin (2 * d) → X)
    (S : Finset (Fin (2 * d))) : ℝ := by
  classical
  exact 1 + Metric.diam ((S.image p : Finset X) : Set X)

/-- First spatial moment with one generator pinned and a weight per leg. -/
@[expose] noncomputable def rootedSpatialMass (p : Fin (2 * d) → X) (g : Fin (2 * d))
    (R : ℝ) (V : Algebra d) : ℝ :=
  ∑ S, if g ∈ S then ‖(monomialBasis d).coord S V‖ *
    (R ^ S.card * supportDiameterWeight p S) else 0

theorem supportDiameterWeight_nonneg (p : Fin (2 * d) → X) (S : Finset (Fin (2 * d))) :
    0 ≤ supportDiameterWeight p S := by
  unfold supportDiameterWeight
  positivity

theorem rootedSpatialMass_sum_le (p : Fin (2 * d) → X) (g : Fin (2 * d))
    {R : ℝ} (hR : 0 ≤ R) {ι : Type*} (I : Finset ι) (V : ι → Algebra d) :
    rootedSpatialMass p g R (∑ i ∈ I, V i) ≤ ∑ i ∈ I, rootedSpatialMass p g R (V i) := by
  unfold rootedSpatialMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hg : g ∈ S
  · simp only [hg, ite_true, map_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _)
      (mul_nonneg (pow_nonneg hR _) (supportDiameterWeight_nonneg p S))
  · simp [hg]

theorem rootedSpatialMass_smul (p : Fin (2 * d) → X) (g : Fin (2 * d))
    (R : ℝ) (a : ℂ) (V : Algebra d) :
    rootedSpatialMass p g R (a • V) = ‖a‖ * rootedSpatialMass p g R V := by
  rw [rootedSpatialMass, rootedSpatialMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hg : g ∈ S <;> simp [hg, mul_assoc]

private theorem rootedSpatialMass_map_basis_le
    (p : Fin (2 * d) → X) (g : Fin (2 * d)) (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    {R A : ℝ} (hR : 1 ≤ R) (hA : 1 ≤ A)
    (hcol : ∀ i, ∑ j, ‖F (Pi.single i 1) j‖ ≤ A)
    (hsite : ∀ i j, F (Pi.single i 1) j ≠ 0 → p j = p i)
    (S : Finset (Fin (2 * d))) :
    rootedSpatialMass p g R (ExteriorAlgebra.map F (monomialBasis d S)) ≤
      ∑ i ∈ S, (if F (Pi.single i 1) g = 0 then 0 else
        (A * R) ^ S.card * supportDiameterWeight p S) := by
  classical
  let emb : Fin S.card ↪ Fin (2 * d) := (S.orderEmbOfFin rfl).toEmbedding
  let e (i : Fin S.card) := F (Pi.single (emb i) 1)
  let W (U : Finset (Fin (2 * d))) := R ^ U.card * supportDiameterWeight p U
  let B := R ^ S.card * supportDiameterWeight p S
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg (zero_le_one.trans hR) _)
    (supportDiameterWeight_nonneg _ _)
  let Wg (U : Finset (Fin (2 * d))) := if g ∈ U then W U else 0
  have h := firstTreeExternalWord_weighted_bound e Wg (fun U => by
    unfold Wg W
    split_ifs
    · exact mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (supportDiameterWeight_nonneg _ _)
    · exact le_rfl)
  rw [rootedSpatialMass, monomialBasis_eq_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  change (∑ U, if g ∈ U then ‖(monomialBasis d).coord U
    (ExteriorAlgebra.ιMulti ℂ S.card e)‖ * W U else 0) ≤ _
  simp only [Wg, mul_ite, mul_zero] at h
  refine h.trans ?_
  have hterm (f : Fin S.card → Fin (2 * d)) :
      (if g ∈ Finset.univ.image f then (∏ i, ‖e i (f i)‖) * W (Finset.univ.image f) else 0) ≤
        B * (if g ∈ Finset.univ.image f then ∏ i, ‖e i (f i)‖ else 0) := by
    split_ifs with hg
    · by_cases hf : ∀ i, e i (f i) ≠ 0
      · have hpos : (Finset.univ.image f).image p = S.image p := by
          rw [Finset.image_image]
          have he : p ∘ f = p ∘ emb := funext fun i => hsite (emb i) (f i) (hf i)
          rw [he, ← Finset.image_image]
          congr 1
          exact Finset.image_orderEmbOfFin_univ _ _
        have hm : supportDiameterWeight p (Finset.univ.image f) = supportDiameterWeight p S := by
          unfold supportDiameterWeight
          rw [hpos]
        rw [mul_comm B]
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => norm_nonneg _)
        dsimp only [W, B]
        rw [hm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hR ((Finset.card_image_le).trans_eq (by simp)))
          (supportDiameterWeight_nonneg _ _)
      · push Not at hf
        obtain ⟨i, hi⟩ := hf
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul, mul_zero]
    · simp
  calc
    _ ≤ ∑ f : Fin S.card → Fin (2 * d), B *
        (if g ∈ Finset.univ.image f then ∏ i, ‖e i (f i)‖ else 0) :=
      Finset.sum_le_sum fun f _ => hterm f
    _ = B * ∑ f : Fin S.card → Fin (2 * d),
        if g ∈ Finset.univ.image f then ∏ i, ‖e i (f i)‖ else 0 := (Finset.mul_sum ..).symm
    _ ≤ B * ∑ i : Fin S.card, ‖e i g‖ *
        ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ :=
      mul_le_mul_of_nonneg_left
        (firstTreeRootedProductSum_le (fun i y => ‖e i y‖) (fun _ _ => norm_nonneg _) g) hB
    _ ≤ ∑ i : Fin S.card, if e i g = 0 then 0 else
        (A * R) ^ S.card * supportDiameterWeight p S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : e i g = 0
      · simp [hi]
      · rw [ite_eq_right hi]
        have hc : ‖e i g‖ ≤ A :=
          (Finset.single_le_sum (fun y _ => norm_nonneg (e i y)) (Finset.mem_univ g)).trans (hcol _)
        have hp : (∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖) ≤ A ^ (S.card - 1) := by
          simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin] using
            (Finset.prod_le_prod₀ (s := Finset.univ.erase i)
              (f := fun j => ∑ y, ‖e j y‖) (g := fun _ => A)
              (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun _ _ => hcol _))
        calc
          _ ≤ B * (A * A ^ (S.card - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
                (zero_le_one.trans hA)) hB
          _ = _ := by
            rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ S.card by have := i.isLt; omega)]
            simp only [B, mul_pow]
            ring
    _ = _ := by
      let weight i := if F (Pi.single i 1) g = 0 then 0 else
        (A * R) ^ S.card * supportDiameterWeight p S
      change (∑ i, weight (emb i)) = ∑ i ∈ S, weight i
      rw [← Finset.sum_map Finset.univ emb weight, show Finset.univ.map emb = S from
        Finset.map_orderEmbOfFin_univ S rfl]

/-- A site-preserving generator change transports rooted first-moment mass
using one column-norm factor per exterior leg. The sum on the right includes
only input generators that can contribute to the specified output anchor. -/
theorem rootedSpatialMass_map_le
    (p : Fin (2 * d) → X) (g : Fin (2 * d)) (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    {R A : ℝ} (hR : 1 ≤ R) (hA : 1 ≤ A)
    (hcol : ∀ i, ∑ j, ‖F (Pi.single i 1) j‖ ≤ A)
    (hsite : ∀ i j, F (Pi.single i 1) j ≠ 0 → p j = p i)
    (V : Algebra d) :
    rootedSpatialMass p g R (ExteriorAlgebra.map F V) ≤
      ∑ i, if F (Pi.single i 1) g = 0 then 0 else rootedSpatialMass p i (A * R) V := by
  classical
  let b := monomialBasis d
  let c (S : Finset (Fin (2 * d))) := b.coord S V
  have hV : V = ∑ S, c S • b S := (b.sum_repr V).symm
  conv_lhs => rw [hV, map_sum]
  refine (rootedSpatialMass_sum_le p g (zero_le_one.trans hR) _ _).trans ?_
  simp only [map_smul, rootedSpatialMass_smul]
  calc
    _ ≤ ∑ S : Finset (Fin (2 * d)), ‖c S‖ * ∑ i ∈ S,
        if F (Pi.single i 1) g = 0 then 0 else
          (A * R) ^ S.card * supportDiameterWeight p S := by
      exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
        (rootedSpatialMass_map_basis_le p g F hR hA hcol hsite S) (norm_nonneg _)
    _ = _ := by
      let w (S : Finset (Fin (2 * d))) (i : Fin (2 * d)) := ‖c S‖ *
        (if F (Pi.single i 1) g = 0 then 0 else (A * R) ^ S.card * supportDiameterWeight p S)
      rw [show (∑ S : Finset (Fin (2 * d)), ‖c S‖ * ∑ i ∈ S,
          if F (Pi.single i 1) g = 0 then 0 else
            (A * R) ^ S.card * supportDiameterWeight p S) =
          ∑ S : Finset (Fin (2 * d)), ∑ i : Fin (2 * d), if i ∈ S then w S i else 0 by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        ext i
        simp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : F (Pi.single i 1) g = 0
      · simp [hi, w]
      · rw [ite_eq_right hi]
        unfold rootedSpatialMass
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : i ∈ S <;> simp [hi, hS, w, c, b]

end Rooted

end TiltedIsing.Impl.Reference.GMT17Native

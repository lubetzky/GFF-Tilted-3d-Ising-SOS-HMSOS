-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeLocalWordMass
public import TiltedIsing.Impl.Reference.GMT17NativeChargedReturnMass
public import TiltedIsing.Impl.Reference.GMT17NativeGeneratedKinetic
import all TiltedIsing.Impl.Reference.GMT17NativeChargedConnected
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedLegs
import all TiltedIsing.Impl.Reference.GMT17NativeBareContourMoment
import TiltedIsing.Impl.RG.FirstTreesExternalRoot
import Mathlib.Tactic

/-! # Rooted activity of the native sine kinetic subtraction

The symmetric difference consists of nearest-neighbor bilinears.
Its first spatial moment is bounded by a constant times the same
generated ratio appearing in the normalized shell line.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster GMT20Parameters

private noncomputable def chargeMajorana (n : ℕ) (x : Position) (a : Fin 4) :
    GeneratorSpace (2 * pairCount n) :=
  duplicateMajorana _ (slowCoordinates _ (majoranaVector n x a))

private theorem chargeMajorana_eq (n : ℕ) (x : Position) (a : Fin 4) :
    chargeMajorana n x a = seamSign n x •
      (blackVector (externalSlot n (reduceSite n x) a) +
        whiteVector (externalSlot n (reduceSite n x) a)) := by
  unfold chargeMajorana majoranaVector
  rw [map_smul, map_smul]
  let i := externalSlot n (reduceSite n x) a
  have hi : slowIndex (pairCount n) i = fieldIndex (reduceSite n x) a := Fin.ext rfl
  rw [← hi, slowCoordinates_slow, duplicateMajorana_single]

private theorem chargeMajorana_entry_le (n : ℕ) (x : Position) (a : Fin 4)
    (g : Fin (2 * (2 * pairCount n))) :
    ‖chargeMajorana n x a g‖ ≤ ∑ b : Bool,
      if chargedIndex b (externalSlot n (reduceSite n x) a) = g then (1 : ℝ) else 0 := by
  classical
  have hsign : ‖seamSign n x‖ = 1 := by unfold seamSign; split_ifs <;> simp
  rw [chargeMajorana_eq, Pi.smul_apply, smul_eq_mul, norm_mul, hsign, one_mul,
    Pi.add_apply, Fintype.sum_bool]
  refine (norm_add_le _ _).trans ?_
  simp only [blackVector, whiteVector, chargedIndex, Bool.false_eq_true, ite_false, ite_true,
    Pi.single_apply, apply_ite Norm.norm, norm_one, norm_zero, eq_comm]
  exact le_of_eq (add_comm _ _)

private theorem chargeMajorana_column (n : ℕ) (x : Position) (a : Fin 4) :
    (∑ g, ‖chargeMajorana n x a g‖) ≤ 2 := by
  classical
  refine (Finset.sum_le_sum fun g _ => chargeMajorana_entry_le n x a g).trans_eq ?_
  rw [Finset.sum_comm]
  simp

private theorem chargeMajorana_anchor (n : ℕ) (u : Position) (a : Fin 4)
    (g : Fin (2 * (2 * pairCount n))) :
    (∑ x : Site n, ‖chargeMajorana n (liftSite x + u) a g‖) ≤ 2 := by
  classical
  refine (Finset.sum_le_sum fun x _ => chargeMajorana_entry_le n (liftSite x + u) a g).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Bool, (1 : ℝ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      let f (x : Site n) := chargedIndex b (externalSlot n (reduceSite n (liftSite x + u)) a)
      have hf : Function.Injective f := by
        intro x y h
        apply add_right_cancel (b := reduceSite n u)
        simpa only [reduceSite_lift_add] using
          externalSlot_injective n a (chargedIndex_injective b h)
      change (∑ x, if f x = g then (1 : ℝ) else 0) ≤ 1
      by_cases he : ∃ x, f x = g
      · obtain ⟨y, hy⟩ := he
        have hxy (x : Site n) : f x = g ↔ x = y := hy ▸ hf.eq_iff
        simp [hxy]
      · simp [not_exists.mp he]
    _ = 2 := by norm_num

private theorem chargeMajorana_position (n : ℕ) (x : Position) (a : Fin 4)
    (g : Fin (2 * (2 * pairCount n))) (hg : chargeMajorana n x a g ≠ 0) :
    nativeGeneratorPosition n g = taylorTorusPoint (side n : ℝ) (realPosition x) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Bool, chargedIndex b (externalSlot n (reduceSite n x) a) = g := by
    by_contra! h
    have hle := chargeMajorana_entry_le n x a g
    simp only [h, ite_false, Finset.sum_const_zero] at hle
    exact hg (norm_le_zero_iff.mp hle)
  have he : genSite (chargedIndex b (externalSlot n (reduceSite n x) a)) =
      externalSlot n (reduceSite n x) a := by
    generalize externalSlot n (reduceSite n x) a = i
    cases b
    · simp [chargedIndex, genSite, i.isLt]
    · apply Fin.ext
      simp [chargedIndex, genSite]
  rw [← hb, nativeGeneratorPosition, he]
  have hs : externalSlot n (reduceSite n x) a = nativeFastSiteEquiv n (reduceSite n x, a) :=
    Fin.ext (nativeFastSiteEquiv_val n _ _).symm
  rw [hs]
  change (let y := ((nativeFastSiteEquiv n).symm
      (nativeFastSiteEquiv n (reduceSite n x, a))).1
    taylorTorusPoint (side n : ℝ) (realPosition (liftSite y))) = _
  rw [Equiv.symm_apply_apply, taylorTorusPoint_native_reduce]

private theorem charged_neighbor_pair (n : ℕ) (a : Fin 4) (u : Position)
    (hu : ‖realPosition u‖ ≤ 1) {R : ℝ} (hR : 1 ≤ R) (g : Fin (2 * (2 * pairCount n))) :
    (∑ x : Site n, rootedSpatialMass (nativeGeneratorPosition n) g R
      (ExteriorAlgebra.ι ℂ (chargeMajorana n (liftSite x) a) *
        ExteriorAlgebra.ι ℂ (chargeMajorana n (liftSite x + u) a))) ≤ 16 * R ^ 2 := by
  let pos (x : Site n) : Fin 2 → Position := ![liftSite x, liftSite x + u]
  let q (x : Site n) (i : Fin 2) := taylorTorusPoint (side n : ℝ) (realPosition (pos x i))
  let e (x : Site n) (i : Fin 2) := chargeMajorana n (pos x i) a
  have hdist (x : Site n) (i j : Fin 2) : dist (q x i) (q x j) ≤ 1 := by
    have hL : (0 : ℝ) < side n := by exact_mod_cast NeZero.pos (side n)
    have h : dist (q x 0) (q x 1) ≤ 1 := by
      change dist (taylorTorusPoint (side n : ℝ) (realPosition (liftSite x)))
        (taylorTorusPoint (side n : ℝ) (realPosition (liftSite x + u))) ≤ 1
      rw [dist_taylorTorusPoint hL]
      have hsub : realPosition (liftSite x + u) - realPosition (liftSite x) = realPosition u := by
        apply Prod.ext <;> simp [realPosition]
      rw [hsub]
      exact (quotientRadius_le_norm _ _).trans hu
    fin_cases i <;> fin_cases j
    · simp
    · exact h
    · rwa [dist_comm]
    · simp
  have hpoint (x : Site n) :
      rootedSpatialMass (nativeGeneratorPosition n) g R
        (ExteriorAlgebra.ι ℂ (chargeMajorana n (liftSite x) a) *
          ExteriorAlgebra.ι ℂ (chargeMajorana n (liftSite x + u) a)) ≤
        (R ^ 2 * 2) * (2 * (‖e x 0 g‖ + ‖e x 1 g‖)) := by
    have h := rootedSpatialMass_word_le (nativeGeneratorPosition n) g (e x) (q x)
      hR (D := 1) zero_le_one (hdist x)
      (fun i j hij => chargeMajorana_position n (pos x i) a j hij)
    have hword : ExteriorAlgebra.ιMulti ℂ 2 (e x) =
        ExteriorAlgebra.ι ℂ (chargeMajorana n (liftSite x) a) *
          ExteriorAlgebra.ι ℂ (chargeMajorana n (liftSite x + u) a) := by
      rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_succ]
      simp [e, pos]
    rw [hword, show (1 + 1 : ℝ) = 2 by norm_num] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Fin.sum_univ_two]
    have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h₀, h₁, Finset.prod_singleton, Finset.prod_singleton]
    calc
      _ ≤ ‖e x 0 g‖ * 2 + ‖e x 1 g‖ * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (chargeMajorana_column n _ a) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (chargeMajorana_column n _ a) (norm_nonneg _))
      _ = _ := by ring
  refine (Finset.sum_le_sum fun x _ => hpoint x).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h₀ : (∑ x : Site n, ‖e x 0 g‖) ≤ 2 := by
    simpa [e, pos] using chargeMajorana_anchor n 0 a g
  have h₁ : (∑ x : Site n, ‖e x 1 g‖) ≤ 2 := chargeMajorana_anchor n u a g
  calc
    _ ≤ R ^ 2 * 2 * (2 * (2 + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num))
        (by positivity)
    _ = _ := by ring

/-- Subtraction costs the sum of the two anchored first moments. -/
theorem rootedSpatialMass_sub_le {d : ℕ} {X : Type*} [PseudoMetricSpace X]
    (p : Fin (2 * d) → X) (g : Fin (2 * d)) {R : ℝ} (hR : 0 ≤ R) (U V : Algebra d) :
    rootedSpatialMass p g R (U - V) ≤ rootedSpatialMass p g R U + rootedSpatialMass p g R V := by
  unfold rootedSpatialMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hg : g ∈ S
  · simp only [hg, ite_true, map_sub, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (mul_nonneg (pow_nonneg hR _) (supportDiameterWeight_nonneg _ _))
  · simp [hg]

private theorem charged_kineticWord (n : ℕ) (a : Fin 4) (x u : Position) :
    nativeChargedInput n (kineticWord n a x u) =
      (1 / 2 : ℂ) •
        ((ExteriorAlgebra.ι ℂ (chargeMajorana n x a) *
            ExteriorAlgebra.ι ℂ (chargeMajorana n (x + u) a)) -
          (ExteriorAlgebra.ι ℂ (chargeMajorana n x a) *
            ExteriorAlgebra.ι ℂ (chargeMajorana n (x - u) a))) := by
  simp only [kineticWord, symmetricDifference, nativeChargedInput, map_mul,
    ExteriorAlgebra.map_apply_ι, map_smul, map_sub, LinearMap.comp_apply, chargeMajorana,
    mul_smul_comm, mul_sub]

private theorem charged_kineticWord_anchor (n : ℕ) (a : Fin 4) (u : Position)
    (hu : ‖realPosition u‖ ≤ 1) {R : ℝ} (hR : 1 ≤ R) (g : Fin (2 * (2 * pairCount n))) :
    (∑ x : Site n, rootedSpatialMass (nativeGeneratorPosition n) g R
      (nativeChargedInput n (kineticWord n a (liftSite x) u))) ≤ 16 * R ^ 2 := by
  let W (x y : Position) := ExteriorAlgebra.ι ℂ (chargeMajorana n x a) *
    ExteriorAlgebra.ι ℂ (chargeMajorana n y a)
  let M := rootedSpatialMass (nativeGeneratorPosition n) g R
  have hneg : ‖realPosition (-u)‖ ≤ 1 := by
    have h : realPosition (-u) = -realPosition u := by
      apply Prod.ext <;> simp [realPosition]
    simpa only [h, norm_neg] using hu
  have hplus := charged_neighbor_pair n a u hu hR g
  have hminus := charged_neighbor_pair n a (-u) hneg hR g
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
  calc
    _ ≤ ∑ x : Site n, (1 / 2 : ℝ) *
        (M (W (liftSite x) (liftSite x + u)) + M (W (liftSite x) (liftSite x + -u))) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [charged_kineticWord, rootedSpatialMass_smul, hhalf, sub_eq_add_neg (liftSite x)]
      exact mul_le_mul_of_nonneg_left
        (rootedSpatialMass_sub_le _ g (zero_le_one.trans hR) _ _) (by norm_num)
    _ = (1 / 2 : ℝ) *
        ((∑ x : Site n, M (W (liftSite x) (liftSite x + u))) +
          ∑ x : Site n, M (W (liftSite x) (liftSite x + -u))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * (16 * R ^ 2 + 16 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by norm_num)
    _ = _ := by ring

/-- The native sine subtraction has a period-independent pinned moment
bounded by the generated ratio, with the same specified degree weight. -/
theorem sourceMasslessKineticAction_charged_mass_le (n : ℕ) (z : ℂ)
    {R : ℝ} (hR : 1 ≤ R) (g : Fin (2 * (2 * pairCount n))) :
    rootedSpatialMass (nativeGeneratorPosition n) g R
      (nativeChargedInput n (sourceMasslessKineticAction n z)) ≤ 128 * R ^ 2 * ‖z‖ := by
  let M := rootedSpatialMass (nativeGeneratorPosition n) g R
  let b (a : Fin 4) := if plusChirality a then -Complex.I * z else Complex.I * z
  have hb (a : Fin 4) : ‖b a‖ = ‖z‖ := by
    unfold b
    split_ifs <;> simp [norm_mul]
  have h₁ : ‖realPosition e₁‖ ≤ 1 := by norm_num [realPosition, e₁, Prod.norm_def]
  have h₂ : ‖realPosition e₂‖ ≤ 1 := by norm_num [realPosition, e₂, Prod.norm_def]
  unfold sourceMasslessKineticAction
  simp only [map_sum, map_add, map_smul]
  have hneg (V : Algebra (2 * pairCount n)) : M (-V) = M V := by
    change rootedSpatialMass _ g R (-V) = _
    rw [← neg_one_smul ℂ V, rootedSpatialMass_smul, norm_neg, norm_one, one_mul]
  have hadd (U V : Algebra (2 * pairCount n)) : M (U + V) ≤ M U + M V := by
    have h := rootedSpatialMass_sub_le (nativeGeneratorPosition n) g (zero_le_one.trans hR) U (-V)
    change M (U - -V) ≤ M U + M (-V) at h
    rwa [sub_neg_eq_add, hneg] at h
  change M (∑ x : Site n, ∑ a : Fin 4,
    ((-z) • nativeChargedInput n (kineticWord n a (liftSite x) e₁) +
      b a • nativeChargedInput n (kineticWord n a (liftSite x) e₂))) ≤ _
  calc
    _ ≤ ∑ x : Site n, ∑ a : Fin 4,
        (‖z‖ * M (nativeChargedInput n (kineticWord n a (liftSite x) e₁)) +
          ‖z‖ * M (nativeChargedInput n (kineticWord n a (liftSite x) e₂))) := by
      refine (rootedSpatialMass_sum_le _ g (zero_le_one.trans hR) _ _).trans ?_
      refine Finset.sum_le_sum fun x _ => (rootedSpatialMass_sum_le _ g (zero_le_one.trans hR) _ _).trans ?_
      refine Finset.sum_le_sum fun a _ => ?_
      simpa only [M, rootedSpatialMass_smul, norm_neg, hb] using hadd
        ((-z) • nativeChargedInput n (kineticWord n a (liftSite x) e₁))
        (b a • nativeChargedInput n (kineticWord n a (liftSite x) e₂))
    _ ≤ ∑ _ : Fin 4, (‖z‖ * (16 * R ^ 2) + ‖z‖ * (16 * R ^ 2)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (charged_kineticWord_anchor n a e₁ h₁ hR g) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (charged_kineticWord_anchor n a e₂ h₂ hR g) (norm_nonneg _))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

end TiltedIsing.Impl.Reference.GMT17Native

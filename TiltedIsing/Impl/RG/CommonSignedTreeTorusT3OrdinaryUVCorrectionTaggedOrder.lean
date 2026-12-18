-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSection
import Mathlib.Tactic

/-! # The signed channel with no residual contraction pairs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann MeasureTheory

/-- A spanning contraction consuming all pairs has a unit residual
integral. Keep the native deletion sign and the complete selected product. -/
theorem physicalT3_correctionChannel_eq_selected_of_allPairs
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n))
    (C : Matrix (Fin q) (Fin q) ℂ) (S : Finset (ForestPair (Fin (s+1))))
    (c : ContractionHistory q S.toList.length) (h : q - S.toList.length = 0) :
    renormalizedVertexBBFChannel a C S c =
      a.wickSign * (contractionHistorySign c : ℂ) * contractionCovarianceProduct C c := by
  letI residualEmpty : IsEmpty (Fin (q - S.toList.length)) :=
    ⟨fun i => (Nat.not_lt_zero i.val) (h ▸ i.isLt)⟩
  have hdet (t : S → ℝ) :
      (wickResidualMatrix S a.blackVertex a.whiteVertex C t c).det = 1 :=
    Matrix.det_isEmpty
  simp only [renormalizedVertexBBFChannel, hdet, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  have hvol : volume (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  rw [setIntegral_const]
  simp [measureReal_def, hvol]

/-- For the tagged quartic with (n) compensators, the complete native
factor contains one connected factorial and the original child factorials. -/
theorem physicalT3_taggedQuartic_vertexFactor_of_childDegrees
    {n q : ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (tag : Fin (n+1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
    physicalT3PlaneVertexFactor g v =
      ((n+1).factorial : ℂ)⁻¹ * ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
        ((v.2.1.sign : ℂ) * a.wickSign * (contractionHistorySign v.2.2.2.2.val : ℂ)) *
        contractionCovarianceProduct (jetKernelOneStepCovariance g v.2.2.1.val) v.2.2.2.2.val := by
  have hres := (physicalT3_taggedQuartic_pairs_and_residual_of_childDegrees a tag hlen
    v.2.2.2.1.property).2
  have hfac : (∏ i, (((a.words i).length.factorial : ℕ) : ℂ)) =
      (Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ tag), hlen, if_pos rfl]
    have hrest (i : Fin (n+1)) (hi : i ∈ Finset.univ.erase tag) :
        (((a.words i).length.factorial : ℕ) : ℂ) = (Nat.factorial 2 : ℂ) := by
      rw [hlen, if_neg (Finset.ne_of_mem_erase hi)]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ tag), Finset.card_univ, Fintype.card_fin]
    simp
  have hempty (i : Fin (n+1)) : (subword ([] : SourceWord) v.1 i).length = 0 := rfl
  rw [physicalT3PlaneVertexFactor, physicalT3_correctionChannel_eq_selected_of_allPairs _ _ _ _ hres]
  simp only [physicalT3CutoffVertexFactor, hempty, jetKernelOneStepDatumNormalization, hfac,
    List.length_nil, Nat.factorial_zero, Nat.cast_one, mul_one, Finset.prod_const_one]
  have h24 : (Nat.factorial 4 : ℂ) ≠ 0 := by norm_num
  field_simp

/-- On the native degree-four datum with one quartic child and (n)
quadratic children, the original masked weight is exactly its mixed tag
monomial times the untagged weight. No evaluation at an infinite cut is
needed to extract this coefficient. -/
theorem physicalT3_taggedQuartic_weight_of_childDegrees
    {n q : ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (tag : Fin (n+1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (P J : Raw)
    (α : Fin 4 → JetLeg) (x : Fin 4 → Pt) (u z : ℂ) :
    let U (u z : ℂ) : SourceWord → Raw := fun _ k b y =>
      (if k = 4 then u * P k b y else 0) + (if k = 2 then z * J k b y else 0)
    physicalT3ProductionVertexWeight mask g (U u z) α x v =
      (u * z^n) * physicalT3ProductionVertexWeight mask g (U 1 1) α x v := by
  intro U
  let tagWeight (i : Fin (n+1)) := if i = tag then u else z
  let B (u z : ℂ) := sourceRGRawMaskedInput a mask (fun i => U u z (subword [] v.1 i))
  have hB (i : Fin (n+1)) (b : Fin (a.words i).length → JetLeg)
      (y : Fin (a.words i).length → Pt) :
      B u z i b y = tagWeight i * B 1 1 i b y := by
    unfold B sourceRGRawMaskedInput
    split_ifs with hm
    · by_cases hi : i = tag <;> simp [U, tagWeight, hlen, hi]
    · simp
  have htag : (∏ i, tagWeight i) = u * z^n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ tag)]
    have hr (i : Fin (n+1)) (hi : i ∈ Finset.univ.erase tag) : tagWeight i = z :=
      if_neg (Finset.ne_of_mem_erase hi)
    rw [Finset.prod_congr rfl hr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ tag), Finset.card_univ, Fintype.card_fin]
    simp [tagWeight]
  have hInput (occ : Fin (q+q+4) → JetLeg × Pt) :
      jetKernelOneStepInputProduct a (B u z) occ =
        (u * z^n) * jetKernelOneStepInputProduct a (B 1 1) occ := by
    unfold jetKernelOneStepInputProduct
    simp_rw [hB]
    rw [Finset.prod_mul_distrib, htag]
  unfold physicalT3ProductionVertexWeight
  change _ * (_ * (jetKernelOneStepInputProduct a (B u z) _ * _)) =
    (u * z^n) * (_ * (_ * (jetKernelOneStepInputProduct a (B 1 1) _ * _)))
  rw [hInput]
  ring

/-- Extract the mixed monomial at a finite internal section of the
native correction. The displayed untagged value is its coefficient
on this canonical datum, with the same mask and receiving coordinate. -/
theorem physicalT3_taggedQuartic_finiteContraction_of_childDegrees
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (S : Finset (Fin (q+q) → JetLeg × Pt)) (tag : Fin (n+1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (P J : Raw)
    (α : Fin 4 → JetLeg) (x : Fin 4 → Pt) (u z : ℂ) :
    let U (u z : ℂ) : SourceWord → Raw := fun _ k b y =>
      (if k = 4 then u * P k b y else 0) + (if k = 2 then z * J k b y else 0)
    physicalT3FiniteNativeContraction a [] S mask g (U u z) α x =
      (u * z^n) * physicalT3FiniteNativeContraction a [] S mask g (U 1 1) α x := by
  intro U
  have heven (i : Fin (n+1)) : Even (a.words i).length := by
    rw [hlen]
    split_ifs <;> decide
  rw [physicalT3FiniteNativeContraction_eq_productionSum a heven,
    physicalT3FiniteNativeContraction_eq_productionSum a heven,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ =>
    physicalT3_taggedQuartic_weight_of_childDegrees v tag hlen mask g P J α x u z

/-- The reference ordering for two compensators on the first white
leg. Internal black labels are zero and one and internal white labels
are two and three, so the chain selects the diagonal pairings. -/
theorem physicalT3_whiteTwoCompensator_reference_order :
    let e : Equiv.Perm (Fin 8) :=
      Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 6 * Equiv.swap 3 7 * Equiv.swap 5 7
    List.ofFn e = [4,2,6,7,0,3,1,5] ∧ (e.sign : ℂ) * pairNormalization 2 = 1 := by
  intro e
  refine ⟨by decide, ?_⟩
  norm_num [e, Equiv.Perm.sign_swap, pairNormalization, Units.val_mul, Int.cast_mul]

end TiltedIsing.Impl.RG.Packet3

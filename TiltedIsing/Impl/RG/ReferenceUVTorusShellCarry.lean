-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedCharge
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # The empty-covariance shell selects exactly the carry -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem markedTree_zero_covariance
    {V : Type*} [Fintype V] [LinearOrder V] {m d t : ℕ}
    (hm : 0 < m) (A : GaussianOccurrenceFamily V (m+m+t))
    (E : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    gaussianMarkedTreeCoefficient A id id E
      (0 : Matrix (Fin m) (Fin m) ℂ) u = 0 := by
  classical
  unfold gaussianMarkedTreeCoefficient
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro H _
  simp only [Matrix.submatrix_id_id]
  by_cases hs : S.toList.length = 0
  · haveI : Nonempty (Fin (m-S.toList.length)) := ⟨⟨0, by omega⟩⟩
    have he (z : S → ℝ) : wickResidualMatrix S A.blackVertex A.whiteVertex
        (0 : Matrix (Fin m) (Fin m) ℂ) z H = 0 := by
      ext i j
      simp [wickResidualMatrix]
    simp [he]
  · haveI : Nonempty (Fin S.toList.length) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
    rw [jetKernelOneStep_history_covariance_prod]
    have hz : (∏ _ : Fin S.toList.length, (0 : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0,Nat.pos_of_ne_zero hs⟩ : Fin S.toList.length)) rfl
    simp only [Matrix.zero_apply, hz, mul_zero, zero_mul, zero_smul, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- At zero covariance only placements without integrated fields
contribute. That part of the placed spatial cumulant is independent
of the integrated band. -/
theorem referenceUV_torusPlacedCumulant_coord_emptyBand
    {b d t : ℕ} [Nonempty (Fin b)] {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (s : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (f i))
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ)
    (u : Finset (Fin (2*d))) :
    let D := fun p : ℕ => (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(p : ℤ)) M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)))
    letI : Decidable (∀ i j, (κ i j).isSome) := Classical.propDecidable _
    D 0 = if ∀ i j, (κ i j).isSome then D s else 0 := by
  classical
  intro D
  let role := referenceUV_torusPlacedRole β κ
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · let m := firstTreeRoleCount role .fastBlack
    let σ := firstTreeBalancedRoleEnum role hb
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let B := fun j : Fin m => slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.castAdd m j))
    let W := fun j : Fin m => slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd m j))
    let E := fun j : Fin (firstTreeRoleCount role .external) =>
      let z := slot (Fin.natAdd (m+m) j)
      (κ z.1 z.2).elim 0 e
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let C := fun p : ℕ => referenceUV_torusOccurrenceCovariance L hL M h p
      (fun j => (β (B j).1 (B j).2).1) (fun j => (β (W j).1 (W j).2).1)
      (fun j => x (B j).1 (.inl (B j).2)) (fun j => x (W j).1 (.inl (W j).2))
    have hD (p : ℕ) : D p = gaussianMarkedTreeCoefficient A id id E (C p) u :=
      referenceUV_torusPlacedCumulant_eq_markedTree_of_balanced L hL M h p β κ e heven hb x u
    have hsum : (∑ i, (f i - (referenceUV_placedSlots κ i).card)) = 2*m :=
      referenceUV_torusPlaced_sum_capacity β κ hb
    split_ifs with hr
    · have hS (i : Fin b) : referenceUV_placedSlots κ i = Finset.univ := by
        ext j
        simp [referenceUV_placedSlots, hr]
      simp only [hS, Finset.card_univ, Fintype.card_fin, Nat.sub_self, Finset.sum_const_zero] at hsum
      have hm : m = 0 := by omega
      haveI : IsEmpty (Fin m) := Fin.isEmpty_iff.mpr hm
      rw [hD, hD, Subsingleton.elim (C 0) (C s)]
    · push Not at hr
      obtain ⟨i,j,hj⟩ := hr
      have hcard : (referenceUV_placedSlots κ i).card < f i := by
        have hs : referenceUV_placedSlots κ i ⊂ (Finset.univ : Finset (Fin (f i))) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hj ?_⟩
          have hj' : j ∈ referenceUV_placedSlots κ i := h.symm ▸ Finset.mem_univ j
          exact (Finset.mem_filter.mp hj').2
        simpa using Finset.card_lt_card hs
      have hm : 0 < m := by
        have hle : f i - (referenceUV_placedSlots κ i).card ≤ ∑ i, (f i - (referenceUV_placedSlots κ i).card) :=
          Finset.single_le_sum (f := fun i => f i - (referenceUV_placedSlots κ i).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hC : C 0 = 0 := by
        ext i j
        simp [C, referenceUV_torusOccurrenceCovariance, referenceUV_spatialBand]
      rw [hD, hC]
      exact markedTree_zero_covariance hm A E u
  · have hD (p : ℕ) : D p = 0 := by
      unfold D
      rw [referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced L hL M h p β κ e x hb, map_zero]
    simp [hD]

/-- At equal scales the finite Fourier-generator band covariance
vanishes on its entire common carrier. -/
theorem referenceUV_bandCovariance_self (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ) :
    referenceUV_bandCovariance L hL h h M = 0 := by
  simp [referenceUV_bandCovariance]

/-- Subtracting the empty-shell pushforward removes the carry before
taking variation. The incoming coefficient product and the retained
position map are the same in the two terms. -/
theorem referenceUV_torusPlacedPushforward_sub_emptyBand
    {b d t : ℕ} [Nonempty (Fin b)] {f q : Fin b → ℕ}
    {Y : Type*} [MeasurableSpace Y]
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h k : ℤ) (s : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (f i)) (u : Finset (Fin (2*d)))
    (τ : VectorMeasure (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    (keep : (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → Y) :
    let D (a b : ℤ) x := (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL a b M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)))
    let C := ContinuousLinearMap.mul ℝ ℂ
    let P := ((τ.withDensity (D h (h+(s : ℤ))) C)).map keep
    letI : Decidable (∀ i j, (κ i j).isSome) := Classical.propDecidable _
    P - (τ.withDensity (D k k) C).map keep =
      if ∀ i j, (κ i j).isSome then 0 else P := by
  classical
  intro D C P
  have hD (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) :
      D k k x = if ∀ i j, (κ i j).isSome then D h (h+(s : ℤ)) x else 0 := by
    have ht := referenceUV_torusPlacedCumulant_coord_emptyBand L hL M h s β κ e heven x u
    dsimp only at ht
    by_cases hall : ∀ i j, (κ i j).isSome <;>
      simpa only [D, Nat.cast_zero, add_zero, referenceUV_bandCovariance_self, hall,
        if_true, if_false] using ht
  split_ifs with hall
  · have hd : D k k = D h (h + (s : ℤ)) :=
      funext fun x => (hD x).trans (if_pos hall)
    rw [hd, show (τ.withDensity (D h (h + (s : ℤ))) C).map keep = P from rfl, sub_self]
  · have hd : D k k = 0 := funext fun x => (hD x).trans (if_neg hall)
    simp [hd, VectorMeasure.withDensity_zero]

end TiltedIsing.Impl.RG

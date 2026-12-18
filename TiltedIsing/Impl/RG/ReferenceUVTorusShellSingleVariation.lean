-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarry
public import TiltedIsing.Impl.RG.ReferenceUVShellDimension
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementCount
import Mathlib.Tactic

/-! # Bounding a single incoming block in the torus shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem oneVertex_tree_sum_le
    {m : ℕ} (b w : Fin m → Fin 1) {c : ℝ≥0∞} (hc : 0 ≤ c) :
    (∑ S ∈ wickSpanningTrees (V := Fin 1),
      ∑ _ ∈ compatibleContractionHistories S.toList b w, c) ≤ c := by
  classical
  calc
    _ ≤ ∑ S ∈ ({∅} : Finset (Finset (ForestPair (Fin 1)))),
        ∑ _ ∈ compatibleContractionHistories S.toList b w, c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        have h := wickSpanningTrees_card hS
        have h0 : S.card = 0 := by simpa using h
        simpa only [Finset.mem_singleton] using Finset.card_eq_zero.mp h0
      · intro S _ _
        exact Finset.sum_nonneg fun _ _ => hc
    _ ≤ c := by
      simp only [Finset.sum_singleton]
      rw [show (∅ : Finset (ForestPair (Fin 1))).toList = [] from Finset.toList_eq_nil.mpr rfl]
      let A := compatibleContractionHistories ([] : List (ForestPair (Fin 1))) b w
      change (∑ _ ∈ A, c) ≤ c
      letI : Subsingleton (ContractionHistory m 0) := inferInstanceAs (Subsingleton Unit)
      have hA : A ⊆ ({Unit.unit} : Finset (ContractionHistory m 0)) := by
        intro x _
        exact Finset.mem_singleton.mpr (Subsingleton.elim x Unit.unit)
      calc
        _ ≤ ∑ _ ∈ ({Unit.unit} : Finset (ContractionHistory m 0)), c :=
          Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => hc
        _ = _ := Finset.sum_singleton _ _

/-- The Gram estimate for a single incoming block uses one determinant
of order equal to the number of integrated pairs. -/
theorem referenceUV_torusSinglePlacement_steinerVariation_le
    {d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (r' q' f' : Fin 1 → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let m := firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (β i) M h n (j i)
    let K := referenceUV_torusCoefficient (r := r' 0) L hL v (χ 0) (β 0) M h n (j 0)
    let D := fun (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL (h-1) h M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
        (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂K.variation) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^m) := by
  intro m E μ K D keep ν
  have ht := referenceUV_torusShellPlacement_steinerVariation_le (s := 0)
    L hL hL₁ M h hh hM n v hv r' q' f' χ β j κ e t u b a heven hc δ hδ η hη
  dsimp only at ht
  simp only [Nat.zero_add, Fin.prod_univ_one, pow_zero, mul_one, Nat.sub_zero] at ht
  refine ht.trans ((oneVertex_tree_sum_le _ _ zero_le).trans_eq ?_)
  let W (i : Fin 1) := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
    (referenceUV_torusCoefficient (r := r' i) L hL v (χ i) (β i) M h n (j i)).variation
  have hprod : (∏ i : Fin 1, W i) = W 0 := Fin.prod_univ_one W
  change ((∏ i : Fin 1, W i) * (volume : Measure (ReferenceUVSquareTorus L)) Set.univ) *
    ENNReal.ofReal ((1000 * (2 : ℝ)^h)^m) = _
  rw [hprod]
  change W 0 * _ * _ = _ * W 0 * _
  ac_rfl

/-- The outgoing exterior factorial cancels the labeling of each
retained set. The color projection leaves one outgoing coloring for
each placement. -/
theorem referenceUV_torusSinglePlacement_sum_colors
    {t : ℕ} {f : Fin 1 → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (w : Finset (Fin (f 0)) → ℝ≥0∞) :
    let P := ∀ i : Fin 1, Fin (f i) → Option (Fin t)
    letI : DecidablePred (fun κ : P => referenceUV_hasUniquePlacementLabels κ) := Classical.decPred _
    let V (κ : P) (α : Fin t → Bool × Bool) :=
      if hk : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hk
        if ∀ l, α l = β (e l).1 (e l).2.val then w (referenceUV_placedSlots κ 0) else 0
      else 0
    (∑ κ : P, ∑ α : Fin t → Bool × Bool, V κ α) =
      (t.factorial : ℝ≥0∞) * ∑ s ∈ (Finset.univ : Finset (Fin (f 0))).powersetCard t, w s := by
  classical
  intro P V
  have hV (κ : P) : (∑ α : Fin t → Bool × Bool, V κ α) =
      if referenceUV_hasUniquePlacementLabels κ then w (referenceUV_placedSlots κ 0) else 0 := by
    unfold V
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dif_pos hk, ite_eq_left hk]
      let e := referenceUV_placedSlotEquiv κ hk
      let α₀ : Fin t → Bool × Bool := fun l => β (e l).1 (e l).2.val
      have he (α : Fin t → Bool × Bool) :
          (∀ l, α l = β (e l).1 (e l).2.val) ↔ α = α₀ :=
        ⟨funext, fun h l => congrFun h l⟩
      simp [he, e]
    · simp [hk]
  simp_rw [hV]
  rw [← Finset.sum_filter]
  let A := {κ : P // referenceUV_hasUniquePlacementLabels κ}
  have hs : (∑ κ : A, w (referenceUV_placedSlots κ.val 0)) =
      ∑ κ : P with referenceUV_hasUniquePlacementLabels κ, w (referenceUV_placedSlots κ 0) := by
    rw [← Finset.sum_subtype_eq_sum_filter
      (p := fun κ : P => referenceUV_hasUniquePlacementLabels κ) (fun κ => w (referenceUV_placedSlots κ 0)),
      Finset.subtype_univ]
  rw [← hs]
  have hp := referenceUV_sum_placements_eq_factorial (t := t) (fun s : ∀ i : Fin 1, Finset (Fin (f i)) => w (s 0))
  rw [hp]
  congr 1
  let e := Equiv.piUnique (fun i : Fin 1 => Finset (Fin (f i)))
  refine Finset.sum_nbij e ?_ ?_ ?_ ?_
  · intro s hs
    simpa [e, Equiv.piUnique, Finset.mem_powersetCard, Fin.sum_univ_one] using hs
  · intro a ha b hb he
    exact e.injective he
  · intro s hs
    refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
    have hval : (e.symm s) 0 = s := e.apply_symm_apply s
    simpa [Finset.mem_powersetCard, Fin.sum_univ_one, hval] using hs
  · intro s hs
    rfl

/-- After subtracting the empty shell, an unbalanced placement or
a placement that retains every occurrence contributes zero. Every
remaining placement pays the Gram constant once per integrated pair. -/
theorem referenceUV_torusSinglePlacement_increment_le
    {d t q : ℕ} [Nonempty (Fin t ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (r' q' f' : Fin 1 → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin t))
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (σ : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin t → Fin (2*d)) (a : Fin t ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (β i) M h n (j i)
    let K := referenceUV_torusCoefficient (r := r' 0) L hL v (χ 0) (β 0) M h n (j 0)
    let D (k l : ℤ) (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL k l M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e σ
    let ν (k l : ℤ) := ((referenceUV_coefficientProduct μ).withDensity (D k l)
      (ContinuousLinearMap.mul ℝ ℂ)).map keep
    letI : Decidable (2 ≤ f' 0-t) := inferInstance
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      (referenceUV_wrappedCoefficientReanchor L a (ν (h-1) h-ν h h)).variation) ≤
      if 2 ≤ f' 0-t then
        (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
          (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂K.variation) *
            ENNReal.ofReal ((Real.sqrt (1000 * (2 : ℝ)^h))^(f' 0-t))
      else 0 := by
  classical
  intro E μ K D keep ν
  have hstep : h-1 + (↑(1 : ℕ) : ℤ) = h := by omega
  have hsub := referenceUV_torusPlacedPushforward_sub_emptyBand L hL M (h-1) h 1
    β κ E heven u (referenceUV_coefficientProduct μ) keep
  dsimp only at hsub
  rw [hstep] at hsub
  by_cases hall : ∀ i j, (κ i j).isSome
  · have hs : ν (h-1) h-ν h h = 0 := by rw [ite_eq_left hall] at hsub; exact hsub
    simp only [hs, map_zero, VectorMeasure.variation_zero, lintegral_zero_measure, zero_le]
  · have hs : ν (h-1) h-ν h h = ν (h-1) h := by rw [ite_eq_right hall] at hsub; exact hsub
    rw [hs]
    let role := referenceUV_torusPlacedRole β κ
    by_cases hc : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · have ht := referenceUV_torusSinglePlacement_steinerVariation_le L hL hL₁ M h hh hM n v hv
        r' q' f' χ β j κ e σ u b a heven hc δ hδ η hη
      have hslots : (referenceUV_placedSlots κ 0).card = t := by
        have he := Fintype.card_congr e
        simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe, Fin.sum_univ_one] using he.symm
      have hcapacity := referenceUV_torusPlaced_sum_capacity β κ hc
      rw [Fin.sum_univ_one, hslots] at hcapacity
      have hproper : t < f' 0 := by
        push Not at hall
        obtain ⟨i,j,hj⟩ := hall
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        have hne : referenceUV_placedSlots κ 0 ≠ Finset.univ := by
          intro hne
          have hj' : j ∈ referenceUV_placedSlots κ 0 := hne.symm ▸ Finset.mem_univ j
          exact hj (Finset.mem_filter.mp hj').2
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _,hne⟩)
        simpa only [hslots, Finset.card_univ, Fintype.card_fin] using hlt
      have htwo : 2 ≤ f' 0-t := by omega
      rw [ite_eq_left htwo]
      have hp : (Real.sqrt (1000 * (2 : ℝ)^h))^(f' 0-t) =
          (1000 * (2 : ℝ)^h)^(firstTreeRoleCount role .fastBlack) := by
        rw [hcapacity, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hp]
      exact ht
    · have hd : D (h-1) h = 0 := by
        funext x
        have hz := referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced L hL M (h-1) 1 β κ E x hc
        rw [hstep] at hz
        unfold D
        simp only [hz, map_zero, Pi.zero_apply]
      simp [ν, hd, VectorMeasure.withDensity_zero]

/-- A uniform numerical majorant for the cost of reserving one
contracted pair. The bound follows by keeping the degree-two term
in `(1/5 + 4/5)^(f+2)`. -/
theorem referenceUV_linearShell_pairReserve_le (f : ℕ) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hsmall : a+τ ≤ 4/5) :
    (∑ i ∈ Finset.range (f+1), ((f+2).choose (i+2) : ℝ) * a^(f-i) * τ^(i+2)) ≤
      25 * τ^2 := by
  have hone : (∑ k ∈ Finset.range (f+3),
      (1/5 : ℝ)^k * (4/5 : ℝ)^(f+2-k) * ((f+2).choose k : ℝ)) = 1 := by
    rw [← add_pow, show (1/5 : ℝ) + 4/5 = 1 by norm_num, one_pow]
  have hj : (1/5 : ℝ)^2 * (4/5 : ℝ)^f * ((f+2).choose 2 : ℝ) ≤ 1 := by
    have hs := Finset.single_le_sum
      (f := fun k => (1/5 : ℝ)^k * (4/5 : ℝ)^(f+2-k) * ((f+2).choose k : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (show 2 < f+3 by omega))
    rw [hone] at hs
    simpa only [Nat.add_sub_cancel] using hs
  have hchoose : ((f+2).choose 2 : ℝ) * (4/5 : ℝ)^f ≤ 25 := by
    nlinarith [show (1/5 : ℝ)^2 = 1/25 by norm_num]
  calc
    _ ≤ ((f+2).choose 2 : ℝ) * τ^2 * (a+τ)^f :=
      referenceUV_linearShell_binomial_reserve f a τ ha hτ
    _ ≤ ((f+2).choose 2 : ℝ) * τ^2 * (4/5 : ℝ)^f := by gcongr
    _ = (((f+2).choose 2 : ℝ) * (4/5 : ℝ)^f) * τ^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hchoose (sq_nonneg _)

end TiltedIsing.Impl.RG

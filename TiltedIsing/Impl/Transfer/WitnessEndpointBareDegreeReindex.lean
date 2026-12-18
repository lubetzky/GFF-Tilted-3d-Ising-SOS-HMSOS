-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedComparison
import Mathlib.Tactic

/-! # Degree reindexing of the signed marked bare-shell sum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sum_marked_words_by_length
    {L I E : Type*} [Fintype L] [DecidableEq L] [Fintype I] [AddCommMonoid E] [Module ℂ E]
    (m : ℕ) (word : I → List L) (c : I → ℂ)
    (hlen : ∀ i, (word i).length ≤ m) (H : List L → E) (hH : H [] = 0) :
    (∑ z ∈ Finset.univ.image word, (∑ i, if word i = z then c i else 0) • H z) =
      ∑ l : Fin m, ∑ z : Fin (l.val + 1) → L,
        (∑ i, if word i = List.ofFn z then c i else 0) • H (List.ofFn z) := by
  let B := Σ l : Fin m, Fin (l.val + 1) → L
  let f (b : B) := List.ofFn b.2
  let F (z : List L) := (∑ i, if word i = z then c i else 0) • H z
  have hf : Function.Injective f := by
    intro a b h
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    have hij : i = j := Fin.ext (by
      have hh := congrArg List.length h
      dsimp only [f] at hh
      simp only [List.length_ofFn] at hh
      omega)
    subst j
    have hxy : x = y := List.ofFn_injective h
    subst y
    rfl
  have hsub : (Finset.univ.image word).erase [] ⊆ (Finset.univ : Finset B).image f := by
    intro z hz
    obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    have hzpos : 0 < z.length := List.length_pos_iff_ne_nil.mpr hne
    have hzm : z.length ≤ m := hi ▸ hlen i
    let l : Fin m := ⟨z.length - 1, by omega⟩
    have hh : l.val + 1 = z.length := by dsimp [l]; omega
    refine Finset.mem_image.mpr ⟨⟨l, z.get ∘ Fin.cast hh⟩, Finset.mem_univ _, ?_⟩
    change List.ofFn (z.get ∘ Fin.cast hh) = z
    refine (List.ofFn_inj'.mpr (Fin.sigma_eq_of_eq_comp_cast hh rfl)).trans
      (List.ofFn_get z)
  have hz : F [] = 0 := by simp only [F, hH, smul_zero]
  have herase : (∑ z ∈ (Finset.univ.image word).erase [], F z) =
      ∑ z ∈ Finset.univ.image word, F z := by
    by_cases h : [] ∈ Finset.univ.image word
    · simpa only [hz, add_zero] using (Finset.sum_erase_add _ F h)
    · rw [Finset.erase_eq_of_notMem h]
  change (∑ z ∈ Finset.univ.image word, F z) = ∑ l, ∑ z, F (List.ofFn z)
  rw [← herase, ← show (∑ b : B, F (f b)) = ∑ l, ∑ z, F (List.ofFn z) from
    Fintype.sum_sigma _]
  rw [← Finset.sum_image (fun a _ b _ hab => hf hab)]
  apply Finset.sum_subset hsub
  intro z hzf hznot
  have hne : z ≠ [] := by
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hzf
    intro h
    have hh := congrArg List.length (hb.trans h)
    simp [f] at hh
  have hout : z ∉ Finset.univ.image word := fun h =>
    hznot (Finset.mem_erase.mpr ⟨hne, h⟩)
  have hc : (∑ i, if word i = z then c i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => hout (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
  simp only [F, hc, zero_smul]

/-- Group the positive-length root rows by the length of the signed
word. In a connected order with an ordinary vertex, a scalar input
vanishes and the empty word can be dropped (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareGroupedRoot_eq_degreeSum
    {T : RGTorusShape} {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (H : List (JetLeg × Q[torusFirstStepModePeriodLattice T]) → E) (hH : H [] = 0) :
    let coeff := witnessBareSiteCoefficient y rB rW out Y
    (∑ z ∈ Finset.univ.image (witnessBareSiteWord out),
      (∑ i, if witnessBareSiteWord out i = z then coeff i else 0) • H z) =
      ∑ l : Fin (2 * k), ∑ z : Fin (l.val + 1) → JetLeg × Q[torusFirstStepModePeriodLattice T],
        (∑ i, if witnessBareSiteWord out i = List.ofFn z then coeff i else 0) • H (List.ofFn z) := by
  intro coeff
  refine sum_marked_words_by_length (2 * k) (witnessBareSiteWord out) coeff ?_ H hH
  intro i
  unfold witnessBareSiteWord
  split_ifs
  · simpa only [List.length_ofFn, Fintype.card_fin] using Finset.card_le_univ i.1
  · exact Nat.zero_le _

set_option backward.isDefEq.respectTransparency false in
/-- In a mixed shell term the ordinary slots have their actual chart
coefficients at absolute quotient coordinates. Each site-word origin
cancels against its volume factor, and the only remaining coefficient
factor at that slot is the ordered-word factorial. The identity applies
with different charts at different vertices, including the discrepancy
chart (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareOrdinarySlots_eq_degreeSum
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype Q[Γ]] {d r : ℕ}
    {M E : Type*} [Fintype M] [AddCommMonoid E] [Module ℂ E]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : Fin r → FiniteVolumeJetChart Γ) (hu : ∀ j, WitnessGridChartBalanced (u j))
    (markedWord : M → List (JetLeg × Q[Γ]))
    (H : (Fin r → List (JetLeg × Q[Γ])) → E) :
    let O := FiniteVolumeBBFSiteWordIndex Γ d
    let word : O ⊕ M → List (JetLeg × Q[Γ]) :=
      Sum.elim finiteVolumeBBFSiteWord markedWord
    let ordinary (j : Fin r) : O ⊕ M → ℂ := Sum.elim
      (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s (u j))
        (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))) (fun _ => 0)
    (∑ v : Fin r → O ⊕ M, (∏ j, ordinary j (v j)) • H (word ∘ v)) =
      ∑ k : Fin r → Fin (2 * d), ∑ z : (j : Fin r) → Fin ((k j).val + 2) → JetLeg × Q[Γ],
        (∏ j, (((k j).val + 2).factorial : ℂ)⁻¹ *
          finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u j) (k j).val
            (fun i => decide ((z j i).1.1.val % 2 = 0)) (fun i => (z j i).1)
            (fun i => (z j i).2)) • H (fun j => List.ofFn (z j)) := by
  intro O word ordinary
  let f (v : Fin r → O) : Fin r → O ⊕ M := Sum.inl ∘ v
  have hf : Function.Injective f := fun a b h =>
    funext fun j => Sum.inl.inj (congrFun h j)
  let F (v : Fin r → O ⊕ M) := (∏ j, ordinary j (v j)) • H (word ∘ v)
  have hrestrict : (∑ v, F v) = ∑ v : Fin r → O, F (f v) := by
    rw [← Finset.sum_image (fun a _ b _ hab => hf hab)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have he : ∃ j, ∃ a : M, v j = Sum.inr a := by
      by_contra! h
      have hslt (j : Fin r) : ∃ a : O, v j = Sum.inl a := by
        cases hj : v j with
        | inl a => exact ⟨a, rfl⟩
        | inr a => exact (h j a hj).elim
      choose a ha using hslt
      apply hv
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (funext ha).symm⟩
    obtain ⟨j, a, hj⟩ := he
    have hz : ordinary j (v j) = 0 := by rw [hj]; rfl
    have hp : (∏ j, ordinary j (v j)) = 0 :=
      Finset.prod_eq_zero (f := fun j => ordinary j (v j)) (Finset.mem_univ j) hz
    simp only [F, hp, zero_smul]
  let D := Σ k : Fin r → Fin (2 * d), (j : Fin r) → Fin ((k j).val + 2) → JetLeg × Q[Γ]
  let e : D ≃ (Fin r → O) :=
    { toFun := fun v j => ⟨v.1 j, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (v.2 j)⟩
      invFun := fun v => ⟨fun j => (v j).1,
        fun j => finiteVolumeBBFSiteWordCoordinates Γ _ (v j).2⟩
      left_inv := by
        intro v
        exact Sigma.ext rfl (heq_of_eq (funext fun j => Equiv.apply_symm_apply _ _))
      right_inv := by
        intro v
        exact funext fun j => congrArg (Sigma.mk (v j).1) (Equiv.symm_apply_apply _ _) }
  change (∑ v, F v) = _
  rw [hrestrict, ← e.sum_comp (fun v => F (f v)), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro z _
  let c (j : Fin r) := (((k j).val + 2).factorial : ℂ)⁻¹ *
    finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u j) (k j).val
      (fun i => decide ((z j i).1.1.val % 2 = 0)) (fun i => (z j i).1) (fun i => (z j i).2)
  have hc (j : Fin r) : ordinary j (f (e ⟨k, z⟩) j) = c j := by
    let a := e ⟨k, z⟩ j
    have h := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s (u j) a
    change ordinary j (Sum.inl a) =
      (((k j).val + 2).factorial : ℂ)⁻¹ *
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u j) (k j).val
          (fun i => decide (((finiteVolumeBBFSiteWordCoordinates Γ _ a.2) i).1.1.val % 2 = 0))
          (fun i => ((finiteVolumeBBFSiteWordCoordinates Γ _ a.2) i).1)
          (fun i => ((finiteVolumeBBFSiteWordCoordinates Γ _ a.2) i).2) at h
    rw [show finiteVolumeBBFSiteWordCoordinates Γ _ a.2 = z j from
      Equiv.apply_symm_apply _ _] at h
    exact h
  change (∏ j, ordinary j (f (e ⟨k, z⟩) j)) • H (word ∘ f (e ⟨k, z⟩)) =
    (∏ j, c j) • H (fun j => List.ofFn (z j))
  simp only [hc]
  by_cases heven : ∀ j, Even ((k j).val + 2)
  · have hw : word ∘ f (e ⟨k, z⟩) = fun j => List.ofFn (z j) := by
      funext j
      change finiteVolumeBBFSiteWord (e ⟨k, z⟩ j) = _
      change (if Even ((k j).val + 2) then List.ofFn
        (finiteVolumeBBFSiteWordCoordinates Γ _ ((e ⟨k, z⟩) j).2) else []) = _
      rw [ite_eq_left (heven j)]
      exact congrArg List.ofFn (Equiv.apply_symm_apply (finiteVolumeBBFSiteWordCoordinates Γ _) _)
    rw [hw]
  · push Not at heven
    obtain ⟨j, hj⟩ := heven
    have hbal : ¬ InfraredBalancedLabels (fun i => (z j i).1.1) := by
      intro hb
      obtain ⟨a, ha⟩ := infraredBalancedLabels_even _ hb
      exact hj ⟨a, by omega⟩
    have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs (u j)).mp
      (hu j) _ _ hbal (fun i => (z j i.succ).2 - (z j 0).2)
    have hzero : c j = 0 := by simp [c, finiteVolumeBBFPhysicalInput, hz]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, zero_smul, zero_smul]

end TiltedIsing.Impl.Transfer

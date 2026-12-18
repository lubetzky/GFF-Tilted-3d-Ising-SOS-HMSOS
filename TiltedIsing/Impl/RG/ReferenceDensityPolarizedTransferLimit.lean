-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityPhysicalCycleLimits
import TiltedIsing.Impl.RG.ReferenceDensityFourierLoopLabels
import TiltedIsing.Impl.RG.ReferenceDensityCycleWeightBound
import Mathlib.Tactic

/-! # Transfer sums for the full polarized coefficient -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private def transferDegree {m r : ℕ} (i : Fin m ⊕ₗ Fin r) : ℕ :=
  match i with
  | .inl _ => 1
  | .inr _ => 2

private def transferChirality {m r : ℕ} (χ : Fin m → Bool)
    (v : Fin m ⊕ₗ Fin r) : Fin (transferDegree v) → Bool :=
  match v with
  | .inl i => fun _ => χ i
  | .inr _ => fun k => decide (k.val = 0)

private def transferMomentum {m r : ℕ} (p : Fin m → ℤ × ℤ) (t : Fin r → ℤ × ℤ)
    (v : Fin m ⊕ₗ Fin r) : Fin (transferDegree v) → ℤ × ℤ :=
  match v with
  | .inl i => fun _ => p i
  | .inr i => fun k => if k.val = 0 then t i else -t i

/-- The weight with the individual source labels and the interaction
transfers selected, before multiplying by the test and potential values. -/
noncomputable def referenceDensityTorusSelectedTransferWeight
    (L : ℝ) (hL : 0 < L) (N : ℕ) {m r : ℕ}
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (t : Fin r → ℤ × ℤ) : ℂ :=
  referenceDensityTorusGroupedWickWeight L hL N transferDegree
    (transferChirality χ) (transferMomentum p t)

/-- The exact fixed-transfer summand of a polarized coefficient has zero
ultraviolet limit at source order at least three with nonzero external transfer. -/
theorem referenceDensityTorusSelectedTransferWeight_tendsto_zero
    (L : ℝ) (hL : 0 < L) {m r : ℕ} (hm : 3 ≤ m)
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (t : Fin r → ℤ × ℤ)
    (s : Fin m) (hs : p s ≠ 0) :
    Tendsto (fun N => referenceDensityTorusSelectedTransferWeight L hL N χ p t)
      atTop (𝓝 0) := by
  let V := Fin m ⊕ₗ Fin r
  let degree : V → ℕ := transferDegree
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let ω (i : Fin q) := transferChirality χ (e.symm i).1 (e.symm i).2
  let u (i : Fin q) := transferMomentum p t (e.symm i).1 (e.symm i).2
  let z : V → Bool := Sum.elim (fun i => decide (p i = 0)) (fun i => decide (t i = 0))
  have hslots : m + 2 * r = q := by
    simp only [q, Fintype.card_sigma, Fintype.card_fin]
    let d : Fin m ⊕ Fin r → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
    have he := Fintype.sum_equiv (ofLex : V ≃ Fin m ⊕ Fin r) degree d (fun i => by
      change Fin m ⊕ Fin r at i
      cases i <;> rfl)
    rw [he, Fintype.sum_sum_type d]
    simp [d] <;> omega
  have hz (i : Fin q) : z (owner i) = decide (u i = 0) := by
    have hmark (a : Σ v, Fin (degree v)) :
        z a.1 = decide (transferMomentum p t a.1 a.2 = 0) := by
      rcases a with ⟨v, k⟩
      change Fin m ⊕ Fin r at v
      cases v with
      | inl j => by_cases hp : p j = 0 <;> simp [z, transferMomentum, hp]
      | inr j => by_cases hk : k.val = 0 <;> simp [z, transferMomentum, hk]
    exact hmark (e.symm i)
  let i := e ⟨Sum.inl s, ⟨0, by change 0 < 1; omega⟩⟩
  have hi : u i ≠ 0 := by
    dsimp only [u, i]
    rw [e.symm_apply_apply]
    exact hs
  have ht := referenceDensityTorusConnectedWick_tendsto_zero L hL hm hslots owner ω u
    z hz i hi
  dsimp only at ht
  have h := ht.const_mul (referenceDensityPairedOccurrenceFamily owner).wickSign
  rw [mul_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  unfold referenceDensityTorusSelectedTransferWeight referenceDensityTorusGroupedWickWeight
  dsimp only
  congr 1
  exact referenceDensityConnectedWick_eq_grouped owner
    (fun i => referenceDensityTorusDensityMatrix L hL N (ω i) (u i))
    (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)

private theorem finiteTransferSum_eq_tsum
    {A : Type*} {r : ℕ} (S : Finset A) (F : (Fin r → A) → ℂ) :
    (∑ p : Fin r → {a // a ∈ S}, F (fun i => (p i).val)) =
      ∑' p : Fin r → A, if ∀ i, p i ∈ S then F p else 0 := by
  let T := Fintype.piFinset (fun _ : Fin r => S)
  have hT (p : Fin r → A) : p ∈ T ↔ ∀ i, p i ∈ S := Fintype.mem_piFinset
  rw [tsum_eq_sum (s := T) (fun p hp => ite_eq_right (hp ∘ (hT p).mpr))]
  let he : (Fin r → {a // a ∈ S}) ≃ {p // p ∈ T} :=
    { toFun := fun p => ⟨fun i => (p i).val, (hT _).mpr fun i => (p i).property⟩
      invFun := fun p i => ⟨p.val i, (hT p.val).mp p.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_subtype (p := (· ∈ T)) T (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv he
  intro p
  have hh : ∀ i, (he p).val i ∈ S := (hT _).mp (he p).property
  rw [ite_eq_left hh]
  rfl

/-- Fixed-source and fixed-interaction-order Wick substitution. The
interaction transfers are summed over the actual cutoff difference set,
then dominated convergence passes to the fixed-transfer limit. -/
theorem referenceDensityTorusPolarizedCoefficient_tendsto_zero_of_transferBound
    (L : ℝ) (hL : 0 < L) {m : ℕ} (hm : 3 ≤ m)
    (J : Fin m → ReferenceDensityTorusSource)
    (s : Fin m) (hs : ∀ a ∈ J s, a.momentum ≠ 0) (r : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖vHat p‖))
    (hbound : ∀ a : (i : Fin m) → {a // a ∈ J i}, ∃ C : ℝ, ∀ N (t : Fin r → ℤ × ℤ),
      ‖referenceDensityTorusSelectedTransferWeight L hL N
        (fun j => (a j).val.chirality) (fun j => (a j).val.momentum) t‖ ≤ C) :
    Tendsto (fun N => referenceDensityTorusPolarizedCoefficient L hL N vHat J r) atTop (𝓝 0) := by
  let S := (i : Fin m) → {a // a ∈ J i}
  let c := fun a : S => ∏ i, (a i).val.coefficient
  let F N (a : S) (t : Fin r → ℤ × ℤ) :=
    referenceDensityTorusSelectedTransferWeight L hL N
      (fun j => (a j).val.chirality) (fun j => (a j).val.momentum) t
  let v := fun p => (L : ℂ)^2 * vHat p
  let P N := referenceDensityTorusDifferenceSet L hL N
  let W N (a : S) (t : Fin r → ℤ × ℤ) := if ∀ i, t i ∈ P N then F N a t else 0
  have hcut (N : ℕ) : referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      (r.factorial : ℂ)⁻¹ * ∑ a : S, c a * ∑' t, (∏ j, v (t j)) * W N a t := by
    rw [referenceDensityTorusPolarizedCoefficient_eq_grouped L hL N vHat (by omega) J r]
    dsimp only
    let D (i : Fin m ⊕ₗ Fin r) : Type :=
      match i with
      | .inl j => {a // a ∈ J j}
      | .inr _ => {p // p ∈ P N}
    letI : (i : Fin m ⊕ₗ Fin r) → Fintype (D i) := fun i =>
      match i with
      | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
      | .inr _ => inferInstanceAs (Fintype {p // p ∈ P N})
    let E : ((i : Fin m ⊕ₗ Fin r) → D i) ≃ S × (Fin r → {p // p ∈ P N}) :=
      { toFun := fun a => (fun i => a (Sum.inl i), fun j => a (Sum.inr j))
        invFun := fun a i => match i with | .inl j => a.1 j | .inr j => a.2 j
        left_inv := by
          intro a
          funext i
          change Fin m ⊕ Fin r at i
          cases i <;> rfl
        right_inv := fun _ => rfl }
    have he (a : S) : (∑ t : Fin r → {p // p ∈ P N},
        (∏ j, v (t j).val) * F N a (fun j => (t j).val)) =
        ∑' t, (∏ j, v (t j)) * W N a t := by
      rw [finiteTransferSum_eq_tsum (P N) (fun t => (∏ j, v (t j)) * F N a t)]
      apply tsum_congr
      intro t
      simp only [W, mul_ite, mul_zero]
      split_ifs <;> rfl
    simp_rw [← he]
    refine congrArg (fun x : ℂ => (r.factorial : ℂ)⁻¹ * x) ?_
    simp_rw [Finset.mul_sum]
    let H (b : S × (Fin r → {p // p ∈ P N})) :=
      c b.1 * ((∏ j, v (b.2 j).val) * F N b.1 (fun j => (b.2 j).val))
    calc
      _ = ∑ b, H b := by
        apply Fintype.sum_equiv E
        intro a
        let w (i : Fin m ⊕ₗ Fin r) : ℂ :=
          (match (motive := (i : Fin m ⊕ₗ Fin r) → D i → ℂ) i with
          | Sum.inl _ => fun a => a.val.coefficient
          | Sum.inr _ => fun p => v p.val) (a i)
        have hprod : (∏ i, w i) = c (E a).1 * ∏ j, v ((E a).2 j).val := by
          let w' : Fin m ⊕ Fin r → ℂ :=
            Sum.elim (fun i => ((E a).1 i).val.coefficient) (fun j => v ((E a).2 j).val)
          have h (i : Fin m ⊕ₗ Fin r) : w i = w' (ofLex i) := by
            change Fin m ⊕ Fin r at i
            cases i <;> rfl
          rw [Fintype.prod_equiv ofLex w w' h, Fintype.prod_sum_type w']
          rfl
        change (∏ i, w i) * _ = H (E a)
        rw [hprod, mul_assoc]
        rfl
      _ = _ := Fintype.sum_prod_type H
  have hv' : Summable (fun p => ‖v p‖) := by
    simpa only [v, norm_mul] using hv.mul_left ‖(L : ℂ)^2‖
  have hlim (a : S) : Tendsto (fun N => ∑' t, (∏ j, v (t j)) * W N a t) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbound a
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
    have hdim (t : Fin r → ℤ × ℤ) : Tendsto (fun N => W N a t) atTop (𝓝 0) := by
      have ht := referenceDensityTorusSelectedTransferWeight_tendsto_zero L hL hm
        (fun i => (a i).val.chirality) (fun i => (a i).val.momentum) t s (hs _ (a s).property)
      rw [Metric.tendsto_nhds] at ht ⊢
      intro ε hε
      filter_upwards [ht ε hε] with N hN
      dsimp only [W]
      split_ifs
      · exact hN
      · simpa using hε
    have hdom (N : ℕ) (t : Fin r → ℤ × ℤ) : ‖W N a t‖ ≤ C := by
      dsimp only [W]
      split_ifs
      · exact hC N t
      · simpa using hC₀
    simpa using referenceDensityTransferSum_tendsto_of_uniformBound r v hv'
      (fun N t => W N a t) (fun _ => 0) C hdom hdim
  simp_rw [hcut]
  have hsum := tendsto_finsetSum (Finset.univ : Finset S) (fun a _ => (hlim a).const_mul (c a))
  simpa only [mul_zero, Finset.sum_const_zero] using hsum.const_mul ((r.factorial : ℂ)⁻¹)

/-- At each fixed interaction order and volume, the entire polarized
coefficient of source order at least three vanishes in the ultraviolet
limit. The coefficient pairs the full density insertions, including
coincident source positions. -/
theorem referenceDensityTorusPolarizedCoefficient_tendsto_zero
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) {m : ℕ} (hm : 3 ≤ m)
    (J : Fin m → ReferenceDensityTorusSource)
    (s : Fin m) (hs : ∀ a ∈ J s, a.momentum ≠ 0) (r : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖vHat p‖)) :
    Tendsto (fun N => referenceDensityTorusPolarizedCoefficient L hL N vHat J r) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := referenceDensityTorusGroupedWickWeight_uniformBound
    L hL hL₁ (transferDegree (m := m) (r := r))
  apply referenceDensityTorusPolarizedCoefficient_tendsto_zero_of_transferBound L hL hm J s hs r vHat hv
  intro a
  exact ⟨C, fun N t => hC N (transferChirality (fun j => (a j).val.chirality))
    (transferMomentum (fun j => (a j).val.momentum) t)⟩

end TiltedIsing.Impl.RG

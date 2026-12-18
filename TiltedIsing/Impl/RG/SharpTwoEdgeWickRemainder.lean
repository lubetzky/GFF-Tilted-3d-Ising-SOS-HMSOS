-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityPhysicalCycleLimits
import TiltedIsing.Impl.RG.ReferenceDensityCycleWeightBound
import TiltedIsing.Impl.RG.ReferenceDensityFourierLoopLabels
import Mathlib.Tactic

/-! # Removal of the non-paired part of the connected expansion

The argument uses a nonzero external transfer but works for any source
order. At source order two the survivors are the fully paired chains.
-/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- A connected product with nonzero external transfer can survive
the free-current limits only if every cycle is a transposition.
The transfer test propagates through both legs of an interaction. -/
theorem referenceDensityConnectedCycleProduct_paired_of_ne_zero
    {m r q : ℕ} (owner : Fin q → Fin m ⊕ Fin r)
    (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph owner owner σ).Connected)
    {B : Type*} [Fintype B] (block : Fin q → B) (A : B → ℂ)
    (p : Fin q → ℤ × ℤ) (z : Fin m ⊕ Fin r → Bool)
    (hz : ∀ i, z (owner i) = decide (p i = 0))
    (s : Fin q) (hs : p s ≠ 0)
    (hlinear : ∀ i, σ i = i → A (block i) = 0)
    (hpair : ∀ i, σ (σ i) = i → p (σ i) = -p i)
    (hlong : ∀ i, σ (σ i) ≠ i → p i ≠ 0 → A (block i) = 0)
    (hprod : (∏ b, A b) ≠ 0) :
    Function.Involutive σ ∧ ∀ i, σ i ≠ i := by
  have hn (i : Fin q) : A (block i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod _ (Finset.mem_univ _)
  have hzero (i : Fin q) (hi : σ (σ i) ≠ i) : p i = 0 := by
    by_contra hp
    exact hn i (hlong i hi hp)
  have hmark (i : Fin q) : z (owner (σ i)) = z (owner i) := by
    simp only [hz]
    by_cases hi : σ (σ i) = i
    · simp [hpair i hi]
    · have hi' : σ (σ (σ i)) ≠ σ i := fun h => hi (σ.injective h)
      simp [hzero i hi, hzero (σ i) hi']
  have hall := referenceDensityConnectedWick_zeroTransfer_eq_false owner σ z hmark hconn
    (owner s) (by simp [hz, hs])
  refine ⟨fun i => ?_, fun i hi => hn i (hlinear i hi)⟩
  by_contra hi
  simpa [hz, hzero i hi] using hall (owner i)

/-- Sum the terms whose exact cycle partition contains a cycle other
than a pair. In this grouped expansion the cycle limits can be taken
before the finite partition sum. -/
theorem referenceDensityNonPairedWick_tendsto_zero_of_cycleLimits
    {m r q : ℕ} (owner : Fin q → Fin m ⊕ₗ Fin r)
    (p : Fin q → ℤ × ℤ) (z : Fin m ⊕ₗ Fin r → Bool)
    (hz : ∀ i, z (owner i) = decide (p i = 0))
    (s : Fin q) (hs : p s ≠ 0)
    (I : ℕ → Type*) [∀ N, Fintype (I N)]
    (D : (N : ℕ) → Fin q → I N → I N → ℂ) (G : (N : ℕ) → I N → ℂ)
    (A : (S : Setoid (Fin q)) → Quotient S → ℂ)
    (hlim : ∀ (σ : Equiv.Perm (Fin q)) (j : Quotient (Equiv.Perm.SameCycle.setoid σ)),
      Tendsto (fun N => referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} => D N i.val)
        (G N)) atTop (𝓝 (A (Equiv.Perm.SameCycle.setoid σ) j)))
    (hlinear : ∀ (σ : Equiv.Perm (Fin q)) i, σ i = i →
      A (Equiv.Perm.SameCycle.setoid σ) (Quotient.mk _ i) = 0)
    (hpair : ∀ (σ : Equiv.Perm (Fin q)) i, σ (σ i) = i →
      A (Equiv.Perm.SameCycle.setoid σ) (Quotient.mk _ i) ≠ 0 → p (σ i) = -p i)
    (hlong : ∀ (σ : Equiv.Perm (Fin q)) i, σ (σ i) ≠ i → p i ≠ 0 →
      A (Equiv.Perm.SameCycle.setoid σ) (Quotient.mk _ i) = 0) :
    let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
    Tendsto (fun N => ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
      if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
          ¬ (Function.Involutive σ ∧ ∀ i, σ i ≠ i) then
        ∏ j : Quotient S, referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk S i = j} => D N i.val) (G N)
      else 0) atTop (𝓝 0) := by
  intro P
  have hlimS (S : Setoid (Fin q)) :
      Tendsto (fun N =>
        if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
            ¬ (Function.Involutive σ ∧ ∀ i, σ i ≠ i) then
          ∏ j : Quotient S, referenceDensityGroupedCycleWeight
            (fun i : {i : Fin q // Quotient.mk S i = j} => D N i.val) (G N)
        else 0) atTop (𝓝 0) := by
    by_cases h : ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
        ¬ (Function.Involutive σ ∧ ∀ i, σ i ≠ i)
    · simp only [ite_eq_left h]
      obtain ⟨σ, hS, hconn, hnonpair⟩ := h
      subst S
      have hzero : (∏ j, A (P σ) j) = 0 := by
        by_contra hn
        have hA i : A (P σ) (Quotient.mk _ i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hn _ (Finset.mem_univ _)
        apply hnonpair
        exact referenceDensityConnectedCycleProduct_paired_of_ne_zero
          owner σ hconn (Quotient.mk (P σ)) (A (P σ)) p z hz s hs
          (hlinear σ) (fun i hi => hpair σ i hi (hA i)) (hlong σ) hn
      rw [← hzero]
      exact tendsto_finsetProd _ fun j _ => hlim σ j
    · simpa only [ite_eq_right h] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ (fun S _ => hlimS S)

/-- The non-paired connected contribution to the physical fixed-order
Wick sum at a fixed assignment of the transfers. -/
@[expose] noncomputable def referenceDensityTorusNonPairedWickWeight
    (L : ℝ) (hL : 0 < L) (N : ℕ) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) : ℂ :=
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
    if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
        ¬ (Function.Involutive σ ∧ ∀ i, σ i ≠ i) then
      ∏ j : Quotient S, referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk S i = j} =>
          referenceDensityTorusDensityMatrix L hL N (χ i.val) (p i.val))
        (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
          (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)
    else 0

/-- The unpaired connected contributions for the physical torus
propagators vanish at every fixed nonzero external transfer. Each
interaction transfer and chirality label is kept fixed in this limit. -/
theorem referenceDensityTorusNonPairedWick_tendsto_zero
    (L : ℝ) (hL : 0 < L) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ)
    (z : Fin m ⊕ₗ Fin r → Bool) (hz : ∀ i, z (owner i) = decide (p i = 0))
    (s : Fin q) (hs : p s ≠ 0) :
    Tendsto (fun N => referenceDensityTorusNonPairedWickWeight L hL N owner χ p)
      atTop (𝓝 0) := by
  obtain ⟨A, hlim, hlinear, hpair, hlong⟩ := referenceDensityTorusCycleLimits L hL χ p
  have h := referenceDensityNonPairedWick_tendsto_zero_of_cycleLimits
    owner p z hz s hs (fun N => Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (fun N i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i))
    (fun N k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)
    A hlim hlinear hpair hlong
  simpa only [referenceDensityTorusNonPairedWickWeight] using h

/-- Restricting to the non-paired connected cycle partitions preserves
the transfer-uniform fixed-order bound. -/
theorem referenceDensityTorusNonPairedWickWeight_uniformBound
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N χ p, ‖referenceDensityTorusNonPairedWickWeight L hL N owner χ p‖ ≤ C := by
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  let I := (Finset.univ : Finset (Equiv.Perm (Fin q))).image P
  let B (S : Setoid (Fin q)) (j : Quotient S) := {i : Fin q // Quotient.mk S i = j}
  have hB (S : Setoid (Fin q)) (j : Quotient S) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : B S j → Bool) (p : B S j → ℤ × ℤ),
        ‖referenceDensityGroupedCycleWeight
          (fun i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i))
          (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
            (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)‖ ≤ C := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep j
    exact referenceDensityGroupedCycleWeight_uniformBound L hL hL₁ (⟨i, hi⟩ : B S j)
  choose C hC using hB
  have hn (S : Setoid (Fin q)) : 0 ≤ ∏ j, C S j :=
    Finset.prod_nonneg fun j _ => (hC S j).1
  refine ⟨∑ S ∈ I, ∏ j, C S j, Finset.sum_nonneg (fun S _ => hn S), ?_⟩
  intro N χ p
  unfold referenceDensityTorusNonPairedWickWeight
  dsimp only
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro S _
  split_ifs
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
      (hC S j).2 N (fun i => χ i.val) (fun i => p i.val))
  · simpa only [norm_zero] using hn S

/-- The non-paired contribution remains zero after summing the
interaction transfers with an absolutely summable Fourier potential.
The predicate selects the transfers retained at each UV cutoff. -/
theorem referenceDensityTorusNonPairedWickTransferSum_tendsto_zero
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) (χ : Fin q → Bool)
    (p : (Fin r → ℤ × ℤ) → Fin q → ℤ × ℤ)
    (z : (Fin r → ℤ × ℤ) → Fin m ⊕ₗ Fin r → Bool)
    (hz : ∀ t i, z t (owner i) = decide (p t i = 0))
    (s : Fin q) (hs : ∀ t, p t s ≠ 0)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun x => ‖v x‖))
    (allowed : ℕ → (Fin r → ℤ × ℤ) → Bool) :
    Tendsto (fun N => ∑' t : Fin r → ℤ × ℤ, (∏ i, v (t i)) *
      (if allowed N t then referenceDensityTorusNonPairedWickWeight L hL N owner χ (p t) else 0))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := referenceDensityTorusNonPairedWickWeight_uniformBound L hL hL₁ owner
  let F N t := if allowed N t then referenceDensityTorusNonPairedWickWeight L hL N owner χ (p t) else 0
  have hDom N t : ‖F N t‖ ≤ C := by
    dsimp only [F]
    split_ifs
    · exact hbound N χ (p t)
    · simpa using hC
  have hLim t : Tendsto (fun N => F N t) atTop (𝓝 0) := by
    have ht := referenceDensityTorusNonPairedWick_tendsto_zero L hL owner χ (p t) (z t) (hz t) s (hs t)
    rw [Metric.tendsto_nhds] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with N hN
    dsimp only [F]
    split_ifs
    · exact hN
    · simpa using hε
  simpa only [mul_zero, tsum_zero] using
    referenceDensityTransferSum_tendsto_of_uniformBound r v hv F (fun _ => 0) C hDom hLim

/-- Orient the surviving paired term from the first source to the
second. The orientation picks a unique simple path in its contracted
graph, including at interaction order zero. -/
theorem referenceDensityPairedTwoSource_existsUnique_path
    {r q : ℕ} (owner : Fin q → Fin 2 ⊕ Fin r) (σ : Equiv.Perm (Fin q))
    (hslots : 2 + 2 * r = q) (hinv : Function.Involutive σ)
    (hfixed : ∀ i, σ i ≠ i)
    (hConn : (diracWickContractionGraph owner owner σ).Connected) :
    ∃! w : (diracWickContractionGraph owner owner σ).Walk (Sum.inl 0) (Sum.inl 1), w.IsPath := by
  rcases referenceDensityConnectedWickTwoCycles_vacuum_or_tree owner σ hslots hinv hfixed hConn with
    h | ⟨_, h⟩
  · omega
  · exact h.existsUnique_path _ _

end TiltedIsing.Impl.RG

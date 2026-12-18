-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityGroupedWick
public import TiltedIsing.Impl.RG.ReferenceDensityConnectedCycleProducts
import Mathlib.Tactic

/-! # Substitution of connected free-cycle limits

At a fixed assignment of Fourier transfers the partition set is finite and
independent of the ultraviolet cutoff. This permits substitution of the limit
of each free-cycle trace before summing the interaction transfers.
-/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- At a fixed transfer assignment, the connected Wick sum converges to
zero once its free-cycle limits satisfy the singleton, pair, and higher-cycle
identities. A higher cycle at zero transfer is allowed to have a nonzero limit. -/
theorem referenceDensityConnectedWick_tendsto_zero_of_cycleLimits
    {m r q : ℕ} (hm : 3 ≤ m) (hslots : m + 2 * r = q)
    (owner : Fin q → Fin m ⊕ₗ Fin r)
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
    Tendsto (fun N => ∑ a : Fin q → I N × I N, (∏ i, D N i (a i).1 (a i).2) *
      ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient ((Matrix.diagonal (G N)).submatrix
            (fun i => (a i).1) (fun i => (a i).2)) σ else 0) atTop (𝓝 0) := by
  simp_rw [referenceDensityConnectedWick_eq_grouped]
  let P : Equiv.Perm (Fin q) → Setoid (Fin q) := Equiv.Perm.SameCycle.setoid
  have ht : ∀ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
      Tendsto (fun N =>
        if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
          ∏ j : Quotient S, referenceDensityGroupedCycleWeight
            (fun i : {i : Fin q // Quotient.mk S i = j} => D N i.val) (G N)
        else 0) atTop (𝓝 0) := by
    intro S _
    by_cases h : ∃ σ, P σ = S ∧
        (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤
    · simp only [ite_eq_left h]
      obtain ⟨σ, hS, htop⟩ := h
      subst S
      have hc : (diracWickContractionGraph owner owner σ).Connected := by
        letI : Nonempty (Fin m ⊕ₗ Fin r) := ⟨Sum.inl ⟨0, by omega⟩⟩
        constructor
        intro u v
        change (diracWickContractionGraph owner owner σ).reachableSetoid u v
        rw [htop]
        trivial
      have hzero : (∏ j, A (P σ) j) = 0 := by
        by_contra hn
        have hA i : A (P σ) (Quotient.mk _ i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hn _ (Finset.mem_univ _)
        exact hn (referenceDensityConnectedCycleProduct_eq_zero_of_sourceOrder_ge_three
          hm hslots owner σ hc (Quotient.mk (P σ)) (A (P σ)) p z hz s hs
          (hlinear σ) (fun i hi => hpair σ i hi (hA i)) (hlong σ))
      rw [← hzero]
      exact tendsto_finsetProd _ fun j _ => hlim σ j
    · simpa only [ite_eq_right h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ ht

end TiltedIsing.Impl.RG

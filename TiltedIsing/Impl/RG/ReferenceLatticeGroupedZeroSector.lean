-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGroupedWick
import TiltedIsing.Impl.RG.ReferenceDensityTorusZeroMode
import Mathlib.Tactic

/-! # Connected grouped products with a zero-transfer source -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- Given the cycle limits and their conservation properties, a connected grouped
product with a zero-transfer current and a nonzero-transfer current tends to zero. -/
theorem referenceLatticeGroupedCycleProduct_tendsto_zero_of_cycleLimits
    {V : Type*} {q : ℕ} (owner : Fin q → V) (σ : Equiv.Perm (Fin q))
    (p : Fin q → ℤ × ℤ) (z : V → Bool)
    (hz : ∀ i, z (owner i) = decide (p i = 0))
    (hconn : (diracWickContractionGraph owner owner σ).Connected)
    (s t : Fin q) (hs : p s = 0) (ht : p t ≠ 0)
    (I : ℕ → Type*) [∀ N, Fintype (I N)]
    (D : (N : ℕ) → Fin q → I N → I N → ℂ) (G : (N : ℕ) → I N → ℂ)
    (A : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℂ)
    (hlim : ∀ j, Tendsto (fun N => referenceDensityGroupedCycleWeight
      (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} => D N i.val)
      (G N)) atTop (𝓝 (A j)))
    (hpair : ∀ i, σ (σ i) = i → A (Quotient.mk _ i) ≠ 0 → p (σ i) = -p i)
    (hlong : ∀ i, σ (σ i) ≠ i → p i ≠ 0 → A (Quotient.mk _ i) = 0) :
    Tendsto (fun N => ∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ),
      referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} => D N i.val)
        (G N)) atTop (𝓝 0) := by
  have hzero : (∏ j, A j) = 0 := by
    by_contra hn
    have hn' (i : Fin q) : A (Quotient.mk _ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hn _ (Finset.mem_univ _)
    have hlongzero (i : Fin q) (hi : σ (σ i) ≠ i) : p i = 0 := by
      by_contra hp
      exact hn' i (hlong i hi hp)
    have hmark (i : Fin q) : z (owner (σ i)) = z (owner i) := by
      simp only [hz]
      by_cases hi : σ (σ i) = i
      · simp [hpair i hi (hn' i)]
      · have hi' : σ (σ (σ i)) ≠ σ i := fun h => hi (σ.injective h)
        simp [hlongzero i hi, hlongzero (σ i) hi']
    have hall := referenceDensityConnectedWick_zeroTransfer_eq_false owner σ z hmark hconn
      (owner t) (by simp [hz, ht])
    have h := hall (owner s)
    simp [hz, hs] at h
  rw [← hzero]
  exact tendsto_finsetProd _ fun j _ => hlim j

/-- Summing the connected cycle partitions preserves the zero-source cancellation,
provided the listed cycle limits and their conservation rules hold. -/
theorem referenceLatticeGroupedWickSum_tendsto_zero_of_cycleLimits
    {V : Type*} {q : ℕ} (owner : Fin q → V)
    (p : Fin q → ℤ × ℤ) (z : V → Bool)
    (hz : ∀ i, z (owner i) = decide (p i = 0))
    (s t : Fin q) (hs : p s = 0) (ht : p t ≠ 0)
    (I : ℕ → Type*) [∀ N, Fintype (I N)]
    (D : (N : ℕ) → Fin q → I N → I N → ℂ) (G : (N : ℕ) → I N → ℂ)
    (A : (S : Setoid (Fin q)) → Quotient S → ℂ)
    (hlim : ∀ (σ : Equiv.Perm (Fin q)) (j : Quotient (Equiv.Perm.SameCycle.setoid σ)),
      Tendsto (fun N => referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} => D N i.val)
        (G N)) atTop (𝓝 (A (Equiv.Perm.SameCycle.setoid σ) j)))
    (hpair : ∀ (σ : Equiv.Perm (Fin q)) i, σ (σ i) = i →
      A (Equiv.Perm.SameCycle.setoid σ) (Quotient.mk _ i) ≠ 0 → p (σ i) = -p i)
    (hlong : ∀ (σ : Equiv.Perm (Fin q)) i, σ (σ i) ≠ i → p i ≠ 0 →
      A (Equiv.Perm.SameCycle.setoid σ) (Quotient.mk _ i) = 0) :
    let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
    Tendsto (fun N => ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
      if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        ∏ j : Quotient S, referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk S i = j} => D N i.val) (G N)
      else 0) atTop (𝓝 0) := by
  intro P
  have hlimS (S : Setoid (Fin q)) : Tendsto (fun N =>
      if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        ∏ j : Quotient S, referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk S i = j} => D N i.val) (G N)
      else 0) atTop (𝓝 0) := by
    by_cases h : ∃ σ, P σ = S ∧
        (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤
    · simp only [ite_eq_left h]
      obtain ⟨σ, hS, hc⟩ := h
      subst S
      have hconnected : (diracWickContractionGraph owner owner σ).Connected := by
        letI : Nonempty V := ⟨owner s⟩
        refine ⟨?_⟩
        intro u v
        have hreach : (diracWickContractionGraph owner owner σ).reachableSetoid.r u v := by
          rw [hc]
          trivial
        exact hreach
      exact referenceLatticeGroupedCycleProduct_tendsto_zero_of_cycleLimits
        owner σ p z hz hconnected s t hs ht I D G (A (P σ)) (hlim σ) (hpair σ) (hlong σ)
    · simpa only [ite_eq_right h] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ (fun S _ => hlimS S)

end TiltedIsing.Impl.RG

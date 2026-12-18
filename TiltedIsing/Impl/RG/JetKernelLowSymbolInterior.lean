-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPlaneWaveReconstruction
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Reconstruction with any interior occurrence

 The exterior permutation law moves an interior
occurrence to the summable slot. It preserves the physical carrier and
its reciprocal conservation law exactly.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The source's signed physical momentum separates into the Fermi
character and the signed quasi-particle momentum. -/
theorem jetPhysicalMomentum_sum {p : Fin 2 → ℝ × ℝ} {n : ℕ}
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) :
    (∑ i, infraredPhysicalMomenta p α q i) =
      jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α q := by
  simp only [infraredPhysicalMomenta, jetInfraredSignedMomentum_add,
    Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold infraredSignedMomentum jetLabelSign
  split_ifs <;> simp

/-- The low physical carrier is unchanged by occurrence permutations. -/
theorem JetPhysicalCarrier.permute {p : Fin 2 → ℝ × ℝ} {R : ℝ} {n : ℕ}
    {α : Fin n → Fin 4} {q : Fin n → ℝ × ℝ}
    (h : JetPhysicalCarrier p R α q) (π : Equiv.Perm (Fin n)) :
    JetPhysicalCarrier p R (α ∘ π) (q ∘ π) := by
  refine ⟨fun i => h.1 (π i), ?_⟩
  have he : (∑ i, infraredPhysicalMomenta p (α ∘ π) (q ∘ π) i) =
      ∑ i, infraredPhysicalMomenta p α q i :=
    Equiv.sum_comp π (infraredPhysicalMomenta p α q)
  rw [he]
  exact h.2

/-- Form equivalence recovers the complete symbol whenever at least
one occurrence has momentum strictly inside the low ball. -/
theorem JetKernel.LowEquivalent.symbol_eq_of_interior
    {p : Fin 2 → ℝ × ℝ} {R κ ρ s : ℝ} {K L : JetKernel p}
    (h : K.LowEquivalent R L) (hR : 0 < R) (hRπ : R < Real.pi)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℂ)
    (hq : JetPhysicalCarrier p R α (fun i => ((q i).re, (q i).im)))
    (hi : ∃ i, ‖q i‖ < R) :
    K.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) =
      L.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) := by
  obtain ⟨i, hi⟩ := hi
  let π := Equiv.swap (0 : Fin (n + 2)) i
  have hπ := hq.permute π
  have hh := h.symbol_eq_of_first_interior hR hRπ hK hL hκ hρ hs n (α ∘ π) (q ∘ π)
    hπ (by simpa [π] using hi)
  have hc : InfraredReciprocalMomentum
      (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
        jetQuasiMomentum α (fun i => ((q i).re, (q i).im))) := by
    rw [← jetPhysicalMomentum_sum]
    exact hq.2
  change K.symbol (n + 1) (α ∘ π) ((fun i => ((q i).re, (q i).im)) ∘ π) =
    L.symbol (n + 1) (α ∘ π) ((fun i => ((q i).re, (q i).im)) ∘ π) at hh
  rw [K.symbol_permute (n + 1) α _ hc π, L.symbol_permute (n + 1) α _ hc π] at hh
  have hsign : (Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign π : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hh' := congrArg (fun z : ℂ => (Equiv.Perm.sign π : ℂ) * z) hh
  simpa only [← mul_assoc, hsign, one_mul] using hh'

end TiltedIsing.Impl.RG

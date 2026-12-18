-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRelabel
import Mathlib.Data.Fintype.BigOperators

/-! # Matching and line-flavour indices for the reversed contracted cut -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Transport the matching and its line flavours together. The matching is first
unsorted and then reversed. Its flavour list is read from the same lines in the
reversed cut, even when the two fast-block sizes are propositionally equal. -/
@[expose] def routeBContractedMatchingEquiv
    {q Q : ℕ} (e : Fin q ≃ Fin Q) (b w : Equiv.Perm (Fin Q)) :
    (Σ _ : Equiv.Perm (Fin Q), Fin Q → Fin 2) ≃
      Σ _ : Equiv.Perm (Fin q), Fin q → Fin 2 :=
  Equiv.sigmaCongr
    (((wickRelabel b w).symm.trans (Equiv.inv _)).trans e.symm.permCongr)
    (fun σ => Equiv.arrowCongr ((σ.trans b.symm).trans e.symm) (Equiv.refl (Fin 2)))

/-- The componentwise formula for transporting a sorted plane matching and all of
its line flavours to the lattice index. -/
theorem routeBContractedMatchingEquiv_apply
    {q Q : ℕ} (e : Fin q ≃ Fin Q) (b w σ : Equiv.Perm (Fin Q)) (ω : Fin Q → Fin 2) :
    routeBContractedMatchingEquiv e b w ⟨σ, ω⟩ =
      ⟨e.symm.permCongr (((wickRelabel b w).symm σ)⁻¹), (ω ∘ (σ.trans b.symm).symm) ∘ e⟩ :=
  rfl

/-- Reindex the entire matching and flavour sum on one cut, including zero
terms from its connectivity and colour tests. -/
theorem routeB_sum_contractedMatching_reindex
    {q Q : ℕ} (e : Fin q ≃ Fin Q) (b w : Equiv.Perm (Fin Q))
    (row : Equiv.Perm (Fin q) → (Fin q → Fin 2) → ℂ) :
    (∑ σ : Equiv.Perm (Fin Q), ∑ ω : Fin Q → Fin 2,
      row (e.symm.permCongr (((wickRelabel b w).symm σ)⁻¹)) ((ω ∘ (σ.trans b.symm).symm) ∘ e)) =
      ∑ τ : Equiv.Perm (Fin q), ∑ ω : Fin q → Fin 2, row τ ω := by
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  exact Fintype.sum_equiv (routeBContractedMatchingEquiv e b w) _ _ (fun _ => rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

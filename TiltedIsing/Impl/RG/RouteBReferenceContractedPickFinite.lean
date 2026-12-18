-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedWordPick
import Mathlib.Data.Fintype.BigOperators

/-! # Finiteness of the fixed-word contracted pick fibre -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- At fixed child degrees, any contracted pick has its fast-pair count determined
by the total incoming and retained field degrees. This also covers the vacuum pick
with no retained field legs. -/
theorem routeB_fixedWordContractedPick_finite
    {r f : ℕ} (F : Fin (r+1) → ℕ) (β : ∀ v, Fin (F v) → Bool × Bool) :
    Finite (RouteBFixedWordContractedPick F β f) := by
  classical
  let q := ((∑ v, F v) - f) / 2
  have hq (a : RouteBFixedWordContractedPick F β f) : a.1 = q := by
    have h := Fintype.card_congr a.2.val
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at h
    dsimp only [q]
    omega
  let encode (a : RouteBFixedWordContractedPick F β f) :
      Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ v, Fin (F v) :=
    (Equiv.sumCongr (finCongr (hq a).symm)
      (Equiv.sumCongr (finCongr (hq a).symm) (Equiv.refl _))).trans a.2.val
  refine Finite.of_injective encode ?_
  rintro ⟨a,p⟩ ⟨b,t⟩ h
  have hab : a = b := (hq ⟨a,p⟩).trans (hq ⟨b,t⟩).symm
  subst b
  apply congrArg (Sigma.mk a)
  apply Subtype.ext
  let e := Equiv.sumCongr (finCongr (hq ⟨a,p⟩).symm)
    (Equiv.sumCongr (finCongr (hq ⟨a,p⟩).symm) (Equiv.refl (Fin f)))
  change e.trans p.val = e.trans t.val at h
  apply Equiv.ext
  intro i
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
    congrArg (fun g : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ v, Fin (F v) => g (e.symm i)) h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

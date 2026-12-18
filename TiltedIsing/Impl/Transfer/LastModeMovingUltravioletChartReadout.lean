-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedChart

/-! # Ordered physical words in the alternating ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Decode an alternating ultraviolet row by reading the coefficient of
its ordered physical generators at every translating origin. The
exterior sign is the monomial coordinate at that origin. This statement
includes colliding quotient generators, for which the coordinate is zero
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletAlternatingRow_eq_orderedSupport
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ}
    (out : Fin (2 * d) ≃ Q[Γ] × Bool)
    (c : Finset (Fin (2 * d)) → ℂ)
    (b : Fin (n + 2) → Bool) (w : Fin (n + 2) → Fin 2)
    (x : Fin (n + 1) → Q[Γ]) :
    let xout j := (out j).1
    let bout j := (out j).2
    let z : Fin (n + 2) → Q[Γ] := Fin.cons 0 x
    let a := ultravioletWordLabels id b w
    let G := ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j)
    let v (t : Q[Γ]) j := out.symm (z j + t, b j)
    let U t := Finset.univ.image (v t)
    let K := lastMode_ultravioletGroupedSiteRows bout xout c
    finiteVolumeBBFAlternatingRow Γ τ
      (lastModeUltravioletRelativeRows Γ τ (lastModeUltravioletMeanRows Γ K) n) a x =
    G⁻¹ * (Fintype.card Q[Γ] : ℂ)⁻¹ *
      ∑ t : Q[Γ], (monomialBasis d).coord (U t)
        (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (v t j) 1)) * c (U t) := by
  intro xout bout z a G v U K
  rw [lastMode_ultravioletAlternatingRow_eq_siteAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have hv (j : Fin (n + 2)) : out (v t j) = (z j + t, b j) := out.apply_symm_apply _
  have hx : Function.Injective (fun j => (xout j, bout j)) := out.injective
  have ha (σ : Equiv.Perm (Fin (n + 2))) :
      ultravioletWordLabels (v t ∘ σ) bout (w ∘ σ) = a ∘ σ := by
    funext j
    have hb : bout (v t (σ j)) = b (σ j) := congrArg Prod.snd (hv (σ j))
    simpa only [a, ultravioletWordLabels, Function.comp_apply, id_eq, hb]
  have hp (σ : Equiv.Perm (Fin (n + 2))) :
      xout ∘ (v t ∘ σ) = fun j => z (σ j) + t :=
    funext fun j => congrArg Prod.fst (hv (σ j))
  simpa only [K, U, ha, hp] using
    lastMode_ultravioletGroupedSiteRows_signedPermSum bout xout c hx (v t) w

end TiltedIsing.Impl.Transfer

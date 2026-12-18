-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import Mathlib.Tactic

/-! # Signed site coefficients in the alternating ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- For the ultraviolet site rows, chart alternation can be performed
before either translation averaging or division by the relative-leg
gauge. The ordered exterior factorial cancels (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletAlternatingRow_eq_siteAverage
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (K : LastModeUltravioletSiteRows Γ)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    let z : Fin (n + 2) → Q[Γ] := Fin.cons 0 x
    let G := ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j)
    finiteVolumeBBFAlternatingRow Γ τ
      (lastModeUltravioletRelativeRows Γ τ (lastModeUltravioletMeanRows Γ K) n) a x =
    G⁻¹ * (Fintype.card Q[Γ] : ℂ)⁻¹ *
      ∑ t : Q[Γ], ∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℂ) * K n (a ∘ σ) (fun i => z (σ i) + t) := by
  intro z G
  let R (σ : Equiv.Perm (Fin (n + 2))) :=
    finiteVolumeBBFReanchorPermutation σ x
  let g (σ : Equiv.Perm (Fin (n + 2))) :=
    ∏ j, finiteVolumeBBFLegGauge Γ τ (a (σ j.succ)).1 (R σ j)
  let A := lastModeUltravioletMeanRows Γ K
  have hg (σ : Equiv.Perm (Fin (n + 2))) : g σ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold finiteVolumeBBFLegGauge
    split_ifs
    · exact inv_ne_zero ((τ _).val_isUnit _).ne_zero
    · exact ((τ _).val_isUnit _).ne_zero
  have hfac : ((n + 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hanchor (σ : Equiv.Perm (Fin (n + 2))) :
      (Fin.cons 0 (R σ) : Fin (n + 2) → Q[Γ]) =
        fun i => z (σ i) + -(z (σ 0)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (add_neg_cancel _).symm
    · exact sub_eq_add_neg _ _
  have hterm (σ : Equiv.Perm (Fin (n + 2))) :
      g σ * lastModeUltravioletRelativeRows Γ τ A n (a ∘ σ) (R σ) =
        ((n + 2).factorial : ℂ) * A n (a ∘ σ) (z ∘ σ) := by
    change g σ * (((n + 2).factorial : ℂ) * A n (a ∘ σ) (Fin.cons 0 (R σ)) / g σ) = _
    rw [mul_div_left_comm, div_self (hg σ), mul_one, hanchor]
    exact congrArg (((n + 2).factorial : ℂ) * ·)
      (lastModeUltravioletMeanRows_add Γ K n (a ∘ σ) (z ∘ σ) (-(z (σ 0))))
  unfold finiteVolumeBBFAlternatingRow
  change ((n + 2).factorial : ℂ)⁻¹ * (∑ σ, (Equiv.Perm.sign σ : ℂ) * G⁻¹ *
      (g σ * lastModeUltravioletRelativeRows Γ τ A n (a ∘ σ) (R σ))) = _
  simp_rw [hterm]
  calc
    _ = ∑ σ : Equiv.Perm (Fin (n + 2)), G⁻¹ * (Fintype.card Q[Γ] : ℂ)⁻¹ *
        ∑ t : Q[Γ], (Equiv.Perm.sign σ : ℂ) * K n (a ∘ σ) (fun i => z (σ i) + t) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      change ((n + 2).factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℂ) * G⁻¹ *
        (((n + 2).factorial : ℂ) * ((Fintype.card Q[Γ] : ℂ)⁻¹ *
          ∑ t : Q[Γ], K n (a ∘ σ) (fun i => z (σ i) + t)))) = _
      rw [← Finset.mul_sum]
      field_simp [hfac]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ σ : Equiv.Perm (Fin (n + 2)), ∑ t : Q[Γ],
            (Equiv.Perm.sign σ : ℂ) * K n (a ∘ σ) (fun i => z (σ i) + t) :=
          Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = _ := Finset.sum_comm

end TiltedIsing.Impl.Transfer

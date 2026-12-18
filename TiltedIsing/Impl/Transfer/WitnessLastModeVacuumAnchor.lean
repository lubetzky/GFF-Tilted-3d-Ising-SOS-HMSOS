-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumCompleteWords
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
import Mathlib.Tactic

/-! # Integrated pivots of the finite shell vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem completeWordVacuumTerm_translate
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {m d r : ℕ}
    (u : FiniteVolumeJetChart Γ) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (hC : ∀ l k t, C (b (l.1, l.2 + t)) (w (k.1, k.2 + t)) = C (b l) (w k))
    (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) (t : Q[Γ]) :
    witnessLastModeCompleteWordVacuumTerm Γ τ κ ρ s u C b w f
        (fun i j => ((y i j).1, (y i j).2 + t)) =
      witnessLastModeCompleteWordVacuumTerm Γ τ κ ρ s u C b w f y := by
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  have hy (i : Fin (r + 1)) :
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val
          (fun j => black (y i j)) (fun j => (y i j).1) (fun j => (y i j).2 + t) =
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val
          (fun j => black (y i j)) (fun j => (y i j).1) (fun j => (y i j).2) := by
    simp only [finiteVolumeBBFPhysicalInput, add_sub_add_right_eq_sub]
  unfold witnessLastModeCompleteWordVacuumTerm
  dsimp only [Function.comp_apply, black] at hy ⊢
  simp only [hy]
  refine congrArg₂ (· * ·) rfl ?_
  refine congrArg₂ (· * ·) rfl ?_
  split <;> split
  · apply congrArg (renormalizedVertexCumulant _)
    exact Matrix.ext fun i j => hC _ _ t
  · rename_i hp hn
    exact (hn hp).elim
  · rename_i hn hp
    exact (hn hp).elim
  · rfl

/-- The actual finite-grid vacuum at each logarithmic order factors into a
single volume and a sum pinned at an integrated occurrence. This is a
signed identity, ready for comparison against the signed planar vacuum
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_gridVacuumOrder_eq_volume_mul_anchor
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s : ℝ) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Csite := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let ξ := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P read (r + 1)) =
      (Fintype.card Q[Γ] : ℂ) *
        ∑ f : Fin (r + 1) → Fin (2*d), ∑ y : {y :
          (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] // (y 0 0).2 = 0},
          witnessLastModeCompleteWordVacuumTerm Γ τ κ ρ s u Csite ξ ξ f y.val := by
  intro τ read C Csite ξ
  rw [witnessLastMode_gridVacuumOrder_eq_completeWords Γ p θ hθ g grid site κ ρ s P u hu r,
    witnessLastModeCompleteWordVacuum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let Y := (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]
  let A := {y : Y // (y 0 0).2 = 0}
  let E : Q[Γ] × A ≃ Y :=
    { toFun := fun v i j => ((v.2.val i j).1, (v.2.val i j).2 + v.1)
      invFun := fun y => ((y 0 0).2, ⟨fun i j => ((y i j).1, (y i j).2 - (y 0 0).2), sub_self _⟩)
      left_inv := by
        rintro ⟨t,y⟩
        have ht : (y.val 0 0).2 + t = t := by rw [y.property, zero_add]
        refine Prod.ext ht (Subtype.ext ?_)
        funext i j
        change ((y.val i j).1, (y.val i j).2 + t - ((y.val 0 0).2 + t)) = y.val i j
        rw [ht, add_sub_cancel_right]
      right_inv := by intro y; funext i j; dsimp; rw [sub_add_cancel] }
  let term := witnessLastModeCompleteWordVacuumTerm Γ τ κ ρ s u Csite ξ ξ f
  have hC (l k : JetLeg × Q[Γ]) (t : Q[Γ]) :
      Csite (ξ (l.1, l.2 + t)) (ξ (k.1, k.2 + t)) = Csite (ξ l) (ξ k) := by
    simp only [Csite, Matrix.of_apply, ξ, site.apply_symm_apply, finiteVolumeBBFSiteLeg,
      finiteVolumeBBFGridPairing, add_sub_add_right_eq_sub]
  change (∑ y : Y, term y) = (Fintype.card Q[Γ] : ℂ) * ∑ y : A, term y.val
  rw [← E.sum_comp term, Fintype.sum_prod_type]
  have ht (v : Q[Γ] × A) : term (E v) = term v.2.val :=
    completeWordVacuumTerm_translate Γ τ κ ρ s u Csite ξ ξ hC f v.2.val v.1
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end TiltedIsing.Impl.Transfer

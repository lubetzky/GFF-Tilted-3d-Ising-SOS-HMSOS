-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout

/-! # The fully integrated orders in the torus vacuum factor -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The vacuum of one connected order consists precisely of the
fully integrated selections of its ordered input tuple, with the
input coefficients and logarithmic factorial intact. -/
theorem witnessLastMode_orderVacuum_eq_integratedSelections
    {X I : Type*} [Fintype I] {m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (word : I → List X) (c : I → ℂ)
    (black : X → Bool) (b w : X → Fin m) (e : X → GeneratorSpace d) (r : ℕ) :
    grassmannScalarPart d (finiteVolumeBBFOrderPolynomial C word c black b w e r) =
      ∑ p : Fin (r + 1) → I, ((r + 1).factorial : ℂ)⁻¹ •
        let words := word ∘ p
        let a := firstTreeInputWordFamily words
        let label := firstTreeInputSlotLabel words
        (∏ i, c (p i)) •
          ∑ S ∈ Finset.univ.filter
            (fun S => firstTreeRoleCount (firstTreeChoiceRole (black ∘ label) S) .external = 0),
            let role := firstTreeChoiceRole (black ∘ label) S
            if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
              grassmannScalarPart d
                (finiteVolumeBBFChoicePolynomial C a role h (b ∘ label) (w ∘ label) (e ∘ label))
            else 0 := by
  rw [finiteVolumeBBFOrderPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [map_smul, map_smul, finiteVolumeBBFWordPolynomial_vacuum_eq_sum]

/-- The scalar order in the normalized partition history is the
vacuum of the same actual site order with the finite shifted shell
covariance. This identifies the scalar to which the signed torus
comparison must be applied (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_gridVacuumOrder_eq_siteOrder
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s : ℝ) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let K := finiteVolumeJetChartDecode Γ κ ρ s u
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let ξ := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
    let isBlack := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let field := fun (l : JetLeg × Q[Γ]) =>
      P (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2)
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P read (r + 1)) =
      grassmannScalarPart d (finiteVolumeBBFOrderPolynomial
        (Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j))
        (finiteVolumeBBFSiteWord (d := d)) (finiteVolumeBBFSiteWordCoefficient Γ τ K weight)
        isBlack ξ ξ field r) := by
  intro τ read C K weight ξ isBlack field
  have hK (k : ℕ) (α : Fin (k + 2) → Fin 4) (ha : ¬ InfraredBalancedLabels α)
      (m : Fin (k + 2) → JetMultiIndex) x :
      K k (fun i => (α i, m i)) x = 0 := hu k _ ha x
  have heq := finiteVolumeBBFOrderPolynomial_eq_chartLogCoefficient
    Γ p θ hθ g grid site P weight K hK r
  dsimp only at heq
  have hfield :
      (P.comp (firstStepGaussianLinearGeneratorMap
        (fun i j => finiteVolumeBBFGridBlack Γ τ (site i) (grid j))
        (fun i j => finiteVolumeBBFGridWhite Γ τ (site i) (grid j)))) ∘
        (fun l => if isBlack l then blackVector (ξ l) else whiteVector (ξ l)) = field := by
    funext l
    simpa only [Function.comp_apply, LinearMap.comp_apply, isBlack, ξ, decide_eq_true_eq, field]
      using congrArg P (finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site l)
  change finiteVolumeBBFOrderPolynomial _ _ _ isBlack ξ ξ _ r =
    finiteVolumeBBFGridLogCoefficient C P read (r + 1) at heq
  rw [hfield] at heq
  exact congrArg (grassmannScalarPart d) heq.symm

end TiltedIsing.Impl.Transfer

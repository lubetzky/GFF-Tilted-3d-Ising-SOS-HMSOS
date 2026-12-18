-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
import Mathlib.Tactic

/-! # Fixed-order BBF coefficients on the shifted torus grid -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The Fourier character of one flavour of the finite torus. -/
abbrev FiniteVolumeBBFGrid (Γ : AddSubgroup (ℤ × ℤ)) :=
  Fin 2 × AddChar Q[Γ] ℂ

/-- Flavour, jet order and quotient position of one black or white label. -/
abbrev FiniteVolumeBBFGridLeg (Γ : AddSubgroup (ℤ × ℤ)) :=
  Fin 2 × JetMultiIndex × Q[Γ]

/-- The momenta in the actual shifted grids of the two flavours. -/
noncomputable def finiteVolumeBBFGridMomentum
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (a : FiniteVolumeBBFGrid Γ) : ℝ × ℝ :=
  infraredCharacterMomentum (infraredShiftedCharacter Γ (τ a.1) a.2)

/-- The black Fourier substitution includes the single inverse volume
of the covariance convention. -/
noncomputable def finiteVolumeBBFGridBlack
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (l : FiniteVolumeBBFGridLeg Γ) (a : FiniteVolumeBBFGrid Γ) : ℂ :=
  if l.1 = a.1 then (Fintype.card Q[Γ] : ℂ)⁻¹ *
    jetLegMultiplier (jetBlackLabel l.1) l.2.1 (finiteVolumeBBFGridMomentum Γ τ a) * a.2 l.2.2
  else 0

/-- The white Fourier substitution carries the inverse quotient character. -/
noncomputable def finiteVolumeBBFGridWhite
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (l : FiniteVolumeBBFGridLeg Γ) (a : FiniteVolumeBBFGrid Γ) : ℂ :=
  if l.1 = a.1 then
    jetLegMultiplier (jetWhiteLabel l.1) l.2.1 (finiteVolumeBBFGridMomentum Γ τ a) * (a.2 l.2.2)⁻¹
  else 0

/-- The differentiated torus covariance in the periodic gauge. Different
flavours do not contract. -/
noncomputable def finiteVolumeBBFGridPairing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (l r : FiniteVolumeBBFGridLeg Γ) : ℂ :=
  if l.1 = r.1 then
    finiteVolumeJetGaugeShell Γ (τ l.1) (g l.1) l.1 l.2.1 r.2.1 (l.2.2 - r.2.2)
  else 0

/-- The shifted-grid multiplier gives exactly the quotient covariance
used in the geometric BBF estimate, with one inverse volume per line. -/
theorem finiteVolumeBBFGridPairing_eq_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (l r : FiniteVolumeBBFGridLeg Γ) :
    finiteVolumeBBFGridPairing Γ τ g l r =
      ∑ a : FiniteVolumeBBFGrid Γ, finiteVolumeBBFGridBlack Γ τ l a *
        g a.1 (finiteVolumeBBFGridMomentum Γ τ a) * finiteVolumeBBFGridWhite Γ τ r a := by
  rw [Fintype.sum_prod_type]
  by_cases h : l.1 = r.1
  · rw [finiteVolumeBBFGridPairing, ite_eq_left h, Finset.sum_eq_single l.1]
    · simpa only [finiteVolumeBBFGridBlack, finiteVolumeBBFGridWhite, h, ite_true,
        finiteVolumeBBFGridMomentum] using
          finiteVolumeJetGaugeShell_eq_fourier_pullback Γ (τ l.1) (hτ l.1) (g l.1)
            l.1 l.2.1 r.2.1 l.2.2 r.2.2
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro χ _
      simp [finiteVolumeBBFGridBlack, Ne.symm ha]
    · simp
  · rw [finiteVolumeBBFGridPairing, ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro χ _
    by_cases hl : l.1 = a
    · have hr : r.1 ≠ a := fun hr => h (hl.trans hr.symm)
      simp [finiteVolumeBBFGridWhite, hr]
    · simp [finiteVolumeBBFGridBlack, hl]

/-- Given any finite word presentation of the incoming interaction and
its correction, the actual diagonal grid shell has this finite BBF
formula on quotient labels. The degree-zero output is included. -/
theorem finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_gridWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {n m d : ℕ} {X I : Type*} [Fintype I]
    (grid : Fin m ≃ FiniteVolumeBBFGrid Γ) (leg : Fin n → FiniteVolumeBBFGridLeg Γ)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (V : Algebra n) (word : I → List X) (c : I → ℂ)
    (black : X → Bool) (b w : X → Fin n)
    (heven : ∀ i, Even (word i).length)
    (hV : V = ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ
      (if black x then blackVector (b x) else whiteVector (w x)))).prod)
    (r : ℕ) :
    let B := fun i j => finiteVolumeBBFGridBlack Γ τ (leg i) (grid j)
    let W := fun i j => finiteVolumeBBFGridWhite Γ τ (leg i) (grid j)
    let C := Matrix.diagonal (fun j => g (grid j).1 (finiteVolumeBBFGridMomentum Γ τ (grid j)))
    let v := fun x => if black x then blackVector (b x) else whiteVector (w x)
    finiteVolumeBBFOrderPolynomial
      (Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (leg i) (leg j))
      word c black b w (ψ ∘ v) r =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prod ψ)).toLinearMap)
        V) (r + 1) := by
  intro B W C v
  have hpair : (Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (leg i) (leg j)) =
      Matrix.of (fun i j => ∑ a, ∑ b, B i a * C a b * W j b) := by
    ext i j
    change finiteVolumeBBFGridPairing Γ τ g (leg i) (leg j) = _
    rw [finiteVolumeBBFGridPairing_eq_sum Γ τ hτ]
    simp only [C, Matrix.of_apply, Matrix.diagonal_apply]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (grid.sum_comp (fun a => finiteVolumeBBFGridBlack Γ τ (leg i) a *
      g a.1 (finiteVolumeBBFGridMomentum Γ τ a) *
        finiteVolumeBBFGridWhite Γ τ (leg j) a)).symm
  rw [hpair]
  exact finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_colourLinearWordSum
    C B W ψ V word c black b w heven hV r

end TiltedIsing.Impl.RG

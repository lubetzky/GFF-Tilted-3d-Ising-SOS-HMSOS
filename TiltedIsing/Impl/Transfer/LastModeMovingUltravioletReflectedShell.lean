-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletConjugateCharacter
public import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import Mathlib.Tactic

/-! # The bare annulus on the conjugate ultraviolet grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped ComplexConjugate

private theorem ultraviolet_reflectedFlavorTwist
    (D : AdaptedInfraredCutoffData) (θ : AddChar (ℤ × ℤ) ℂ) (w : Fin 2) :
    finiteVolumeBBFFlavorTwist D.shell.p θ⁻¹ (criticalFermiExchange w) =
      (finiteVolumeBBFFlavorTwist D.shell.p θ w)⁻¹ := by
  have hp : D.shell.p (criticalFermiExchange w) = -D.shell.p w := by
    fin_cases w
    · exact D.opposite_zeros
    · change D.shell.p 0 = -D.shell.p 1
      rw [D.opposite_zeros, neg_neg]
  apply AddChar.ext
  intro x
  rw [finiteVolumeBBFFlavorTwist, finiteVolumeBBFFlavorTwist, hp]
  simp only [AddChar.inv_apply', AddChar.mul_apply, finiteVolumeJetChargeCharacter,
    AddChar.coe_mk, jetLabelSign, jetBlackLabel, Nat.mul_mod_right, ite_true, one_mul, mul_inv]
  have h : momentumPairing (-D.shell.p w) (rgIntegerDisplacement x) =
      -momentumPairing (D.shell.p w) (rgIntegerDisplacement x) := by
    simp [momentumPairing]
    ring
  rw [h, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

private theorem ultraviolet_reflectedShiftedCharacter
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    infraredShiftedCharacter Γ τ⁻¹ χ⁻¹ = (infraredShiftedCharacter Γ τ χ)⁻¹ := by
  apply AddChar.ext
  intro x
  simp only [infraredShiftedCharacter, AddChar.div_apply', AddChar.inv_apply',
    AddChar.compAddMonoidHom_apply, div_inv_eq_mul, inv_div]
  rw [div_eq_mul_inv, mul_comm]

/-- Reflecting the shifted grid matches the conjugated physical twist by
exchanging flavours and inverting the quotient character. In the open
Brillouin square the momenta are negatives of one another. Their norms
agree also at the boundary (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_ultravioletReflectedGrid_momentum
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (θ : AddChar (ℤ × ℤ) ℂ) (w : Fin 2) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) (w, χ)
    let q' := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ⁻¹)
      (criticalFermiExchange w, χ⁻¹)
    ‖q'‖ = ‖q‖ ∧ (‖q‖ < Real.pi → q' = -q) := by
  intro q q'
  let α := infraredShiftedCharacter Γ (finiteVolumeBBFFlavorTwist D.shell.p θ w) χ
  have he : q' = infraredCharacterMomentum α⁻¹ := by
    change infraredCharacterMomentum (infraredShiftedCharacter Γ
      (finiteVolumeBBFFlavorTwist D.shell.p θ⁻¹ (criticalFermiExchange w)) χ⁻¹) = _
    rw [ultraviolet_reflectedFlavorTwist, ultraviolet_reflectedShiftedCharacter]
  rw [he]
  change ‖infraredCharacterMomentum α⁻¹‖ = ‖infraredCharacterMomentum α‖ ∧
    (‖infraredCharacterMomentum α‖ < Real.pi → _)
  constructor
  · simp only [infraredCharacterMomentum, Prod.norm_def, Real.norm_eq_abs, AddChar.inv_apply',
      abs_neg, Complex.abs_arg_inv]
  · intro h
    have h₁ : (α (1, 0)).arg ≠ Real.pi := by
      have hk : |(α (1, 0)).arg| < Real.pi := by
        simpa [infraredCharacterMomentum, Real.norm_eq_abs] using
          (lt_of_le_of_lt (le_max_left _ _) (show max
            ‖(infraredCharacterMomentum α).1‖ ‖(infraredCharacterMomentum α).2‖ < Real.pi from h))
      intro hπ
      rw [hπ, abs_of_pos Real.pi_pos] at hk
      exact (lt_irrefl _ hk)
    have h₂ : (α (0, 1)).arg ≠ Real.pi := by
      have hk : |(α (0, 1)).arg| < Real.pi := by
        simpa [infraredCharacterMomentum, Real.norm_eq_abs] using
          (lt_of_le_of_lt (le_max_right _ _) (show max
            ‖(infraredCharacterMomentum α).1‖ ‖(infraredCharacterMomentum α).2‖ < Real.pi from h))
      intro hπ
      rw [hπ, abs_of_pos Real.pi_pos] at hk
      exact (lt_irrefl _ hk)
    change infraredCharacterMomentum α⁻¹ = -infraredCharacterMomentum α
    apply Prod.ext <;>
      simp only [infraredCharacterMomentum, Prod.fst_neg, Prod.snd_neg, AddChar.inv_apply',
        Complex.arg_inv, h₁, h₂, ite_false]

/-- The bare annulus symbol on the conjugate character grid is the
complex conjugate of the original symbol after reflection. At the
Brillouin cut both samples vanish. A colour exchange in the exterior
algebra additionally negates the transposed covariance, as computed
by the causal-prefix transport (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletReflectedGrid_bareShell
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (θ : AddChar (ℤ × ℤ) ℂ) (w : Fin 2) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) (w, χ)
    let q' := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ⁻¹)
      (criticalFermiExchange w, χ⁻¹)
    let g := criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false
    g (criticalFermiExchange w) q' = conj (g w q) := by
  intro q q' g
  obtain ⟨hnorm, hreflect⟩ := lastMode_ultravioletReflectedGrid_momentum D Γ θ w χ
  by_cases hq : ‖q‖ < Real.pi
  · rw [show q' = -q from hreflect hq]
    exact criticalMatchingShell_reflect _ _ (adaptedInfraredCutoff_even D 0) false w q
  · have hz (j : ℕ) (x : ℝ × ℝ) (hx : Real.pi ≤ ‖x‖) : adaptedInfraredCutoff D j x = 0 := by
      apply (lastMode_adaptedCutoff_bounds D j x).2.2
      have hs := mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell j)
        (show 0 ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ by positivity)
      exact hs.trans_lt ((lastMode_adaptedCutoff_radius_lt_pi D).trans_le hx)
    have hq' : Real.pi ≤ ‖q'‖ := hnorm.symm ▸ le_of_not_gt hq
    simp [g, criticalMatchingShell, criticalHalfCutoff_cutoff, hz _ q (le_of_not_gt hq), hz _ q' hq']

/-- In the same finite index order, the actual bare-shell matrices at the
two conjugate characters are entrywise conjugate after the momentum
reflection and flavour exchange. The matrix carries the bare multiplier
of the stopped history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletReflectedGrid_bareCovariance
    (D : AdaptedInfraredCutoffData) (T : RGTorusShape)
    (y : Fin 3 → ℂ) (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let θ' := (torusFirstStepOrientationCharacter (fun i => conj (y i)))⁻¹
    let swap : FiniteVolumeBBFGrid Γ ≃ FiniteVolumeBBFGrid Γ :=
      { toFun := fun a => (criticalFermiExchange a.1, a.2⁻¹)
        invFun := fun a => (criticalFermiExchange a.1, a.2⁻¹)
        left_inv := by rintro ⟨w, χ⟩; fin_cases w <;> simp [criticalFermiExchange]
        right_inv := by rintro ⟨w, χ⟩; fin_cases w <;> simp [criticalFermiExchange] }
    let g := criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false
    finiteVolumeBBFGridCovariance Γ (finiteVolumeBBFFlavorTwist D.shell.p θ')
      (grid.trans swap) g =
      (finiteVolumeBBFGridCovariance Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) grid g).map conj := by
  intro Γ θ θ' swap g
  have hθ : θ' = θ⁻¹ := by
    dsimp only [θ, θ']
    rw [lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂]
  rw [hθ]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq, Matrix.map_apply,
      Equiv.trans_apply, swap, Equiv.coe_fn_mk]
    exact lastMode_ultravioletReflectedGrid_bareShell D Γ θ (grid i).1 (grid i).2
  · simp [finiteVolumeBBFGridCovariance, h]

end TiltedIsing.Impl.Transfer

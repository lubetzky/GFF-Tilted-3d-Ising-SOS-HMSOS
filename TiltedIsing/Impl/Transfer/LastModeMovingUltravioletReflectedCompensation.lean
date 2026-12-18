-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalColourExchange
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveJet
import Mathlib.Tactic

/-! # Transport of the moving quadratic compensation on the active grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped ComplexConjugate

/-- On the active annulus and retained modes, the reflected sample of
the affine compensating jet is its conjugate. The active cutoff puts
the local displacement inside the open Brillouin square, so momentum
reflection does not require a boundary-value convention
(eq. (5.21) [`eq:physical-dispersion`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletReflectedGrid_compensatingJet
    (D : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup)
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ)
    (w : Fin 2) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) (w, χ)
    let w' := criticalFermiExchange w
    let q' := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ⁻¹) (w', χ⁻¹)
    0 < adaptedInfraredCutoff D 0 q →
      0 < adaptedInfraredCutoff D 0 q' ∧
        (if w' = 0 then physicalDispersionJetPlus P q' else physicalDispersionJetMinus P q') =
          conj (if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q) := by
  intro q w' q' hactive
  have hq : ‖q‖ < Real.pi := by
    by_contra! hlarge
    have hb := (lastMode_adaptedCutoff_bounds D 0 q).2.2
    have hs := mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell 0)
      (show 0 ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ by positivity)
    exact hactive.ne' (hb (hs.trans_lt ((lastMode_adaptedCutoff_radius_lt_pi D).trans_le hlarge)))
  have hreflect : q' = -q :=
    (lastMode_ultravioletReflectedGrid_momentum D Γ θ w χ).2 hq
  rw [hreflect, adaptedInfraredCutoff_even]
  refine ⟨hactive, ?_⟩
  fin_cases w <;>
    simp [w', criticalFermiExchange, physicalDispersionJetMinus, physicalDispersionJetPlus]

set_option backward.isDefEq.respectTransparency false in
/-- Any active subgrid of the actual moving torus compensation has
entrywise conjugate diagonal samples after reflection of the physical
character and exchange of the Fermi flavours. The exterior colour
exchange contributes the additional minus sign on this diagonal form
(eq. (5.21) [`eq:physical-dispersion`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletReflectedGrid_compensatingForm
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {T : RGTorusShape}
    (y : Fin 3 → ℂ) (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y)
    (S' : LastModeMovingCoordinates T (fun i => conj (y i)))
    (hS : sourceFastSetup S.family S.member = M.physical)
    (hS' : sourceFastSetup S'.family S'.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) (e : Fin m ↪ Fin d) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p θ
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let A i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid (e i)).2⁻¹)
    let A' i := witnessMovingCompensatingJet (sourceFastSetup S'.family S'.member)
      (torusFirstStepActualModeMomentum (fun j => conj (y j)) (grid' (e i)).2⁻¹)
    (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (finiteVolumeBBFGridMomentum Γ τ (grid (e i)))) →
    bilinearForm m (Matrix.diagonal A') =
      ExteriorAlgebra.map (diracColourExchange m)
        (bilinearForm m (Matrix.diagonal fun i => -conj (A i))) := by
  intro Γ θ τ grid' A A' hactive
  rw [lastMode_causalGridDiagonal_colourExchange]
  have hθ : (torusFirstStepOrientationCharacter (fun i => conj (y i)))⁻¹ = θ⁻¹ := by
    rw [lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂]
  congr 2
  funext i
  let u := grid (e i)
  let u' := grid' (e i)
  obtain ⟨hactive', hjet⟩ := lastMode_ultravioletReflectedGrid_compensatingJet
    M.infrared M.physical Γ θ u.1 u.2 (hactive i)
  have hactive'' : 0 < adaptedInfraredCutoff M.infrared 0
      (finiteVolumeBBFGridMomentum Γ
        (finiteVolumeBBFFlavorTwist M.infrared.shell.p
          (torusFirstStepOrientationCharacter (fun j => conj (y j)))⁻¹) u') := by
    rw [hθ]
    exact hactive'
  rw [show A' i = _ from S'.compensatingJet_eq_activeFlavourJet M hS' hχ u' hactive'',
    neg_neg, show A i = _ from S.compensatingJet_eq_activeFlavourJet M hS hχ u (hactive i), hθ]
  exact hjet

end TiltedIsing.Impl.Transfer

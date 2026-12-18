-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliarySectorGas
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryImageMass
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryAllSectors

/-! # The revised signed gas on the prescribed physical sector -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped ENNReal

/-- For each matching in the prescribed physical sector, the all-sector
lift-first gas before witness enlargement is absolutely summable and gives
the physical image mass at sufficiently large inverse temperature. -/
theorem interfaceImageMass_eq_liftFirstSectorGas {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n a b),
      let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.val)
      let G := auxiliaryLiftFirstSectorGasPresentation U s t
      Summable (fun F => ‖G.weight F‖) ∧
        interfaceImageMass U t hn M = ENNReal.ofReal (∑' F, G.weight F) := by
  obtain ⟨t₀, h⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_sectorGas U
  refine ⟨t₀, fun t ht n a b hn M => ?_⟩
  dsimp only
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.val)
  obtain ⟨hs, he⟩ := h t ht s
  have hp : interfaceLiftFirstPrimitiveIn U s t
      (cylFaces (auxiliaryPeriodMap (U.sectorEquiv s)) (auxiliaryReference (U.sectorEquiv s))) =
        interfaceImageMass U t hn M :=
    interfaceLiftFirstPrimitiveIn_reference_eq_imageMass U t hn M
  rw [interfaceLiftFirstPrimitiveIn_reference_eq] at hp
  exact ⟨hs, hp.symm.trans he⟩

end TiltedIsing.Impl.Interface

/-!
## Signed completion on the prescribed sector, Proposition 4.15 [`prop:interface-perturbed-positive-completion`]

* U is the admissible perturbation, fixed before the threshold t₀.
* The inverse temperature is t and M ranges over the matchings of the
  prescribed physical sector in every allowed size and shape.
* The auxiliary sector is the actual sector belonging to M.
* The equality uses the un-enlarged signed gas and its absolute convergence.
  The enlarged-pattern polynomial requires the later overlap regrouping.
-/

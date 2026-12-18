-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleAuxiliaryMatching
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySectorGas

/-! # The signed primitive gas on RG matching sectors -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- The signed gas of the decoded matching is absolutely summable and computes its
strictly positive primitive weight. This is the sectorwise identity used before
reindexing by common torus patterns in Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]. -/
theorem interfaceRgAuxiliaryPrimitiveWeight_eq_sectorGas {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      (M : RGTorusPerfectEdgeMatching T),
      let s := U.sectorEquiv.symm
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn (interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M))
      let gas := auxiliarySectorGasPresentation U s t
      let Z := ∑' F, gas.weight F
      Summable (fun F => ‖gas.weight F‖) ∧ 0 < Z ∧
        (interfaceRgAuxiliaryPrimitiveWeight U t T n Θ₁ Θ₂ hn hL M).toReal = Z := by
  obtain ⟨tGas, hGas⟩ := interfaceAuxiliaryPrimitive_eq_sectorGas U
  obtain ⟨tPos, hPos⟩ := interfaceRgAuxiliaryPrimitiveWeight_pos_finite U
  refine ⟨max tGas tPos, ?_⟩
  intro t ht T n Θ₁ Θ₂ hn hL M
  let s := U.sectorEquiv.symm
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn (interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M))
  let gas := auxiliarySectorGasPresentation U s t
  let Z := ∑' F, gas.weight F
  obtain ⟨hs, hZ⟩ := hGas t ((le_max_left _ _).trans ht) s
  have hp := (hPos t ((le_max_right _ _).trans ht) T n Θ₁ Θ₂ hn hL M).1
  change interfaceRgAuxiliaryPrimitiveWeight U t T n Θ₁ Θ₂ hn hL M = ENNReal.ofReal Z at hZ
  rw [hZ] at hp
  have hp' : 0 < Z := ENNReal.ofReal_pos.mp hp
  refine ⟨hs, hp', ?_⟩
  change (interfaceRgAuxiliaryPrimitiveWeight U t T n Θ₁ Θ₂ hn hL M).toReal = Z
  rw [hZ, ENNReal.toReal_ofReal hp'.le]

end
end TiltedIsing.Impl.RG

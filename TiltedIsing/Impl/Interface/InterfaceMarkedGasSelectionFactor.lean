-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionEquiv
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct

/-! # Factorization over a fixed family of patterns -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)

/-- The total activity of separated families with fixed disjoint patterns is the product
of the signed pattern coefficients, provided the gas weights are absolutely summable. -/
theorem interfaceMarkedGas_selection_factor
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q)
    (hs : Summable (fun c : (interfaceMarkedGasData U hn M β t).Config =>
      ‖(interfaceMarkedGasData U hn M β t).weight c‖)) :
    (∑' F : {F : Finset (interfaceMarkedGasData U hn M β t).Config //
        ValidFamily (interfaceMarkedGasData U hn M β t).ov F ∧
          F.image (interfaceMarkedGasData U hn M β t).pattern = S},
      ∏ g ∈ F.1, interfaceMarkedGroupActivity' U hn M β t g) =
    ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P := by
  rw [interfaceMarkedGas_selection_tsum U hn M β t S hd]
  have hsub (P : {P // P ∈ S}) :
      Summable (fun g : (interfaceMarkedGasData U hn M β t).GroupsAt P.1 =>
        ‖interfaceMarkedGroupActivity' U hn M β t g.1‖) :=
    hs.comp_injective Subtype.val_injective
  have h := interfaceGas_tsum_pi_prod
    (fun P : {P // P ∈ S} => (interfaceMarkedGasData U hn M β t).GroupsAt P.1)
    (fun _ g => interfaceMarkedGroupActivity' U hn M β t g.1) hsub
  rw [← Finset.prod_attach S (fun P => interfaceMarkedPatternCoefficient U hn M β t P)]
  simpa [interfaceMarkedPatternCoefficient, GasData.coeff, interfaceMarkedGroupActivity'] using h

end
end TiltedIsing.Impl.Interface

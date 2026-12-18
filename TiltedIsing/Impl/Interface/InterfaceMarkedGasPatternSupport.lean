-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternFamily
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveSummability

/-! # Support of the marked gas coefficients -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)

/-- Every configuration pattern is contained in the reference patch. -/
theorem interfaceMarkedGas_pattern_subset_patch
    (c : (interfaceMarkedGasData U hn M β t).Config) :
    (interfaceMarkedGasData U hn M β t).pattern c ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) := by
  classical
  intro q hq
  simp only [GasData.pattern, Finset.mem_biUnion] at hq
  obtain ⟨o, _, hq⟩ := hq
  exact interfaceMarkedGas_foot_subset_patch U hn M β t o hq

/-- No group contributes the empty pattern. -/
theorem interfaceMarkedPatternCoefficient_empty :
    interfaceMarkedPatternCoefficient U hn M β t ∅ = 0 := by
  let G := interfaceMarkedGasData U hn M β t
  letI : IsEmpty (G.GroupsAt ∅) := ⟨fun g => by
    have h := interfaceMarkedGas_group_pattern_nonempty U hn M β t g.1 g.2.1
    rw [g.2.2] at h
    exact Finset.not_nonempty_empty h⟩
  simp [interfaceMarkedPatternCoefficient, GasData.coeff]

/-- A pattern outside the reference patch has zero coefficient. -/
theorem interfaceMarkedPatternCoefficient_eq_zero_of_not_subset
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hP : ¬ P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) :
    interfaceMarkedPatternCoefficient U hn M β t P = 0 := by
  let G := interfaceMarkedGasData U hn M β t
  letI : IsEmpty (G.GroupsAt P) := ⟨fun g => hP (by
    rw [← g.2.2]
    exact interfaceMarkedGas_pattern_subset_patch U hn M β t g.1)⟩
  simp [interfaceMarkedPatternCoefficient, GasData.coeff]

end
end TiltedIsing.Impl.Interface

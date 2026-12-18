-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasThinBound
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasComponents

/-! # Component part of the marked thinness correspondence -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The high-cost component contribution agrees for a gas family and its union of atoms. -/
theorem interfaceGasUnion_highCostMass (β Bc : ℝ) (𝒳 : Finset (InterfaceGasComp M))
    (h𝒳 : InterfaceGasCompatible M 𝒳) :
    interfacePerturbedHighCostMass Bc (interfacePerturbedExpandedComponents (interfaceGasUnion M 𝒳)) =
      ∑ B ∈ 𝒳, interfaceGasObjSize U hn M β Bc (Sum.inl B) := by
  classical
  rw [interfaceGasUnion_expandedComponents M 𝒳 h𝒳]
  unfold interfacePerturbedHighCostMass
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro B hB
    rfl
  · intro B hB B' hB' h
    exact Subtype.ext h

/-- A valid gas configuration has the same thinness label as its marked atom presentation. -/
theorem interfaceGasIsThin_iff_marked (β t Bc c' : ℝ)
    (c : (interfaceMarkedGasData U hn M β t).Config)
    (hc : (interfaceMarkedGasData U hn M β t).Valid c) :
    interfaceGasIsThin U hn M β t Bc c' (historyThinThreshold β) c ↔
      interfaceMarkedIsThin β Bc c' (interfaceWitnessEnlargement U β M)
        (fun m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x => interfaceMarkFaces U hn M m.1)
        (fun m => interfaceContactLabelMass U hn M m.1)
        (interfaceGasUnion M c.support.toLeft) c.support.toRight := by
  classical
  have hcompat : InterfaceGasCompatible M c.support.toLeft := by
    intro B hB B' hB' hne
    exact hc.2.1 B B' (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB))
      (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB')) hne
  have hp : (interfaceMarkedGasData U hn M β t).pattern c =
      interfaceMarkedPattern (interfaceWitnessEnlargement U β M)
        (interfaceGasUnion M c.support.toLeft)
        (c.support.toRight.biUnion (fun m => interfaceMarkFaces U hn M m.1)) := by
    rw [interfaceMarkedPattern, interfaceGasUnion_expandedComponents M _ hcompat]
    ext q
    simp only [EnlargedGas.mixedFamilyPattern, GasData.pattern, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
      Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · rintro ⟨o, ho, hq⟩
      cases o with
      | inl B => left; exact ⟨B.1, Finset.mem_image.mpr ⟨B, Finset.mem_toLeft.mpr ho, rfl⟩, hq⟩
      | inr m => right; exact ⟨m, ho, hq⟩
    · rintro (⟨B, hB, hq⟩ | ⟨m, hm, hq⟩)
      · obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        exact ⟨Sum.inl B', Finset.mem_toLeft.mp hB', hq⟩
      · exact ⟨Sum.inr m, hm, hq⟩
  have hsum : (∑ o ∈ c.support, (interfaceGasObjSize U hn M β Bc o +
        c' * interfaceGasObjMark U hn M β o)) =
      interfacePerturbedHighCostMass Bc (interfacePerturbedExpandedComponents
        (interfaceGasUnion M c.support.toLeft)) +
        c' * ∑ m ∈ c.support.toRight, (interfaceContactLabelMass U hn M m.1 : ℝ) := by
    rw [interfaceGasUnion_highCostMass U hn M β Bc _ hcompat, Finset.mul_sum]
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp only [interfaceGasObjSize, interfaceGasObjMark, mul_zero, add_zero, zero_add]
    rfl
  unfold interfaceGasIsThin interfaceMarkedIsThin
  rw [hp, hsum]

end
end TiltedIsing.Impl.Interface

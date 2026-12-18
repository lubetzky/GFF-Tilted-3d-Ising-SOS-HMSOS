-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveSummability
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsAssembly

/-! # Attachment of interaction marks to gas components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- A changed carrier plaquette forces overlap of the component and mark footprints. -/
theorem interfaceCompChange_touching (β : ℝ) (x : InterfaceContactLabelOf U hn M)
    (B : InterfaceGasComp M)
    (h : ¬ Disjoint (interfaceCompChange U hn M B)
      (U.family.carrier (interfacePhysicalContactWorld U hn M.1) x)) :
    InterfaceGasTouching U hn M β x B := by
  classical
  have hc : InterfaceGasCompatible M {B} := by
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  obtain ⟨X, hX⟩ := interfaceGasHistory_exists M {B} hc
  have hg : ({B.1} : Finset (Finset (InterfaceAtomOf M))) ∈
      interfaceHistoryGroups (interfaceMinimalEnlargement M) X := by
    rw [hX]
    simp
  obtain ⟨p, hp, hpx⟩ := Finset.not_disjoint_iff.mp h
  have hm := interfaceGroup_markFootprint_meets U hn M.1 M.2
    (interfaceMinimalEnlargement_props M) X hg x ⟨p, hp, hpx⟩
  obtain ⟨y, hy, hym⟩ := hm
  obtain ⟨q, hq, hyq⟩ := mem_interfaceFaceFootprint.mp hy
  have hq' : q ∈ interfaceWitnessEnlargement U β M B.1 := by
    apply interfaceWitnessEnlargement_cover U β M B.1
    simpa [EnlargedGas.mixedFamilyPattern, interfaceMinimalEnlargement, interfaceExpandedComponentPattern] using hq
  have href := (interfaceMinimalEnlargement_props M).ref B.1 q (by
    simpa [EnlargedGas.mixedFamilyPattern, interfaceMinimalEnlargement] using hq)
  have hmark : q ∈ interfaceMarkFaces U hn M x := by
    unfold interfaceMarkFaces interfaceFootprintFaces
    apply Finset.mem_image.mpr
    refine ⟨⟨q, href⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, hym, hyq⟩
  exact Finset.not_disjoint_iff.mpr ⟨q, hq', hmark⟩

/-- An interaction coefficient vanishes if any requested component does not touch its mark. -/
theorem interfaceCompMobius_eq_zero_of_not_touching (β : ℝ)
    (x : InterfaceContactLabelOf U hn M) (V : Finset (InterfaceGasComp M))
    (B : InterfaceGasComp M) (hB : B ∈ V)
    (h : ¬ InterfaceGasTouching U hn M β x B) :
    interfaceCompMobius U hn M x V = 0 := by
  apply interfaceCompMobius_eq_zero_of_disjoint U hn M x V B hB
  by_contra hd
  exact h (interfaceCompChange_touching U hn M β x B hd)

/-- Restricting Möbius inversion to touching component sets loses no terms. -/
theorem interfaceCompMobius_touching_sum (β : ℝ) (x : InterfaceContactLabelOf U hn M)
    (𝒳 : Finset (InterfaceGasComp M)) :
    (∑ V ∈ (𝒳.powerset.erase ∅).filter
      (fun V => ∀ B ∈ V, InterfaceGasTouching U hn M β x B),
      interfaceCompMobius U hn M x V) =
      interfaceCompContact U hn M x 𝒳 - interfaceCompContact U hn M x ∅ := by
  classical
  rw [← interfacePerturbedMobius_nonempty_eq (interfaceCompContact U hn M x) 𝒳]
  unfold interfaceCompMobius
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro V hV hnV
  have hex : ¬ ∀ B ∈ V, InterfaceGasTouching U hn M β x B := by
    intro ht
    exact hnV (Finset.mem_filter.mpr ⟨hV, ht⟩)
  push_neg at hex
  obtain ⟨B, hB, ht⟩ := hex
  exact interfaceCompMobius_eq_zero_of_not_touching U hn M β x V B hB ht

/-- The integer contact indicator used for inversion is the real contact indicator. -/
theorem interfaceCompContact_cast (x : InterfaceContactLabelOf U hn M)
    (𝒳 : Finset (InterfaceGasComp M)) :
    (interfaceCompContact U hn M x 𝒳 : ℝ) =
      contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x
        (interfaceCompToggled U hn M 𝒳) := by
  classical
  unfold interfaceCompContact contactIndicator
  split_ifs <;> simp_all

end
end TiltedIsing.Impl.Interface

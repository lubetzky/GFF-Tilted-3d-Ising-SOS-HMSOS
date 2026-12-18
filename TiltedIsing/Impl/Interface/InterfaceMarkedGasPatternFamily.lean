-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasGeometry

/-! # Pattern indexing of separated interface gas groups -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)

/-- Each component or mark object has a nonempty reference-face footprint. -/
theorem interfaceMarkedGas_object_foot_nonempty
    (o : (interfaceMarkedGasData U hn M β t).Obj) :
    ((interfaceMarkedGasData U hn M β t).foot o).Nonempty := by
  have hc : ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint ((interfaceMarkedGasData U hn M β t).foot o) : Set _)).Connected := by
    cases o with
    | inl B =>
      change ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceFaceFootprint (interfaceWitnessEnlargement U β M B.1) : Set _)).Connected
      rw [interfaceFaceFootprint_coe]
      apply interfaceWitnessEnlargement_connected
      rw [← interfaceFaceFootprint_coe]
      exact interfaceExpandedComponentPattern_footprint_connected B.1 (by rw [B.2.2.2]; simp)
    | inr m => exact interfaceMarkFaces_footprint_connected U hn M m.1
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨q, hq, _⟩ := mem_interfaceFaceFootprint.mp v.2
  exact ⟨q, hq⟩

/-- Disjoint patterns and a choice of one group per pattern give a separated family. -/
theorem interfaceMarkedGas_validFamily_image_of_disjoint_patterns
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (f : Finset (InterfaceFaceOf n Θ₁ Θ₂) → (interfaceMarkedGasData U hn M β t).Config)
    (hg : ∀ P ∈ S, IsGroup (interfaceMarkedGasData U hn M β t).ov (f P))
    (hpat : ∀ P ∈ S, (interfaceMarkedGasData U hn M β t).pattern (f P) = P)
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q) :
    ValidFamily (interfaceMarkedGasData U hn M β t).ov (S.image f) ∧
      (S.image f).image (interfaceMarkedGasData U hn M β t).pattern = S := by
  have h := validFamily_image_of_disjoint_patterns (interfaceMarkedGasData U hn M β t) S f hg hpat
    (fun _ _ a _ => interfaceMarkedGas_object_foot_nonempty U hn M β t a) hd
  refine ⟨h.1, ?_⟩
  ext P
  simpa only [Finset.mem_image] using Finset.ext_iff.mp h.2 P

/-- Every interface gas group carries a nonempty reference-face pattern. -/
theorem interfaceMarkedGas_group_pattern_nonempty
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : IsGroup (interfaceMarkedGasData U hn M β t).ov g) :
    ((interfaceMarkedGasData U hn M β t).pattern g).Nonempty := by
  have hc := interfaceMarkedGas_group_footprint_connected U hn M β t g hg
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨q, hq, _⟩ := mem_interfaceFaceFootprint.mp v.2
  exact ⟨q, hq⟩

/-- Distinct separated interface groups have distinct patterns. -/
theorem interfaceMarkedGas_family_pattern_injOn
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F) :
    Set.InjOn (interfaceMarkedGasData U hn M β t).pattern (↑F : Set _) := by
  apply pattern_injOn_family _ F hF
  intro g hg
  exact interfaceMarkedGas_group_pattern_nonempty U hn M β t g (hF.1 g hg)

/-- A selection of the unique member of a separated family over each of its patterns
reconstructs that family. -/
theorem interfaceMarkedGas_family_reconstruct
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F)
    (f : Finset (InterfaceFaceOf n Θ₁ Θ₂) → (interfaceMarkedGasData U hn M β t).Config)
    (hf : ∀ P ∈ F.image (interfaceMarkedGasData U hn M β t).pattern,
      f P ∈ F ∧ (interfaceMarkedGasData U hn M β t).pattern (f P) = P) :
    (F.image (interfaceMarkedGasData U hn M β t).pattern).image f = F := by
  ext g
  constructor
  · intro hg
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hg
    exact (hf P hP).1
  · intro hg
    have hp : (interfaceMarkedGasData U hn M β t).pattern g ∈
        F.image (interfaceMarkedGasData U hn M β t).pattern := Finset.mem_image.mpr ⟨g, hg, rfl⟩
    refine Finset.mem_image.mpr ⟨_, hp, ?_⟩
    exact interfaceMarkedGas_family_pattern_injOn U hn M β t F hF (hf _ hp).1 hg (hf _ hp).2

/-- A product indexed by the patterns of a separated family can be reindexed by its groups. -/
theorem interfaceMarkedGas_prod_patterns
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F)
    (f : Finset (InterfaceFaceOf n Θ₁ Θ₂) → ℝ) :
    ∏ P ∈ F.image (interfaceMarkedGasData U hn M β t).pattern, f P =
      ∏ g ∈ F, f ((interfaceMarkedGasData U hn M β t).pattern g) := by
  apply Finset.prod_image
  intro g hg h hh heq
  exact interfaceMarkedGas_family_pattern_injOn U hn M β t F hF hg hh heq

end
end TiltedIsing.Impl.Interface

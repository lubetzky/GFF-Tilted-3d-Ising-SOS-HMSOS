-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternFamily

/-! # Indexing separated gas families by their patterns -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)

/-- A separated family has exactly one group above each of its patterns. -/
theorem interfaceMarkedGas_existsUnique_group_at_pattern
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hP : P ∈ F.image (interfaceMarkedGasData U hn M β t).pattern) :
    ∃! g, g ∈ F ∧ (interfaceMarkedGasData U hn M β t).pattern g = P := by
  obtain ⟨g, hg, hp⟩ := Finset.mem_image.mp hP
  refine ⟨g, ⟨hg, hp⟩, ?_⟩
  intro g' hg'
  exact interfaceMarkedGas_family_pattern_injOn U hn M β t F hF hg'.1 hg
    (hg'.2.trans hp.symm)

/-- A separated family's patterns are pairwise disjoint. -/
theorem interfaceMarkedGas_family_patterns_disjoint
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F)
    {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : P ∈ F.image (interfaceMarkedGasData U hn M β t).pattern)
    (hQ : Q ∈ F.image (interfaceMarkedGasData U hn M β t).pattern)
    (hne : P ≠ Q) : Disjoint P Q := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hQ
  apply pattern_disjoint_of_separated
  exact hF.2 g hg h hh (fun he => hne (congrArg _ he))

/-- The unique group in a separated family above a specified pattern. -/
def interfaceMarkedGas_familyChoice
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F)
    (P : {P // P ∈ F.image (interfaceMarkedGasData U hn M β t).pattern}) :
    (interfaceMarkedGasData U hn M β t).GroupsAt P.1 :=
  let h := (interfaceMarkedGas_existsUnique_group_at_pattern U hn M β t F hF P.1 P.2).exists
  ⟨Classical.choose h, hF.1 _ (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- The selected group belongs to the original separated family. -/
theorem interfaceMarkedGas_familyChoice_mem
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F)
    (P : {P // P ∈ F.image (interfaceMarkedGasData U hn M β t).pattern}) :
    (interfaceMarkedGas_familyChoice U hn M β t F hF P).1 ∈ F := by
  exact (Classical.choose_spec
    (interfaceMarkedGas_existsUnique_group_at_pattern U hn M β t F hF P.1 P.2).exists).1

/-- Selecting the group above each pattern recovers the original family. -/
theorem interfaceMarkedGas_familyChoice_image
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F) :
    (F.image (interfaceMarkedGasData U hn M β t).pattern).attach.image
      (fun P => (interfaceMarkedGas_familyChoice U hn M β t F hF P).1) = F := by
  ext g
  constructor
  · intro hg
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hg
    exact interfaceMarkedGas_familyChoice_mem U hn M β t F hF P
  · intro hg
    let P : {P // P ∈ F.image (interfaceMarkedGasData U hn M β t).pattern} :=
      ⟨(interfaceMarkedGasData U hn M β t).pattern g, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨P, Finset.mem_attach _ _, ?_⟩
    apply interfaceMarkedGas_family_pattern_injOn U hn M β t F hF
      (interfaceMarkedGas_familyChoice_mem U hn M β t F hF P) hg
    exact (interfaceMarkedGas_familyChoice U hn M β t F hF P).2.2

/-- A choice of one group above each of a disjoint collection of patterns is a separated family,
and its pattern image is the original collection. -/
theorem interfaceMarkedGas_selection_family
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q)
    (f : ∀ P : {P // P ∈ S}, (interfaceMarkedGasData U hn M β t).GroupsAt P.1) :
    let F := S.attach.image (fun P => (f P).1)
    ValidFamily (interfaceMarkedGasData U hn M β t).ov F ∧
      F.image (interfaceMarkedGasData U hn M β t).pattern = S := by
  dsimp only
  constructor
  · constructor
    · intro g hg
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hg
      exact (f P).2.1
    · intro g hg h hh hne
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hh
      apply separated_of_pattern_disjoint (interfaceMarkedGasData U hn M β t)
      · intro a ha
        exact interfaceMarkedGas_object_foot_nonempty U hn M β t a
      · rw [(f P).2.2, (f Q).2.2]
        apply hd P.1 P.2 Q.1 Q.2
        intro he
        apply hne
        have : P = Q := Subtype.ext he
        subst Q
        rfl
  · ext P
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨g, ⟨Q, rfl⟩, hg⟩
      rw [← hg, (f Q).2.2]
      exact Q.2
    · intro hP
      exact ⟨(f ⟨P, hP⟩).1, ⟨⟨P, hP⟩, rfl⟩, (f ⟨P, hP⟩).2.2⟩

/-- Distinct selections over a fixed collection give distinct families. -/
theorem interfaceMarkedGas_selection_injective
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (f g : ∀ P : {P // P ∈ S}, (interfaceMarkedGasData U hn M β t).GroupsAt P.1)
    (h : S.attach.image (fun P => (f P).1) = S.attach.image (fun P => (g P).1)) :
    f = g := by
  funext P
  apply Subtype.ext
  have hm : (f P).1 ∈ S.attach.image (fun Q => (g Q).1) := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨P, Finset.mem_attach _ _, rfl⟩
  obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp hm
  have hp : Q = P := by
    apply Subtype.ext
    have he := congrArg (interfaceMarkedGasData U hn M β t).pattern hQ
    simpa only [(g Q).2.2, (f P).2.2] using he
  subst Q
  exact hQ.symm

/-- Every separated family with pattern image `S` arises from a selection over `S`. -/
theorem interfaceMarkedGas_selection_surjective
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (F : Finset (interfaceMarkedGasData U hn M β t).Config)
    (hF : ValidFamily (interfaceMarkedGasData U hn M β t).ov F)
    (hS : F.image (interfaceMarkedGasData U hn M β t).pattern = S) :
    ∃ f : ∀ P : {P // P ∈ S}, (interfaceMarkedGasData U hn M β t).GroupsAt P.1,
      S.attach.image (fun P => (f P).1) = F := by
  subst S
  exact ⟨interfaceMarkedGas_familyChoice U hn M β t F hF,
    interfaceMarkedGas_familyChoice_image U hn M β t F hF⟩

end
end TiltedIsing.Impl.Interface

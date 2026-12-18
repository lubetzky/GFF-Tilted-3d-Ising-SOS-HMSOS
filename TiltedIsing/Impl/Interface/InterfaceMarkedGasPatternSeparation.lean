-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAbstract

/-! # Footprint separation for marked gas configurations -/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical
noncomputable section

variable {Face : Type} (G : GasData Face)

/-- Separated configurations have disjoint face patterns. -/
theorem pattern_disjoint_of_separated {g h : G.Config} (hs : Separated G.ov g h) :
    Disjoint (G.pattern g) (G.pattern h) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hy
  exact (hs a ha b hb).2 (by
    rw [GasData.ov, Finset.disjoint_left]
    exact fun hd => hd hxa hxb)

/-- Disjoint face patterns separate configurations when every used footprint is nonempty. -/
theorem separated_of_pattern_disjoint {g h : G.Config}
    (hne : ∀ a ∈ g.support, (G.foot a).Nonempty)
    (hd : Disjoint (G.pattern g) (G.pattern h)) : Separated G.ov g h := by
  intro a ha b hb
  have hfoot : Disjoint (G.foot a) (G.foot b) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact Finset.disjoint_left.mp hd (Finset.mem_biUnion.mpr ⟨a, ha, hxa⟩)
      (Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩)
  refine ⟨?_, ?_⟩
  · intro hab
    subst b
    obtain ⟨x, hx⟩ := hne a ha
    exact Finset.disjoint_left.mp hfoot hx hx
  · exact fun hov => hov hfoot

/-- The pattern map is injective on a separated family with nonempty patterns. -/
theorem pattern_injOn_family (F : Finset G.Config) (hF : ValidFamily G.ov F)
    (hne : ∀ g ∈ F, (G.pattern g).Nonempty) :
    Set.InjOn G.pattern (↑F : Set G.Config) := by
  intro g hg h hh heq
  by_contra hgh
  have hd := pattern_disjoint_of_separated G (hF.2 g hg h hh hgh)
  rw [heq] at hd
  obtain ⟨x, hx⟩ := hne h hh
  exact Finset.disjoint_left.mp hd hx hx

/-- Choosing one group over each of a pairwise disjoint family of patterns produces a
separated gas family. -/
theorem validFamily_image_of_disjoint_patterns (S : Finset (Finset Face))
    (f : Finset Face → G.Config)
    (hg : ∀ P ∈ S, IsGroup G.ov (f P))
    (hpat : ∀ P ∈ S, G.pattern (f P) = P)
    (hne : ∀ P ∈ S, ∀ a ∈ (f P).support, (G.foot a).Nonempty)
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q) :
    ValidFamily G.ov (S.image f) ∧ (S.image f).image G.pattern = S := by
  constructor
  · constructor
    · intro g h
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h
      exact hg P hP
    · intro g hg' h hh hgh
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hg'
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hh
      apply separated_of_pattern_disjoint G (hne P hP)
      rw [hpat P hP, hpat Q hQ]
      exact hd P hP Q hQ (fun he => hgh (congrArg f he))
  · ext P
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨g, ⟨Q, hQ, rfl⟩, h⟩
      rw [← h, hpat Q hQ]
      exact hQ
    · intro hP
      exact ⟨f P, ⟨P, hP, rfl⟩, hpat P hP⟩

end
end TiltedIsing.Impl.Interface.MarkedGas

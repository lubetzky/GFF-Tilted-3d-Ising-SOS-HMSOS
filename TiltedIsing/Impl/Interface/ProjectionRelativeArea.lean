-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionNegativeFaces

/-! # Relative area and negative faces of finite planar modifications

Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`] interpret the planar area difference
relatively. We sum the difference of the two actual face indicators;
finite spin disagreement makes this a finite sum. Telescoping the signed
face indicators proves that the relative area is twice the number of
negative faces, without an assumed incidence or flux identity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set Function TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

/-- A finite modification in the plane, Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. -/
def FinitePlaneInterfaceModification (reference : Cube → Bool) :=
  {σ : Cube → Bool // {c | σ c ≠ reference c}.Finite}

/-- Relative area: the finite sum of the difference of the actual
unoriented face indicators (Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
def interfacePlaneRelativeArea {reference : Cube → Bool}
    (L : FinitePlaneInterfaceModification reference) : ℤ :=
  ∑ᶠ b : Bond, ((if L.1 b.1 ≠ L.1 (b.1 + TiltedIsing.unitVec b.2) then 1 else 0) -
    (if reference b.1 ≠ reference (b.1 + TiltedIsing.unitVec b.2) then 1 else 0))

/-- Shifting the base of each directional bond to its other endpoint
permutes the entire bond carrier. -/
def interfaceBondEndpointEquiv : Bond ≃ Bond where
  toFun b := (b.1 + TiltedIsing.unitVec b.2, b.2)
  invFun b := (b.1 - TiltedIsing.unitVec b.2, b.2)
  left_inv b := by simp
  right_inv b := by simp

/-- Negative faces of a finite modification of a monotone reference
are finite. Each has at least one changed endpoint. -/
theorem interfaceNegativeFaces_finite {reference : Cube → Bool}
    (L : FinitePlaneInterfaceModification reference) (href : Monotone3 reference) :
    (interfaceNegativeFaces L.1).Finite := by
  have hf := L.2.prod (Set.toFinite (Set.univ : Set (Fin 3)))
  apply (hf.union (hf.image (fun b : Bond =>
    (b.1 - TiltedIsing.unitVec b.2, b.2)))).subset
  intro b hb
  by_cases hc : L.1 b.1 ≠ reference b.1
  · exact Or.inl ⟨hc, Set.mem_univ _⟩
  · have ht : L.1 (b.1 + TiltedIsing.unitVec b.2) ≠
        reference (b.1 + TiltedIsing.unitVec b.2) := by
      intro he
      have hr : reference b.1 = true := by
        have h := href (b.1 + TiltedIsing.unitVec b.2) b.2 (he ▸ hb.2)
        simpa using h
      have hc' := not_ne_iff.mp hc
      rw [← hc', hb.1] at hr
      cases hr
    exact Or.inr ⟨(b.1 + TiltedIsing.unitVec b.2, b.2),
      ⟨ht, Set.mem_univ _⟩, by simp⟩

/-- Telescoping signed face differences gives the exact negative-face
formula for the relative planar area, the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. -/
theorem interfacePlaneRelativeArea_eq_twice_negativeFaces
    {reference : Cube → Bool} (L : FinitePlaneInterfaceModification reference)
    (href : Monotone3 reference) :
    interfacePlaneRelativeArea L = 2 * (interfaceNegativeFaces L.1).ncard := by
  let d : Bond → ℤ := fun b => crossingOccupancy (L.1 b.1) - crossingOccupancy (reference b.1)
  let e : Bond → ℤ := fun b => d (interfaceBondEndpointEquiv b)
  let neg : Bond → ℤ := fun b => if b ∈ interfaceNegativeFaces L.1 then 1 else 0
  have hd : HasFiniteSupport d := by
    apply (L.2.prod (Set.toFinite (Set.univ : Set (Fin 3)))).subset
    intro b hb
    refine ⟨?_, Set.mem_univ _⟩
    intro he
    exact hb (by simp [d, he])
  have he : HasFiniteSupport e :=
    hd.comp_of_injective interfaceBondEndpointEquiv.injective
  have hn : HasFiniteSupport neg := by
    apply (interfaceNegativeFaces_finite L href).subset
    intro b hb
    by_contra h
    exact hb (by simp [neg, h])
  have hp : ∀ b : Bond,
      ((if L.1 b.1 ≠ L.1 (b.1 + TiltedIsing.unitVec b.2) then 1 else 0) -
        (if reference b.1 ≠ reference (b.1 + TiltedIsing.unitVec b.2) then 1 else 0) : ℤ) =
        (d b - e b) + 2 * neg b := by
    intro b
    have hm : reference (b.1 + TiltedIsing.unitVec b.2) = true → reference b.1 = true := by
      intro h
      simpa using href (b.1 + TiltedIsing.unitVec b.2) b.2 h
    cases h₀ : L.1 b.1 <;>
      cases h₁ : L.1 (b.1 + TiltedIsing.unitVec b.2) <;>
      cases hr₀ : reference b.1 <;>
      cases hr₁ : reference (b.1 + TiltedIsing.unitVec b.2) <;>
      simp_all [d, e, neg, interfaceBondEndpointEquiv, interfaceNegativeFaces,
        crossingOccupancy]
  unfold interfacePlaneRelativeArea
  simp_rw [hp]
  have hn2 : HasFiniteSupport (fun b => 2 * neg b) := by
    apply hn.subset
    intro b hb
    contrapose! hb
    simp only [mem_support, not_not] at hb ⊢
    rw [hb, mul_zero]
  have hadd : (∑ᶠ b, ((d b - e b) + 2 * neg b)) =
      (∑ᶠ b, (d b - e b)) + ∑ᶠ b, 2 * neg b :=
    finsum_add_distrib (f := fun b => d b - e b) (hd.sub he) hn2
  have hsub : (∑ᶠ b, (d b - e b)) = (∑ᶠ b, d b) - ∑ᶠ b, e b :=
    finsum_sub_distrib hd he
  rw [hadd, hsub, ← mul_finsum' neg 2 hn]
  have hsum : (∑ᶠ b, e b) = ∑ᶠ b, d b :=
    finsum_comp_equiv (f := d) interfaceBondEndpointEquiv
  rw [hsum, sub_self, zero_add]
  congr 1
  let hfin := interfaceNegativeFaces_finite L href
  rw [finsum_eq_sum_of_support_subset neg (s := hfin.toFinset)]
  · calc
      ∑ b ∈ hfin.toFinset, neg b = ∑ _b ∈ hfin.toFinset, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact if_pos (hfin.mem_toFinset.mp hb)
      _ = (interfaceNegativeFaces L.1).ncard := by
        simp [Set.ncard_eq_toFinset_card _ hfin]
  · intro b hb
    apply hfin.mem_toFinset.mpr
    by_contra h
    exact hb (by simp [neg, h])

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionRelativeArea

/-! # Finite relative flux on physical cube quotients

The signed-face telescoping in the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`] works on an additive
cube quotient as well as on the cover. Directions are retained as
labels, so loops and parallel edges cause no loss of incidences.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set Function
noncomputable section
open scoped Classical

variable {A : Type*} [AddCommGroup A]

/-- The negative geometric edge orbits with directional labels. -/
def directedNegativeFaces (steps : Fin 3 → A) (σ : A → Bool) : Set (A × Fin 3) :=
  {b | σ b.1 = false ∧ σ (b.1 + steps b.2) = true}

/-- Rebase each direction-labelled edge at its other endpoint. -/
def directedEndpointEquiv (steps : Fin 3 → A) : (A × Fin 3) ≃ (A × Fin 3) where
  toFun b := (b.1 + steps b.2, b.2)
  invFun b := (b.1 - steps b.2, b.2)
  left_inv b := by simp
  right_inv b := by simp

/-- Finite spin changes against a monotone spin have finitely many
negative faces, on the plane or any physical additive quotient. -/
theorem directedNegativeFaces_finite (steps : Fin 3 → A) (σ reference : A → Bool)
    (hfinite : {c | σ c ≠ reference c}.Finite)
    (href : ∀ c i, reference (c + steps i) = true → reference c = true) :
    (directedNegativeFaces steps σ).Finite := by
  have hf := hfinite.prod (Set.toFinite (Set.univ : Set (Fin 3)))
  apply (hf.union (hf.image (fun b : A × Fin 3 => (b.1 - steps b.2, b.2)))).subset
  intro b hb
  by_cases hc : σ b.1 ≠ reference b.1
  · exact Or.inl ⟨hc, Set.mem_univ _⟩
  · have ht : σ (b.1 + steps b.2) ≠ reference (b.1 + steps b.2) := by
      intro he
      have hr := href b.1 b.2 (he ▸ hb.2)
      have hc' := not_ne_iff.mp hc
      rw [← hc', hb.1] at hr
      cases hr
    exact Or.inr ⟨(b.1 + steps b.2, b.2), ⟨ht, Set.mem_univ _⟩, by simp⟩

/-- Actual relative unsigned area equals twice the negative-face count.
The signed flux is telescoped by an equivalence of all geometric edge
orbits; it is not a hypothesis of this theorem. -/
theorem finiteRelativeFlux_eq_twice_negative (steps : Fin 3 → A) (σ reference : A → Bool)
    (hfinite : {c | σ c ≠ reference c}.Finite)
    (href : ∀ c i, reference (c + steps i) = true → reference c = true) :
    (∑ᶠ b : A × Fin 3,
      ((if σ b.1 ≠ σ (b.1 + steps b.2) then 1 else 0) -
        (if reference b.1 ≠ reference (b.1 + steps b.2) then 1 else 0) : ℤ)) =
      2 * (directedNegativeFaces steps σ).ncard := by
  let d : A × Fin 3 → ℤ := fun b => crossingOccupancy (σ b.1) - crossingOccupancy (reference b.1)
  let e : A × Fin 3 → ℤ := fun b => d (directedEndpointEquiv steps b)
  let neg : A × Fin 3 → ℤ := fun b => if b ∈ directedNegativeFaces steps σ then 1 else 0
  have hd : HasFiniteSupport d := by
    apply (hfinite.prod (Set.toFinite (Set.univ : Set (Fin 3)))).subset
    intro b hb
    refine ⟨?_, Set.mem_univ _⟩
    intro he
    exact hb (by simp [d, he])
  have he : HasFiniteSupport e := hd.comp_of_injective (directedEndpointEquiv steps).injective
  let hfin := directedNegativeFaces_finite steps σ reference hfinite href
  have hn : HasFiniteSupport neg := by
    apply hfin.subset
    intro b hb
    by_contra h
    exact hb (by simp [neg, h])
  have hp : ∀ b : A × Fin 3,
      ((if σ b.1 ≠ σ (b.1 + steps b.2) then 1 else 0) -
        (if reference b.1 ≠ reference (b.1 + steps b.2) then 1 else 0) : ℤ) =
        (d b - e b) + 2 * neg b := by
    intro b
    have hm := href b.1 b.2
    cases h₀ : σ b.1 <;> cases h₁ : σ (b.1 + steps b.2) <;>
      cases hr₀ : reference b.1 <;> cases hr₁ : reference (b.1 + steps b.2) <;>
      simp_all [d, e, neg, directedEndpointEquiv, directedNegativeFaces, crossingOccupancy]
  simp_rw [hp]
  have hn2 : HasFiniteSupport (fun b => 2 * neg b) :=
    HasFiniteSupport.mul_right (fun _ => 2) hn
  have hadd : (∑ᶠ b, ((d b - e b) + 2 * neg b)) =
      (∑ᶠ b, (d b - e b)) + ∑ᶠ b, 2 * neg b :=
    finsum_add_distrib (f := fun b => d b - e b) (hd.sub he) hn2
  have hsub : (∑ᶠ b, (d b - e b)) = (∑ᶠ b, d b) - ∑ᶠ b, e b :=
    finsum_sub_distrib hd he
  have hsum : (∑ᶠ b, e b) = ∑ᶠ b, d b :=
    finsum_comp_equiv (f := d) (directedEndpointEquiv steps)
  rw [hadd, hsub, ← mul_finsum' neg 2 hn, hsum, sub_self, zero_add]
  congr 1
  rw [finsum_eq_sum_of_support_subset neg (s := hfin.toFinset)]
  · calc
      ∑ b ∈ hfin.toFinset, neg b = ∑ _b ∈ hfin.toFinset, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact if_pos (hfin.mem_toFinset.mp hb)
      _ = (directedNegativeFaces steps σ).ncard := by
        simp [Set.ncard_eq_toFinset_card _ hfin]
  · intro b hb
    apply hfin.mem_toFinset.mpr
    by_contra h
    exact hb (by simp [neg, h])

end
end TiltedIsing.Impl.Interface

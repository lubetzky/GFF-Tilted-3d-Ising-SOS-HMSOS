-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionQuotientSpin
public import TiltedIsing.Impl.Interface.ProjectionFiniteFlux

/-! # Relative area on the actual physical cylinder

See the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]: direction-labelled face orbits, rather than edges
of a simple graph, give the signed area identity also on small tori.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set Function TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- Physical unit steps on the cube quotient, with direction retained. -/
def interfaceQuotientSteps (i : Fin 3) :
    PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
  QuotientAddGroup.mk (TiltedIsing.unitVec i)

/-- Actual unoriented geometric face orbits of a periodic surface. -/
def interfaceQuotientBondFaces (σ : PeriodicTorusSurface n Θ₁ Θ₂) :=
  {b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3 |
    interfaceQuotientSpin σ b.1 ≠ interfaceQuotientSpin σ (b.1 + interfaceQuotientSteps b.2)}

theorem interfaceQuotientBondFaces_mk (σ : PeriodicTorusSurface n Θ₁ Θ₂) (b : Bond) :
    (QuotientAddGroup.mk b.1, b.2) ∈ interfaceQuotientBondFaces σ ↔
      IsReferencePlaquette σ.1 b := by
  simp only [interfaceQuotientBondFaces, mem_setOf_eq, interfaceQuotientSteps,
    ← QuotientAddGroup.mk_add, interfaceQuotientSpin_mk, IsReferencePlaquette]

/-- Forgetting the occupied-side label gives exactly the unsigned faces. -/
theorem interfaceQuotientBondFaces_eq_image (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    interfaceQuotientBondFaces σ = Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ σ.1 := by
  ext b
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective b.1
  rcases b with ⟨_, i⟩
  dsimp only at hc
  subst hc
  constructor
  · intro hb
    exact ⟨((QuotientAddGroup.mk c, i), σ.1 c),
      ⟨((c, i), σ.1 c), ⟨(interfaceQuotientBondFaces_mk σ (c, i)).mp hb, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, he⟩
    rw [← he]
    exact (interfaceQuotientBondFaces_mk σ r.1).mpr hr.1

/-- One actual occupied-side label per unsigned face orbit. -/
theorem interfaceQuotientFaces_fst_injOn (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    Set.InjOn Prod.fst (interfaceQuotientFaces n Θ₁ Θ₂ σ.1) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
  have ha' := ha
  have hb' : (b.1, a.2) ∈ orientedReferenceFaces σ.1 := by
    apply (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ σ.property.choose σ.1
      σ.property.choose_spec (b.1, a.2)).mp
    have he' : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (a.1, a.2) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (b.1, a.2) :=
      Prod.ext he rfl
    exact he' ▸ ⟨a, ha, rfl⟩
  exact Prod.ext he (hb'.2.symm.trans hb.2)

/-- The actual geometric face orbits have the frozen physical area. -/
theorem interfaceQuotientBondFaces_finite_area (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (interfaceQuotientBondFaces σ).Finite ∧
      (interfaceQuotientBondFaces σ).ncard = TiltedIsing.isingEnergy n σ.1 := by
  obtain ⟨hf, hc⟩ := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ σ.property.choose
    σ.1 σ.property.choose_spec
  rw [interfaceQuotientBondFaces_eq_image]
  exact ⟨hf.image _, (interfaceQuotientFaces_fst_injOn σ).ncard_image.trans hc⟩

/-- A monotone reference has no negative physical orbit step. -/
theorem interfaceQuotientSpin_monotone (reference : PeriodicTorusSurface n Θ₁ Θ₂)
    (href : Monotone3 reference.1) : ∀ c i,
    interfaceQuotientSpin reference (c + interfaceQuotientSteps i) = true →
      interfaceQuotientSpin reference c = true := by
  intro c i hc
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  simp only [interfaceQuotientSteps, ← QuotientAddGroup.mk_add,
    interfaceQuotientSpin_mk] at hc ⊢
  simpa using href (c + TiltedIsing.unitVec i) i hc

/-- Signed relative flux on actual physical face orbits, the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`].
All finiteness and flux conditions are discharged from the fixed ends
and monotone reference. -/
theorem interfaceQuotientAreaDifference_eq_twice_negative
    (σ reference : PeriodicTorusSurface n Θ₁ Θ₂) (href : Monotone3 reference.1) :
    (TiltedIsing.isingEnergy n σ.1 : ℤ) - TiltedIsing.isingEnergy n reference.1 =
      2 * (directedNegativeFaces interfaceQuotientSteps (interfaceQuotientSpin σ)).ncard := by
  let f := fun b => if b ∈ interfaceQuotientBondFaces σ then (1 : ℤ) else 0
  let g := fun b => if b ∈ interfaceQuotientBondFaces reference then (1 : ℤ) else 0
  have hfinite (τ : PeriodicTorusSurface n Θ₁ Θ₂) :
      HasFiniteSupport (fun b => if b ∈ interfaceQuotientBondFaces τ then (1 : ℤ) else 0) := by
    apply (interfaceQuotientBondFaces_finite_area τ).1.subset
    intro b hb
    by_contra h
    exact hb (by simp [h])
  have hsum (τ : PeriodicTorusSurface n Θ₁ Θ₂) :
      (∑ᶠ b, if b ∈ interfaceQuotientBondFaces τ then (1 : ℤ) else 0) =
        TiltedIsing.isingEnergy n τ.1 := by
    let hf := (interfaceQuotientBondFaces_finite_area τ).1
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
    · have he : (∑ b ∈ hf.toFinset,
          if b ∈ interfaceQuotientBondFaces τ then (1 : ℤ) else 0) = hf.toFinset.card := by
        calc
          _ = ∑ _b ∈ hf.toFinset, (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro b hb
            exact if_pos (hf.mem_toFinset.mp hb)
          _ = _ := by simp
      rw [he, ← Set.ncard_eq_toFinset_card _ hf,
        (interfaceQuotientBondFaces_finite_area τ).2]
    · intro b hb
      apply hf.mem_toFinset.mpr
      by_contra h
      exact hb (by simp [h])
  have h := finiteRelativeFlux_eq_twice_negative interfaceQuotientSteps
    (interfaceQuotientSpin σ) (interfaceQuotientSpin reference)
    (interfaceQuotientSpin_disagreement_finite σ reference)
    (interfaceQuotientSpin_monotone reference href)
  have hs : (∑ᶠ b, (f b - g b)) = (∑ᶠ b, f b) - ∑ᶠ b, g b :=
    finsum_sub_distrib (hfinite σ) (hfinite reference)
  have h' : (∑ᶠ b, (f b - g b)) =
      2 * (directedNegativeFaces interfaceQuotientSteps (interfaceQuotientSpin σ)).ncard := by
    simpa only [f, g, interfaceQuotientBondFaces, Set.mem_setOf_eq] using h
  rw [hs] at h'
  simpa only [f, g, hsum] using h'

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier
public import TiltedIsing.Impl.Interface.ProjectionExcessPlane

/-! # Actual spins and finite changes on the physical cylinder

The periodic interface of Lemma 3.29 [`lem:interface-perturbed-projection-excess`] is a function on the
physical cube quotient, with fixed spins outside a finite tilted band.
Two such configurations differ on finitely many cube orbits. This
finiteness is derived from their ends, not assumed for projection counts.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Actual spin on the physical cylinder; every lift has the same spin. -/
def interfaceQuotientSpin (σ : PeriodicTorusSurface n Θ₁ Θ₂)
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) : Bool :=
  σ.1 (QuotientAddGroup.mk_surjective q).choose

/-- The descended spin agrees with every representative cube. -/
theorem interfaceQuotientSpin_mk (σ : PeriodicTorusSurface n Θ₁ Θ₂) (c : Cube) :
    interfaceQuotientSpin σ (QuotientAddGroup.mk c) = σ.1 c := by
  let d := (QuotientAddGroup.mk_surjective
    (QuotientAddGroup.mk c : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂))).choose
  have hd : (QuotientAddGroup.mk d :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) = QuotientAddGroup.mk c :=
    (QuotientAddGroup.mk_surjective (QuotientAddGroup.mk c)).choose_spec
  have hp := QuotientAddGroup.eq_iff_sub_mem.mp hd
  rw [interface_quotientPhysicalPeriods] at hp
  exact (spin_eq_of_period n Θ₁ Θ₂ σ.property.choose σ.1 σ.property.choose_spec
    ((mem_physicalLattice n Θ₁ Θ₂ _).mp hp)).symm

private theorem lineDisagreement_finite (f g : ℤ → Bool) (hf : HasEnds f) (hg : HasEnds g) :
    {z | f z ≠ g z}.Finite := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hf
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hg
  apply (Set.finite_Ico (min a c) (max b d)).subset
  intro z hz
  constructor
  · by_contra h
    exact hz ((ha z (by omega)).trans (hc z (by omega)).symm)
  · by_contra h
    exact hz ((hb z (by omega)).trans (hd z (by omega)).symm)

/-- Two periodic fixed-end surfaces differ on finitely many physical
cube orbits, even with arbitrarily distant transitions. -/
theorem interfaceQuotientSpin_disagreement_finite
    (σ reference : PeriodicTorusSurface n Θ₁ Θ₂) :
    {q | interfaceQuotientSpin σ q ≠ interfaceQuotientSpin reference q}.Finite := by
  let C := PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
  let U := Fin (n : ℕ) × Fin (n : ℕ)
  let line : U → ℤ → Cube := fun u z => ((u.1 : ℕ), (u.2 : ℕ), z)
  have hs := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ σ.property.choose σ.1 σ.property.choose_spec
  have hr := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ reference.property.choose
    reference.1 reference.property.choose_spec
  have hf : ∀ u : U, {z | σ.1 (line u z) ≠ reference.1 (line u z)}.Finite := by
    intro u
    apply lineDisagreement_finite
    · have hh := hs 2 ((u.1 : ℕ), (u.2 : ℕ), 0)
      change HasEnds (fun z => σ.1 (line u z)) at hh
      exact hh
    · have hh := hr 2 ((u.1 : ℕ), (u.2 : ℕ), 0)
      change HasEnds (fun z => reference.1 (line u z)) at hh
      exact hh
  have hfin : (⋃ u : U, (fun z => (QuotientAddGroup.mk (line u z) : C)) ''
      {z | σ.1 (line u z) ≠ reference.1 (line u z)}).Finite :=
    Set.finite_iUnion (fun u => (hf u).image _)
  apply hfin.subset
  intro q hq
  change interfaceQuotientSpin σ q ≠ interfaceQuotientSpin reference q at hq
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨d, hp, hx, hx', hy, hy'⟩ := exists_fundamental_cube n Θ₁ Θ₂ c
  let u : U := (⟨d.1.toNat, by omega⟩, ⟨d.2.1.toNat, by omega⟩)
  have hline : line u d.2.2 = d := by
    simp [line, u, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  have he : (QuotientAddGroup.mk d : C) = QuotientAddGroup.mk c := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [interface_quotientPhysicalPeriods]
    exact (mem_physicalLattice n Θ₁ Θ₂ _).mpr hp
  apply Set.mem_iUnion.mpr
  refine ⟨u, d.2.2, ?_, ?_⟩
  · change σ.1 (line u d.2.2) ≠ reference.1 (line u d.2.2)
    rw [hline]
    simpa only [← interfaceQuotientSpin_mk σ, ← interfaceQuotientSpin_mk reference, he]
      using hq
  · simpa only [hline] using he

end
end TiltedIsing.Impl.Interface

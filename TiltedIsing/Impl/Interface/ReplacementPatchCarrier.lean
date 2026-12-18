-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberBudget
public import TiltedIsing.Impl.Interface.RemovedFaces
public import TiltedIsing.Impl.Interface.TranslateBoundary

/-! # Physical face orbits for replacement patches

The patch in the proof of Proposition 3.25 [`prop:interface-positive-budget`] is counted on the physical torus. These
helpers retain oriented face orbits and identify their cardinality with
the physical energy. They do not assert the activity estimate or
the full replacement-patch budget node.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos

theorem interface_quotientPhysicalPeriods (n Θ₁ Θ₂ : ℕ+) :
    quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) =
      physicalLattice n Θ₁ Θ₂ := by
  have hp (p : ℤ × ℤ) :
      quotientPhysicalPeriod (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (tiltedTorusPeriodClass n p) = physicalPeriods n Θ₁ Θ₂ p := by
    change (((n : ℕ) : ℤ) * p.1, ((n : ℕ) : ℤ) * p.2,
      tiltedTorusHeightOffset n Θ₁ Θ₂ (tiltedTorusPeriodClass n p)) = _
    rw [tiltedTorusHeightOffset_apply]
    apply Prod.ext
    · dsimp [physicalPeriods]
      ring
    · apply Prod.ext
      · dsimp [physicalPeriods]
        ring
      · dsimp [physicalPeriods, tiltedTorusOffsetSource]
        ring
  ext c
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨a, ha⟩ := p.property
    have he : p = tiltedTorusPeriodClass n a := Subtype.ext ha.symm
    exact ⟨a, (hp a).symm.trans (congrArg _ he.symm)⟩
  · rintro ⟨p, rfl⟩
    exact ⟨tiltedTorusPeriodClass n p, hp p⟩

/-- Reference face orbits for an arbitrary physical surface, including the
nonmonotone intermediate surfaces of the proof of Proposition 3.25 [`prop:interface-positive-budget`]. This uses the
existing oriented physical quotient carrier. -/
def interfaceQuotientFaces (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' orientedReferenceFaces σ

/-- Equal physical face orbits have equivalent reference membership. -/
theorem orientedReferenceFaces_mem_of_orbit_eq (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ orientedReferenceFaces σ ↔ r ∈ orientedReferenceFaces σ := by
  have hc := congrArg (fun q => q.1.1) he
  have hj : q.1.2 = r.1.2 := congrArg (fun q => q.1.2) he
  have hb : q.2 = r.2 := congrArg (fun a : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => a.2) he
  have hp : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (q.1.1 - r.1.1) := by
    apply (mem_physicalLattice n Θ₁ Θ₂ _).mp
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hs := spin_eq_of_period n Θ₁ Θ₂ M σ hσ hp
  have ht := spin_eq_of_period n Θ₁ Θ₂ M σ hσ
    (show TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (q.1.1 + TiltedIsing.unitVec q.1.2 -
        (r.1.1 + TiltedIsing.unitVec r.1.2)) by
      simpa only [hj, add_sub_add_right_eq_sub] using hp)
  simp only [orientedReferenceFaces, mem_ofPred_eq, IsReferencePlaquette, hs, ht, hb]

theorem mem_interfaceQuotientFaces_iff (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (q : OrientedReferenceFace) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      interfaceQuotientFaces n Θ₁ Θ₂ σ ↔ q ∈ orientedReferenceFaces σ := by
  constructor
  · rintro ⟨r, hr, he⟩
    exact (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ M σ hσ r q he).mp hr
  · intro hq
    exact ⟨q, hq, rfl⟩

/-- A fundamental physical cell supplies exactly one representative of
each oriented reference-face orbit (the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/
theorem interfaceQuotientFaces_eq_cell_image (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    interfaceQuotientFaces n Θ₁ Θ₂ σ =
      (fun b : Bond => quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (b, σ b.1)) '' interfaceCellBonds n σ := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨d, hp, hx, hx', hy, hy'⟩ := exists_fundamental_cube n Θ₁ Θ₂ r.1.1
    have hs := spin_eq_of_period n Θ₁ Θ₂ M σ hσ hp
    have ht := spin_eq_of_period n Θ₁ Θ₂ M σ hσ
      (show TiltedIsing.InPeriodLattice n Θ₁ Θ₂
        (d + TiltedIsing.unitVec r.1.2 - (r.1.1 + TiltedIsing.unitVec r.1.2)) by
        simpa only [add_sub_add_right_eq_sub] using hp)
    refine ⟨(d, r.1.2), ⟨hx, hx', hy, hy', ?_⟩, ?_⟩
    · simpa only [← hs, ← ht] using (show σ r.1.1 ≠ σ (r.1.1 + TiltedIsing.unitVec r.1.2) from hr.1)
    · have hc : (QuotientAddGroup.mk d :
          PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
          QuotientAddGroup.mk r.1.1 := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        rw [interface_quotientPhysicalPeriods]
        exact (mem_physicalLattice n Θ₁ Θ₂ _).mpr hp
      exact Prod.ext (Prod.ext hc rfl) (hs.symm.trans hr.2)
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(b, σ b.1), ⟨hb.2.2.2.2, rfl⟩, rfl⟩

theorem interfaceCellBonds_orbit_injOn (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) :
    Set.InjOn (fun b : Bond =>
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (b, σ b.1))
      (interfaceCellBonds n σ) := by
  intro b hb c hc he
  rcases hb with ⟨hbx, hbx', hby, hby', _⟩
  rcases hc with ⟨hcx, hcx', hcy, hcy', _⟩
  have hcube := congrArg (fun q => q.1.1) he
  have hj := congrArg (fun q => q.1.2) he
  have hp := QuotientAddGroup.eq_iff_sub_mem.mp hcube
  rw [interface_quotientPhysicalPeriods] at hp
  obtain ⟨a, d, hp⟩ := (mem_physicalLattice n Θ₁ Θ₂ _).mp hp
  have hx := congrArg (fun c : Cube => c.1) hp
  have hy := congrArg (fun c : Cube => c.2.1) hp
  have hz := congrArg (fun c : Cube => c.2.2) hp
  have ha : a = 0 := by
    have hn : (0 : ℤ) < (n : ℕ) := by positivity
    have hsmall : -((n : ℕ) : ℤ) < a * (n : ℕ) ∧
        a * (n : ℕ) < (n : ℕ) := by
      change b.1.1 - c.1.1 = a * (n : ℕ) at hx
      omega
    nlinarith [show a ≤ -1 ∨ a = 0 ∨ 1 ≤ a by omega]
  have hd : d = 0 := by
    have hn : (0 : ℤ) < (n : ℕ) := by positivity
    have hsmall : -((n : ℕ) : ℤ) < d * (n : ℕ) ∧
        d * (n : ℕ) < (n : ℕ) := by
      change b.1.2.1 - c.1.2.1 = d * (n : ℕ) at hy
      omega
    nlinarith [show d ≤ -1 ∨ d = 0 ∨ 1 ≤ d by omega]
  have hbc : b.1 = c.1 := by
    apply sub_eq_zero.mp
    simpa [ha, hd, Prod.zero_eq_mk] using hp
  exact Prod.ext hbc hj

/-- Finite area is the actual physical disagreement-bond count, rather
than a count in a new face model. -/
theorem interfaceQuotientFaces_finite_area (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (interfaceQuotientFaces n Θ₁ Θ₂ σ).Finite ∧
      (interfaceQuotientFaces n Θ₁ Θ₂ σ).ncard = TiltedIsing.isingEnergy n σ := by
  rw [interfaceQuotientFaces_eq_cell_image n Θ₁ Θ₂ M σ hσ]
  exact ⟨(interfaceCellBonds_finite n Θ₁ Θ₂ M σ hσ).image _,
    (interfaceCellBonds_orbit_injOn n Θ₁ Θ₂ σ).ncard_image.trans
      (interfaceCellBonds_ncard n σ)⟩

end TiltedIsing.Impl.Interface

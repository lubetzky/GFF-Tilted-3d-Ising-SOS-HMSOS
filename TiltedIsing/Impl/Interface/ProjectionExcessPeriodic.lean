-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionQuotientTriangles

/-! # Periodic projected changes and the actual excess

Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. Patterns and triangle counts are physical orbit
counts. The bound below uses the reference area explicitly; identifying
that common monotone area with the sector's numerical `N₀` is separate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- Triangle support of a physical-orbit reference pattern: lift its
faces, project to the existing triangles, and take triangle orbits. -/
def interfaceQuotientPatternTriangles
    (P : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport
    (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ⁻¹' P)

/-- The periodic projected-change estimate in terms of actual relative
area. No negative-face finiteness, incidence or flux assumption occurs. -/
theorem interfaceProjectionExcess_periodicRelative
    (σ reference : PeriodicTorusSurface n Θ₁ Θ₂) (href : IsMonotoneSurface reference.1)
    (P : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hremoved : interfaceQuotientFaces n Θ₁ Θ₂ reference.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ σ.1 ⊆ P) :
    (((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
      projectCubeSet {c | σ.1 c ≠ reference.1 c}) \
        interfaceQuotientPatternTriangles P).ncard : ℤ) ≤
      (TiltedIsing.isingEnergy n σ.1 : ℤ) - TiltedIsing.isingEnergy n reference.1 := by
  let liftP := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ⁻¹' P
  have hrem : orientedReferenceFaces reference.1 \ orientedReferenceFaces σ.1 ⊆ liftP := by
    intro a ha
    apply hremoved
    refine ⟨⟨a, ha.1, rfl⟩, ?_⟩
    intro hσ
    exact ha.2 ((mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ σ.property.choose σ.1
      σ.property.choose_spec a).mp hσ)
  have hmono := periodicReference_monotone3 reference href
  let neg := directedNegativeFaces interfaceQuotientSteps (interfaceQuotientSpin σ)
  have hneg : neg.Finite := directedNegativeFaces_finite interfaceQuotientSteps
    (interfaceQuotientSpin σ) (interfaceQuotientSpin reference)
    (interfaceQuotientSpin_disagreement_finite σ reference)
    (interfaceQuotientSpin_monotone reference hmono)
  let N := hneg.toFinset
  let T := N.biUnion interfaceQuotientPlaquetteTriangles
  have hsub : (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
      projectCubeSet {c | σ.1 c ≠ reference.1 c}) \
        interfaceQuotientPatternTriangles P ⊆ (T : Set _) := by
    rintro v ⟨⟨q, hq, rfl⟩, hn⟩
    have hqp : q ∉ projectedFootprintTriangleSupport liftP := by
      intro hp
      exact hn ⟨q, hp, rfl⟩
    obtain ⟨b, hb, hqb⟩ := interfaceProjectedChanges_subset_negativeFaces σ.1 reference.1
      hmono (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ reference.property.choose reference.1
        reference.property.choose_spec) liftP hrem ⟨hq, hqp⟩
    have hbn : (QuotientAddGroup.mk b.1, b.2) ∈ neg := by
      change σ.1 b.1 = false ∧ σ.1 (b.1 + TiltedIsing.unitVec b.2) = true at hb
      change interfaceQuotientSpin σ (QuotientAddGroup.mk b.1) = false ∧
        interfaceQuotientSpin σ (QuotientAddGroup.mk b.1 + interfaceQuotientSteps b.2) = true
      simpa only [interfaceQuotientSteps, ← QuotientAddGroup.mk_add,
        interfaceQuotientSpin_mk] using hb
    exact Finset.mem_biUnion.mpr ⟨_, hneg.mem_toFinset.mpr hbn,
      quotientHex_mem_interfaceQuotientPlaquetteTriangles b q hqb⟩
  have hcard : T.card ≤ 2 * N.card := by
    calc
      T.card ≤ ∑ b ∈ N, (interfaceQuotientPlaquetteTriangles b).card := Finset.card_biUnion_le
      _ = 2 * N.card := by simp [interfaceQuotientPlaquetteTriangles_card, Nat.mul_comm]
  have hc := (Set.ncard_le_ncard hsub (Finset.finite_toSet T)).trans
    (by simpa only [Set.ncard_coe_finset] using hcard)
  have hN : N.card = neg.ncard := (Set.ncard_eq_toFinset_card _ hneg).symm
  rw [hN] at hc
  rw [interfaceQuotientAreaDifference_eq_twice_negative σ reference hmono]
  exact_mod_cast hc

end
end TiltedIsing.Impl.Interface

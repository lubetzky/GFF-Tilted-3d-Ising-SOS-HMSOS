-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityWitnessRows
public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarNeighborhood

/-! # Reading the actual periodic witness in one finite covering chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The quotient cover chooses arbitrary representatives of
columns. Replacing them by the columns of an embedded finite lift preserves
complete wall lengths and their projected tubes, including wrapping tubes.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance coverLiftSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A chosen quotient representative differs from any specified lift by
one actual transverse period, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem footprintSquareLift_eq_add_period {n Θ₁ Θ₂ : ℕ+} (x : Square) :
    ∃ p : HexCoord, footprintSquareLift
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) x) =
        x + transversePeriods n Θ₁ Θ₂ p := by
  have he := footprintSquareLift_mk
    (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) x)
  obtain ⟨p,hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  refine ⟨p,?_⟩
  rw [hp]
  abel

/-- Reading a complete wall at a chosen quotient representative preserves
both its length and its actual projected tube, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicWallRow_lift_data {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) (d : Fin 2) (R : ℝ) :
    (φ.wallRow (footprintSquareLift (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂) x)) d).length = (φ.wallRow x d).length ∧
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
      (φ.wallRow (footprintSquareLift (QuotientAddGroup.mk
        (s := transverseLattice n Θ₁ Θ₂) x)) d) R =
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) (φ.wallRow x d) R := by
  obtain ⟨p,hp⟩ := footprintSquareLift_eq_add_period (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) x
  rw [hp,periodicReference_wallRow_period]
  exact ⟨rfl,projectedTube_translatePeriod φ p (φ.wallRow x d) R⟩

/-- A neighboring column belongs to the finite lift exactly when its
quotient endpoint activates the actual cover wall, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem footprintWallActive_image_iff {n Θ₁ Θ₂ : ℕ+}
    (N : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) N)
    (x : Square) (hx : x ∈ N) (d : Fin 2) :
    footprintWallActive (N.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) (QuotientAddGroup.mk x) d ↔
      sortingNeighbor x d ∈ N := by
  classical
  rw [footprintWallActive_quotient,← QuotientAddGroup.mk_add]
  change QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (sortingNeighbor x d) ∈
    N.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) ↔ _
  have hn : sortingNeighbor x d ∈ nbhd1 (N : Set Square) := by
    change sInf ((fun v => (sqStarDist (sortingNeighbor x d) v : WithTop ℕ)) ''
      (N : Set Square)) ≤ 1
    apply (sInf_le (Set.mem_image_of_mem _ hx)).trans
    have hd : sqStarDist (sortingNeighbor x d) x ≤ 1 := by
      fin_cases d <;> simp [sortingNeighbor,sqStarDist_eq_supDist,Prod.add_def]
    exact_mod_cast hd
  constructor
  · intro he
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp he
    exact (hN (support_mem_nbhd1 N hy) hn he) ▸ hy
  · intro hy
    exact Finset.mem_image.mpr ⟨_,hy,rfl⟩

/-- The actual periodic witness consists of its footprint and the tubes
of the active long rows in the specified finite lift. This removes every
arbitrary representative from the wall tests (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem mem_periodicFootprintWitness_iff_liftedWallTube {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S))
    (L R : ℝ) (hR : 2 ≤ R) (t : PeriodicTile n Θ₁ Θ₂) :
    t ∈ periodicFootprintWitness φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) L R hR ↔
    t ∈ periodicFootprintPattern φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) ∨
    ∃ x ∈ footprintStackNeighborhood S, ∃ d : Fin 2,
      sortingNeighbor x d ∈ footprintStackNeighborhood S ∧
      L ≤ ((φ.wallRow x d).length : ℝ) ∧
      t ∈ projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) (φ.wallRow x d) R := by
  classical
  rw [mem_periodicFootprintWitness_iff_wallTube]
  constructor
  · rintro (ht | ⟨v,hv,d,ha,hl,ht⟩)
    · exact Or.inl ht
    · rw [periodicFootprintNeighborhood_image] at hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      rw [periodicFootprintNeighborhood_image] at ha
      have ha' := (footprintWallActive_image_iff _ hN x hx d).mp ha
      obtain ⟨hlen,htube⟩ := periodicWallRow_lift_data φ x d R
      rw [hlen] at hl
      rw [htube] at ht
      exact Or.inr ⟨x,hx,d,ha',hl,ht⟩
  · rintro (ht | ⟨x,hx,d,ha,hl,ht⟩)
    · exact Or.inl ht
    · have ha' := (footprintWallActive_image_iff _ hN x hx d).mpr ha
      obtain ⟨hlen,htube⟩ := periodicWallRow_lift_data φ x d R
      refine Or.inr ⟨QuotientAddGroup.mk x,?_,d,?_,?_,?_⟩
      · rw [periodicFootprintNeighborhood_image]
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      · rwa [periodicFootprintNeighborhood_image]
      · rwa [hlen]
      · rwa [htube]

end
end TiltedIsing.Impl.RG


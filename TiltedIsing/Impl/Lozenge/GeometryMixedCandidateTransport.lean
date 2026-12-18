-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryEnlargedPatternLocality

/-!
# Transporting candidates between references containing P

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: local column recovery discharges the hypotheses of
the intrinsic footprint and enlargement tests. This file also retains
the actual activities, rather than transporting only geometric sizes.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

theorem diagonalShiftSupport_injective (k : ℤ) : Function.Injective (diagonalShiftSupport k) := by
  intro D E h
  have hi := congrArg (diagonalShiftSupport (-k)) h
  simpa only [diagonalShiftSupport_inverse] using hi

theorem isPlanarDefectSupport_shift (k : ℤ) {D : Finset Square}
    (hD : IsPlanarDefectSupport D) : IsPlanarDefectSupport (diagonalShiftSupport k D) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.1
    exact ⟨x - (k, k), (mem_diagonalShiftSupport k D _).mpr (by simpa using hx)⟩
  · intro x y hx hy
    have hx' := (mem_diagonalShiftSupport k D x).mp hx
    have hy' := (mem_diagonalShiftSupport k D y).mp hy
    have hp := hD.2 hx' hy'
    have hmap {a b : Square}
        (p : Relation.ReflTransGen (fun u v => u ∈ (D : Set Square) ∧ v ∈ (D : Set Square) ∧
          SqStarAdj u v) a b) :
        Relation.ReflTransGen (fun u v => u ∈ (diagonalShiftSupport k D : Set Square) ∧
          v ∈ (diagonalShiftSupport k D : Set Square) ∧ SqStarAdj u v)
          (a - (k, k)) (b - (k, k)) := by
      induction p with
      | refl => exact .refl
      | @tail b c p hbc ih =>
        apply ih.tail
        refine ⟨(mem_diagonalShiftSupport k D _).mpr (by simpa using hbc.1),
          (mem_diagonalShiftSupport k D _).mpr (by simpa using hbc.2.1), ?_⟩
        simpa [SqStarAdj, Prod.sub_def, Prod.ext_iff] using hbc.2.2
    simpa only [add_sub_cancel_right] using hmap hp

/-- The forward candidate transport, with the geometric column
hypothesis discharged by the shared connected pattern. -/
theorem mixedCandidates_forward (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    ∃ k : ℤ, ∀ D ∈ mixedCandidateSupports φ β hR P,
      diagonalShiftSupport (-k) D ∈ mixedCandidateSupports ψ β hR P ∧
      enlargedPattern ψ β hR (diagonalShiftSupport (-k) D) = enlargedPattern φ β hR D ∧
      footprintStackPattern ψ.spin (diagonalShiftSupport (-k) D) = footprintStackPattern φ.spin D ∧
      hmsosDefectActivity ψ β (diagonalShiftSupport (-k) D) = hmsosDefectActivity φ β D := by
  obtain ⟨k, hk⟩ := mixedLocality_activity φ ψ β P hφ hψ hconn
  refine ⟨k, ?_⟩
  intro D hD
  obtain ⟨hDs, hDP⟩ := (mem_mixedCandidateSupports φ β hR P D).mp hD
  have hfoot : footprintStackPattern φ.spin D ⊆ P :=
    (footprintStackPattern_subset_enlargedPatternAtScales φ
      (historyBudget β) (historyLength β) (historyRadius β) hR D).trans hDP
  have hdata := hk D hfoot
  have heq (y : Square) (hy : y ∈ footprintStackNeighborhood (diagonalShiftSupport (-k) D)) :
      TiltedIsing.columnHeight ψ.spin y =
        TiltedIsing.columnHeight φ.spin (y + (-k, -k)) - -k := by
    have hh := hdata.1 (y + (-k, -k))
      ((mem_footprintStackNeighborhood_shift (-k) D y).mp hy)
    have he : y + (-k, -k) + (k, k) = y := by ext <;> simp
    simpa only [he, sub_neg_eq_add] using hh
  have hQ : enlargedPattern ψ β hR (diagonalShiftSupport (-k) D) = enlargedPattern φ β hR D :=
    enlargedPatternAtScales_eq_of_shifted_columns_of_subset φ ψ (-k) D P hφ hψ heq
      (historyBudget β) (historyLength β) (historyRadius β) hR (Or.inl hDP)
  refine ⟨(mem_mixedCandidateSupports ψ β hR P _).mpr
    ⟨isPlanarDefectSupport_shift (-k) hDs, by simpa only [hQ] using hDP⟩,
    hQ, footprintStackPattern_eq_of_shifted_columns φ.spin ψ.spin (-k) D heq, hdata.2.1.symm⟩

/-- The finite candidate lists in any two references containing P have
identical cardinalities, using injections in both directions. -/
theorem mixedCandidates_card_eq (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    (mixedCandidateSupports φ β hR P).card = (mixedCandidateSupports ψ β hR P).card := by
  have hle (φ ψ : PlanarFootprintReference)
      (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling) :
      (mixedCandidateSupports φ β hR P).card ≤ (mixedCandidateSupports ψ β hR P).card := by
    obtain ⟨k, hk⟩ := mixedCandidates_forward φ ψ β hR P hφ hψ hconn
    apply Finset.card_le_card_of_injOn (diagonalShiftSupport (-k))
    · intro D hD
      exact (hk D hD).1
    · intro D hD E hE hDE
      exact diagonalShiftSupport_injective (-k) hDE
  exact Nat.le_antisymm (hle φ ψ hφ hψ) (hle ψ φ hψ hφ)


/-- A bijection of the finite candidate lists preserving their actual
footprints, enlarged patterns, and activities. -/
theorem mixedCandidates_equiv (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    ∃ k : ℤ, ∃ e : ↥(mixedCandidateSupports φ β hR P) ≃ ↥(mixedCandidateSupports ψ β hR P),
      ∀ D,
        (e D).val = diagonalShiftSupport (-k) D.val ∧
        enlargedPattern ψ β hR (e D).val = enlargedPattern φ β hR D.val ∧
        footprintStackPattern ψ.spin (e D).val = footprintStackPattern φ.spin D.val ∧
        hmsosDefectActivity ψ β (e D).val = hmsosDefectActivity φ β D.val := by
  obtain ⟨k, hk⟩ := mixedCandidates_forward φ ψ β hR P hφ hψ hconn
  let f : ↥(mixedCandidateSupports φ β hR P) → ↥(mixedCandidateSupports ψ β hR P) :=
    fun D => ⟨diagonalShiftSupport (-k) D.val, (hk D.val D.property).1⟩
  have hfi : Function.Injective f := by
    intro D E h
    exact Subtype.ext (diagonalShiftSupport_injective (-k) (congrArg Subtype.val h))
  have hcard : Fintype.card ↥(mixedCandidateSupports φ β hR P) =
      Fintype.card ↥(mixedCandidateSupports ψ β hR P) := by
    simpa only [Fintype.card_coe] using mixedCandidates_card_eq φ ψ β hR P hφ hψ hconn
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, hcard⟩)
  refine ⟨k, e, ?_⟩
  intro D
  exact ⟨rfl, (hk D.val D.property).2⟩

end
end TiltedIsing.Impl.Lozenge

/-!

Completed node declaration: `mixedLocality_activity` in
`GeometryMixedLocalityActivity.lean`; its verbatim statement is in
that module. Scope is the `PlanarFootprintReference` carrier.

### Approach

Propagate the common integral diagonal displacement through adjacent
triangles using uniqueness of projection on the actual monotone cube-face
boundary. Recover the reference dots and relative column charges. Use
explicit equivalences of the actual HMSOS one-step preimage sets, both
for exterior replacement and for a diagonal shift; these preserve excess.
Count dots and complete wall levels to preserve the good/bad test.

For the next node, prove the triangular lattice boundary is null and
that the positive-area closure containment test is intrinsic to a common
pattern. Transport the entire complete-wall presentation, including row
starts, directions and lengths. This discharges the geometric inputs to
the enlarged-pattern containment helper. Injections of finite candidate
lists in both directions then give `mixedCandidates_equiv`, preserving
footprints, enlarged patterns and activities.
-/

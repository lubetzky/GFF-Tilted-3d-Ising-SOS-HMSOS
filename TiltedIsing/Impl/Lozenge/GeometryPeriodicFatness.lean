-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicArea
public import TiltedIsing.Impl.Lozenge.GeometryFatness
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentation

/-!
# Transferring witness fatness to the flat torus

The proof of Proposition 3.10 [`prop:periodic-witness`] uses the same open ball core and the same quotient
remainder as the deterministic construction. The boundary layer is
estimated on the torus; the remainder is controlled by disjoint black
insets, so its area budget remains valid across periods.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory

noncomputable section

local instance geometryPeriodicFatnessQuotientDecidableEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance geometryPeriodicFatnessTorusDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (FlatDiagonalTorus n Θ₁ Θ₂) := Classical.decEq _
local instance geometryPeriodicFatnessTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- The support of the quotient tiling closure commutes with the finite
union of six class cores (the proof of Proposition 3.6 [`prop:stack-witness`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem quotientTilingClosureSupport_iUnion (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (A : Fin 6 → Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    quotientTilingClosureSupport n Θ₁ Θ₂ φ (⋃ i, A i) =
      Finset.univ.biUnion (fun i => quotientTilingClosureSupport n Θ₁ Θ₂ φ (A i)) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨u, e, he, hu, hq⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mp hv
    rw [Set.preimage_iUnion, tilingClosure_iUnion] at he
    obtain ⟨i, hei⟩ := Set.mem_iUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mpr ⟨u, e, hei, hu, hq⟩⟩
  · intro hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, e, he, hu, hq⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mp hvi
    apply (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mpr
    refine ⟨u, e, ?_, hu, hq⟩
    rw [Set.preimage_iUnion, tilingClosure_iUnion]
    exact Set.mem_iUnion.mpr ⟨i, he⟩

/-- Combining the finite center sets combines their radius-R ball unions. -/
theorem flatTorusBallUnion_biUnion (n Θ₁ Θ₂ : ℕ+)
    (centers : Fin 6 → Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (R : ℝ) :
    flatTorusBallUnion n Θ₁ Θ₂ (Finset.univ.biUnion centers : Set _) R =
      ⋃ i, flatTorusBallUnion n Θ₁ Θ₂ (centers i : Set _) R := by
  classical
  ext x
  constructor
  · rintro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, hci⟩ := Finset.mem_biUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨c, hci, hxc⟩⟩
  · intro hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hxi
    exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩, hxc⟩

/-- A source periodic presentation has exactly one combined ball core
and its prescribed remainder. -/
theorem PeriodicSixUnionPresentation.support_ballClosure_remainder
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    TorusPatterns.lozengePatternSupport p.tiles =
      quotientTilingClosureSupport n Θ₁ Θ₂ p.tiling
        (flatTorusBallUnion n Θ₁ Θ₂ (Finset.univ.biUnion p.centers : Set _) R) ∪
      TorusPatterns.lozengePatternSupport p.remainder := by
  classical
  rw [p.union_eq, periodicSixUnionSupports_union, flatTorusBallUnion_biUnion,
    quotientTilingClosureSupport_iUnion]
  ext v
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  simp_rw [p.closure_eq]

/-- Taking the region of a support preserves its union with a remainder. -/
theorem periodicCoveredSupportRegion_union (n Θ₁ Θ₂ : ℕ+)
    (V E : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    periodicCoveredSupportRegion n Θ₁ Θ₂ (V ∪ E) =
      periodicCoveredSupportRegion n Θ₁ Θ₂ V ∪ periodicCoveredSupportRegion n Θ₁ Θ₂ E := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp hu with hu | hu
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨u, hu, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨u, hu, hx⟩)
  · rintro (hx | hx)
    · obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_union_left _ hu, hx⟩
    · obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_union_right _ hu, hx⟩

/-- An open quotient core is contained pointwise in the region of its
positive-area tiling closure, including tile boundaries. -/
theorem openCore_subset_quotientClosureRegion (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    {A : Set (FlatDiagonalTorus n Θ₁ Θ₂)} (hA : IsOpen A) :
    A ⊆ periodicCoveredSupportRegion n Θ₁ Θ₂ (quotientTilingClosureSupport n Θ₁ Θ₂ φ A) := by
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hup : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A) := hA.preimage continuous_quotient_mk'
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp (openCore_subset_coveredRegion φ hφ hup hz)
  rcases hxe with hxe | hxe
  · exact Set.mem_iUnion₂.mpr ⟨e.1,
      (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A _).mpr ⟨e.1, e, he, Or.inl rfl, rfl⟩,
      x, hxe, rfl⟩
  · exact Set.mem_iUnion₂.mpr ⟨e.2,
      (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A _).mpr ⟨e.2, e, he, Or.inr rfl, rfl⟩,
      x, hxe, rfl⟩

/-- Every flat radius-R ball union is itself a union of flat radius-R/2
balls, with every point retained. -/
theorem flatTorusBallUnion_halfRadius (n Θ₁ Θ₂ : ℕ+)
    (S : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R : ℝ} (hR : 0 < R) :
    ∃ centers : Set (FlatDiagonalTorus n Θ₁ Θ₂),
      flatTorusBallUnion n Θ₁ Θ₂ (S : Set _) R =
        flatTorusBallUnion n Θ₁ Θ₂ centers (R / 2) := by
  let C := (S.image flatCenterRepresentative : Set GeometryPlane)
  refine ⟨orthonormalTorusProjection n Θ₁ Θ₂ '' ballUnion C (R / 2), ?_⟩
  rw [flatTorusBallUnion_eq_orthonormalRegion]
  have he : (S : Set _) = orthonormalTorusProjection n Θ₁ Θ₂ '' C := by
    exact (flatCenterRepresentatives_image S).symm
  rw [he, flatTorusBallUnion_eq_orthonormalRegion, ballUnion_halfRadius C hR]

/-- Fatness from the actual quotient closure and actual quotient tile
remainder. The hypotheses here identify the decomposition; the witness
assembly derives them from the original cover. -/
theorem isFatTorus_of_ballClosure_remainder (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (W E : Finset (PeriodicTile n Θ₁ Θ₂)) (centers : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    {R δ : ℝ} (hR : 2 ≤ R) (hδ : 0 ≤ δ)
    (hWφ : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hEφ : (E : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hW : periodicPatternSupport n Θ₁ Θ₂ W =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ (flatTorusBallUnion n Θ₁ Θ₂ (centers : Set _) R) ∪
        periodicPatternSupport n Θ₁ Θ₂ E)
    (hE : (E.card : ℝ) ≤ δ * W.card) :
    IsFatTorus n Θ₁ Θ₂
      (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W))
      ⟨70 / R + 32 * δ, by
        have hRp : 0 < R := by linarith
        positivity⟩
      ⟨R / 2, by linarith⟩ := by
  let A := flatTorusBallUnion n Θ₁ Θ₂ (centers : Set _) R
  let V := periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W)
  let U := periodicCoveredSupportRegion n Θ₁ Θ₂ (quotientTilingClosureSupport n Θ₁ Θ₂ φ A)
  let Eregion := periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ E)
  have hRpos : 0 < R := by linarith
  have hAopen : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_flatTorusBall n Θ₁ Θ₂ _ _
  have hVU : V = U ∪ Eregion := by
    dsimp only [V, U, Eregion]
    rw [hW, periodicCoveredSupportRegion_union]
  have hAU : A ⊆ U := openCore_subset_quotientClosureRegion n Θ₁ Θ₂ φ hφ hAopen
  have hAV : A ⊆ V := hAU.trans (by rw [hVU]; exact Set.subset_union_left)
  have hUthick : U ⊆ flatTorusThickening n Θ₁ Θ₂ A 10 :=
    (periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ _).trans
      (quotientClosure_anchorRegion_subset_thickening n Θ₁ Θ₂ φ hφ A)
  have hshell : flatTorusArea n Θ₁ Θ₂ (U \ A) ≤
      ENNReal.ofReal (70 / R) * flatTorusArea n Θ₁ Θ₂ V := by
    calc
      _ ≤ flatTorusArea n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A 10 \ A) :=
        flatTorusArea_mono n Θ₁ Θ₂ (Set.sdiff_subset_sdiff_left hUthick)
      _ ≤ ENNReal.ofReal (2 * 10 / R + (10 / R) ^ 2) * flatTorusArea n Θ₁ Θ₂ A :=
        flatTorusBallUnion_outer_shell n Θ₁ Θ₂ centers hRpos (by norm_num)
      _ ≤ _ := by
        apply mul_le_mul'
        · apply ENNReal.ofReal_le_ofReal
          have hi : 0 ≤ 1 / R := by positivity
          have hi2 : 1 / R ≤ 1 / 2 := (div_le_iff₀ hRpos).mpr (by linarith)
          have heq : 2 * 10 / R + (10 / R) ^ 2 = 20 * (1 / R) + 100 * (1 / R) ^ 2 := by ring
          rw [heq, show 70 / R = 70 * (1 / R) by ring]
          nlinarith
        · exact flatTorusArea_mono n Θ₁ Θ₂ hAV
  refine ⟨A, V \ A, (union_diff_cancel hAV).symm,
    flatTorusBallUnion_halfRadius n Θ₁ Θ₂ centers hRpos, ?_⟩
  have hsub : V \ A ⊆ (U \ A) ∪ Eregion := by
    rintro x ⟨hx, hxA⟩
    rw [hVU] at hx
    exact hx.elim (fun h => Or.inl ⟨h, hxA⟩) Or.inr
  calc
    _ ≤ flatTorusArea n Θ₁ Θ₂ ((U \ A) ∪ Eregion) := flatTorusArea_mono n Θ₁ Θ₂ hsub
    _ ≤ flatTorusArea n Θ₁ Θ₂ (U \ A) + flatTorusArea n Θ₁ Θ₂ Eregion :=
      flatTorusArea_union_le n Θ₁ Θ₂ _ _
    _ ≤ ENNReal.ofReal (70 / R) * flatTorusArea n Θ₁ Θ₂ V +
        ENNReal.ofReal (32 * δ) * flatTorusArea n Θ₁ Θ₂ V :=
      add_le_add hshell (periodicCoveredRegion_remainder_area n Θ₁ Θ₂ φ hφ M hM W E hWφ hEφ hδ hE)
    _ = _ := by rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- Transfer a source presentation to the fatness of its actual
unordered quotient-lozenge pattern. Both size and area budgets are
proved using the same finite tile carrier. -/
theorem periodicTilePattern_isFat_of_presentation
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (W E : Finset (PeriodicTile n Θ₁ Θ₂))
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ W.card root)
    (hptiles : p.tiles = periodicTilePattern n Θ₁ Θ₂ W)
    (hprem : p.remainder = periodicTilePattern n Θ₁ Θ₂ E) (hpφ : p.tiling = φ)
    (hWφ : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hEφ : (E : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hR : 2 ≤ R) (hδ : 0 ≤ δ) :
    IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ W : Set _)
      ⟨70 / R + 32 * δ, by
        have hRp : 0 < R := by linarith
        positivity⟩ ⟨R / 2, by linarith⟩ := by
  have hsupport := p.support_ballClosure_remainder
  rw [hptiles, hprem, hpφ, periodicTilePattern_support, periodicTilePattern_support] at hsupport
  have hE := p.remainder_le
  rw [hprem, periodicTilePattern_card n Θ₁ Θ₂ φ hφ M hM E hEφ] at hE
  unfold IsFatTorusPattern
  rw [periodicTilePattern_coveredRegion n Θ₁ Θ₂ φ hφ M hM W hWφ]
  exact isFatTorus_of_ballClosure_remainder n Θ₁ Θ₂ φ hφ M hM W E
    (Finset.univ.biUnion p.centers) hR hδ hWφ hEφ hsupport hE

/-- Fatness of the deterministic periodic enlargement, derived from
the original cover alone. This helper identifies W with the finite
carrier of that construction; it is not the full periodic proposition. -/
theorem periodicStackEnlargement_fatness_of_eq (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, ∃ hC : 1 ≤ C, ∀ (n Θ₁ Θ₂ : ℕ+) (R L B m : ℝ),
      ∀ (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L) (hB : C * L ≤ B), 1 ≤ m →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)),
      (∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) →
      ∀ (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ T : Set _)).Connected →
      T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ q ∈ T,
        ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀) →
      (∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ φ) →
      (∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) →
      B * m ≤ T.card →
      (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R →
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ W : Set _)
        ⟨70 / R + 32 * (C * L / B), by
          have hRp : 0 < R := by linarith
          have hCp : 0 < C := by linarith
          have hLp : 0 < L := lt_of_lt_of_le (mul_pos hCp (sq_pos_of_pos hRp)) ‹C * R ^ 2 ≤ L›
          have hBp : 0 < B := lt_of_lt_of_le (mul_pos hCp hLp) ‹C * L ≤ B›
          positivity⟩ ⟨R / 2, by linarith⟩ := by
  obtain ⟨C, hC, hp⟩ := periodicStackEnlargement_presentation_of_eq C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ R L B m hR hL hB hm hsys ι _ φ hφ M hM T W pieces hT hconn
    hcover hpieces hmult hrows hinj hmass hW
  have hRpos : 0 < R := by linarith
  have hCp : 0 < C := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hCp (sq_pos_of_pos hRpos)) hL
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hCp hLpos) hB
  have hconnW := periodicStackEnlargement_connected_of_eq n Θ₁ Θ₂ φ hφ T W pieces
    hLpos hR hrows hcover hconn hW
  obtain ⟨root⟩ := hconnW.nonempty
  obtain ⟨p, hptiles, hpφ, hprem, _⟩ := hp n Θ₁ Θ₂ R L B m hR hL hB hm hsys
    ι φ hφ M hM T W pieces hT hconn hcover hpieces hmult hrows hinj hmass hW root.val root.property
  have hWφ : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ := by
    rw [hW]
    exact periodicStackEnlargement_subset_tiling n Θ₁ Θ₂ φ T pieces L R hT
  have hEφ : (periodicRowRemainder n Θ₁ Θ₂ T pieces L : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' φ := by
    intro q hq
    exact hT (periodicRowRemainder_subset n Θ₁ Θ₂ T pieces L hq)
  exact periodicTilePattern_isFat_of_presentation φ hφ M hM W _ root.val p hptiles hprem hpφ
    hWφ hEφ hR (by positivity)

end

end TiltedIsing.Impl.Lozenge

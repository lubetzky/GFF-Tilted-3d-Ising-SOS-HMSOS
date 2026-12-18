-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicTiles
public import TiltedIsing.Impl.Lozenge.GeometryStackClasses

/-!
# Tiling closures commute with periodic projection

The proof of Proposition 3.10 [`prop:periodic-witness`] projects planar tubes and identifies their class unions
with flat ball closures. The statements below use all period translates;
no injectivity of a tube or choice of a cut-open fundamental cell enters.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set MeasureTheory

noncomputable section

/-- Translating a triangle translates its whole closed geometric region,
including its boundary (§2 [`sec:tetris`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem mem_triangleRegion_translate (t : HexCoord) (v : HexVertex) (x : DiagonalPoint) :
    x + realHex t ∈ triangleRegion (translateHex t v) ↔ x ∈ triangleRegion v := by
  rw [mem_triangleRegion_iff, mem_triangleRegion_iff]
  simp only [translateHex, realHex, Prod.fst_add, Prod.snd_add, Int.cast_add]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
  all_goals refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  all_goals split_ifs at h₅ ⊢ <;> linarith

/-- A period translation preserves the quotient triangle. -/
theorem quotientHex_translate_period {L : AddSubgroup HexCoord} {t : HexCoord}
    (ht : t ∈ L) (v : HexVertex) : quotientHex L (translateHex t v) = quotientHex L v := by
  apply (quotientHex_eq_iff L _ _).mpr
  exact ⟨by simpa [translateHex] using ht, rfl⟩

/-- A periodic matching transports the mate along every period. -/
theorem periodicMatching_mate_translate {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) {t : HexCoord} (ht : t ∈ L) (v : HexVertex) :
    M.mate (translateHex t v) = translateHex t (M.mate v) := by
  change lozengeNeighbor _ _ = _
  rw [M.property.1 _ _ (quotientHex_translate_period ht v), lozengeNeighbor_translate]
  rfl

/-- A translated matching tile occurs in the original planar tiling,
possibly with its endpoint ordering reversed. This derives periodicity
of tiles from the existing orientation agreement. -/
theorem exists_period_translate_tile {L : AddSubgroup HexCoord}
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching L)
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    {t : HexCoord} (ht : t ∈ L) {e : HexVertex × HexVertex} (he : e ∈ φ) :
    ∃ f ∈ φ,
      (f.1 = translateHex t e.1 ∧ f.2 = translateHex t e.2) ∨
      (f.1 = translateHex t e.2 ∧ f.2 = translateHex t e.1) := by
  obtain ⟨f, ⟨hf, huf⟩, _⟩ := hφ.2 (translateHex t e.1)
  have heMate := (periodicMatching_mate_of_edge M (hφ.1 e he) (hM e he)).1
  have hfMate := (periodicMatching_mate_of_edge M (hφ.1 f hf) (hM f hf)).1
  have htranslate : M.mate (translateHex t e.1) = translateHex t e.2 := by
    rw [periodicMatching_mate_translate M ht, heMate]
  refine ⟨f, hf, ?_⟩
  rcases huf with huf | huf
  · left
    refine ⟨huf.symm, ?_⟩
    rw [← hfMate, ← huf, htranslate]
  · right
    refine ⟨?_, huf.symm⟩
    have hinv := M.involutive f.1
    rw [hfMate, ← huf, htranslate] at hinv
    exact hinv.symm

/-- Positive-area intersection with an open region is equivalent to
literal nonempty intersection for a lozenge (§3.1.2 [`sec:fattening`]). -/
theorem mem_tilingClosure_open_iff (φ : Set (HexVertex × HexVertex))
    {A : Set DiagonalPoint} (hA : IsOpen A) (e : HexVertex × HexVertex) :
    e ∈ tilingClosure φ A ↔ e ∈ φ ∧ (lozengeRegion e ∩ A).Nonempty := by
  constructor
  · rintro ⟨he, hpos⟩
    refine ⟨he, ?_⟩
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn, diagonalArea] at hpos
  · rintro ⟨he, x, hx, hxA⟩
    refine ⟨he, ?_⟩
    rcases hx with hx | hx
    · exact (diagonalArea_triangleRegion_inter_pos hA hx hxA).trans_le (by
        unfold diagonalArea
        exact mul_le_mul' le_rfl (measure_mono
          (inter_subset_inter_left A (show triangleRegion e.1 ⊆ lozengeRegion e from subset_union_left))))
    · exact (diagonalArea_triangleRegion_inter_pos hA hx hxA).trans_le (by
        unfold diagonalArea
        exact mul_le_mul' le_rfl (measure_mono
          (inter_subset_inter_left A (show triangleRegion e.2 ⊆ lozengeRegion e from subset_union_right))))

/-- Every triangle selected by the quotient closure of a projected open
region already occurs in the projection of its planar tiling closure.
This is the class-identification step of the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem mem_quotientTilingClosureSupport_image (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    {A : Set DiagonalPoint} (hA : IsOpen A)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ (flatTorusProjection n Θ₁ Θ₂ '' A) ↔
      ∃ (u : HexVertex) (e : HexVertex × HexVertex), e ∈ tilingClosure φ A ∧
        (u = e.1 ∨ u = e.2) ∧ quotientHex (diagonalLattice n Θ₁ Θ₂) u = v := by
  constructor
  · intro hv
    obtain ⟨u, e, he, hu, rfl⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mp hv
    have hpre : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
        (flatTorusProjection n Θ₁ Θ₂ '' A)) := by
      exact (QuotientAddGroup.isOpenMap_coe A hA).preimage continuous_quotient_mk'
    obtain ⟨heφ, x, hxe, y, hyA, hxy⟩ := (mem_tilingClosure_open_iff φ hpre e).mp he
    have hperiod : y - x ∈ (diagonalLattice n Θ₁ Θ₂).map realHexHom :=
      QuotientAddGroup.eq_iff_sub_mem.mp hxy
    obtain ⟨t, ht, htxy⟩ := hperiod
    have hxy' : x + realHex t = y := by
      change realHex t = y - x at htxy
      rw [htxy]
      abel
    obtain ⟨f, hfφ, hf⟩ := exists_period_translate_tile φ hφ M hM ht heφ
    have hyf : y ∈ lozengeRegion f := by
      rw [← hxy']
      rcases hf with ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩
      · rcases hxe with hx | hx
        · exact Or.inl (hf₁ ▸ (mem_triangleRegion_translate t e.1 x).mpr hx)
        · exact Or.inr (hf₂ ▸ (mem_triangleRegion_translate t e.2 x).mpr hx)
      · rcases hxe with hx | hx
        · exact Or.inr (hf₂ ▸ (mem_triangleRegion_translate t e.1 x).mpr hx)
        · exact Or.inl (hf₁ ▸ (mem_triangleRegion_translate t e.2 x).mpr hx)
    refine ⟨translateHex t u, f, (mem_tilingClosure_open_iff φ hA f).mpr
      ⟨hfφ, y, hyf, hyA⟩, ?_, quotientHex_translate_period ht u⟩
    rcases hf with ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩
    · exact hu.elim (fun h => Or.inl (by rw [h, hf₁])) (fun h => Or.inr (by rw [h, hf₂]))
    · exact hu.elim (fun h => Or.inr (by rw [h, hf₂])) (fun h => Or.inl (by rw [h, hf₁]))
  · rintro ⟨u, e, he, hu, rfl⟩
    apply (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ _).mpr
    refine ⟨u, e, ⟨he.1, he.2.trans_le ?_⟩, hu, rfl⟩
    unfold diagonalArea
    apply mul_le_mul' le_rfl
    apply measure_mono
    rintro x ⟨hxe, hxA⟩
    exact ⟨hxe, x, hxA, rfl⟩

end

end TiltedIsing.Impl.Lozenge

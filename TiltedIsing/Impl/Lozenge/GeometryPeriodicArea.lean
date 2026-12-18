-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicRegions
public import TiltedIsing.Impl.Lozenge.GeometryArea
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity

/-!
# Area transfer for quotient lozenge regions

The proof of Proposition 3.10 [`prop:periodic-witness`] transfers the planar fatness proof to the flat torus.
Area is the fundamental-domain area. Projection decreases area,
and it preserves area for injectively projected measurable pieces.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set MeasureTheory

noncomputable section

/-- The diagonal and orthonormal descriptions of a projected region
agree on every set, including boundary points. -/
theorem flatTorusProjection_image_eq_region (n Θ₁ Θ₂ : ℕ+) (S : Set DiagonalPoint) :
    flatTorusProjection n Θ₁ Θ₂ '' S =
      orthonormalTorusRegion n Θ₁ Θ₂ (diagonalEuclideanEquiv '' S) := by
  simp only [orthonormalTorusRegion_eq_image, Set.image_image,
    Function.comp_def, orthonormalTorusProjection_diagonalEuclidean]

/-- Projection cannot increase the area of a covering-plane region. -/
theorem flatTorusArea_projection_le (n Θ₁ Θ₂ : ℕ+) (S : Set DiagonalPoint) :
    flatTorusArea n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' S) ≤ diagonalArea S := by
  rw [flatTorusProjection_image_eq_region, flatTorusArea_orthonormalTorusRegion,
    diagonalArea_eq_volume_image]
  exact mul_le_mul' le_rfl (periodicAreaIn_le_of_fundamentalDomain _ _ _
    (orthonormalPeriodDomain_fundamentalDomain n Θ₁ Θ₂))

/-- An injectively projected measurable region retains its full area. -/
theorem flatTorusArea_projection_eq (n Θ₁ Θ₂ : ℕ+) (S : Set DiagonalPoint)
    (hS : MeasurableSet S) (hinj : Set.InjOn (flatTorusProjection n Θ₁ Θ₂) S) :
    flatTorusArea n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' S) = diagonalArea S := by
  rw [flatTorusProjection_image_eq_region, flatTorusArea_orthonormalTorusRegion,
    diagonalArea_eq_volume_image]
  congr 1
  apply periodicAreaIn_eq_of_injective_of_fundamentalDomain _ _ _
    (orthonormalPeriodDomain_fundamentalDomain n Θ₁ Θ₂)
    (diagonalEuclideanEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS)
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hab
  apply congrArg diagonalEuclideanEquiv
  apply hinj ha hb
  apply (orthonormalTorusEquiv n Θ₁ Θ₂).injective
  simpa only [orthonormalTorusEquiv_projection, ContinuousLinearEquiv.coe_toHomeomorph] using hab

/-- The lift of a projected measurable set is a countable union of its
period translates. This supplies finite-additivity measurability. -/
theorem measurableSet_lift_projection_image (n Θ₁ Θ₂ : ℕ+) {S : Set DiagonalPoint}
    (hS : MeasurableSet S) :
    MeasurableSet ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' (flatTorusProjection n Θ₁ Θ₂ '' S)) := by
  have he : (flatTorusProjection n Θ₁ Θ₂) ⁻¹' (flatTorusProjection n Θ₁ Θ₂ '' S) =
      ⋃ t : diagonalLattice n Θ₁ Θ₂, (fun x : DiagonalPoint => x + realHex t.val) '' S := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨t, ht, htyx⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hyx.symm
      apply Set.mem_iUnion.mpr
      refine ⟨⟨t, ht⟩, y, hy, ?_⟩
      change realHex t = x - y at htyx
      rw [htyx]
      abel
    · rintro hx
      obtain ⟨t, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨y, hy, (flatTorusProjection_add_period n Θ₁ Θ₂ t.property y).symm⟩
  rw [he]
  exact MeasurableSet.iUnion fun t =>
    (Homeomorph.addRight (realHex t.val)).measurableEmbedding.measurableSet_image.mpr hS

/-- A projected triangle has at most one lattice unit of area. -/
theorem flatTorusArea_quotientTriangleRegion_le (n Θ₁ Θ₂ : ℕ+)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ (quotientTriangleRegion n Θ₁ Θ₂ v) ≤ ENNReal.ofReal (1 / Real.sqrt 3) := by
  apply (flatTorusArea_projection_le n Θ₁ Θ₂ _).trans
  unfold diagonalArea
  simpa only [mul_one] using mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.sqrt 3)))
    (volume_triangleRegion_le_one (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v))

/-- Uniform upper area bound for any finite quotient triangle support. -/
theorem flatTorusArea_periodicCoveredSupportRegion_le (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    flatTorusArea n Θ₁ Θ₂ (periodicCoveredSupportRegion n Θ₁ Θ₂ V) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) * V.card := by
  rw [periodicCoveredSupportRegion_eq_biUnion]
  apply (flatTorusArea_biUnion_le n Θ₁ Θ₂ V (quotientTriangleRegion n Θ₁ Θ₂)).trans
  calc
    _ ≤ ∑ _v ∈ V, ENNReal.ofReal (1 / Real.sqrt 3) :=
      Finset.sum_le_sum fun v hv => flatTorusArea_quotientTriangleRegion_le n Θ₁ Θ₂ v
    _ = _ := by simp [mul_comm]

/-- The inset of a black triangle projects injectively even without a
large-systole assumption: every period has integer coordinates. -/
theorem flatTorusProjection_blackInset_injOn (n Θ₁ Θ₂ : ℕ+) (p : HexCoord) :
    Set.InjOn (flatTorusProjection n Θ₁ Θ₂) (blackInset p) := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ hxy
  obtain ⟨t, _ht, htxy⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  change realHex t = x - y at htxy
  have h₁ := congrArg Prod.fst htxy
  have h₂ := congrArg Prod.snd htxy
  change (t.1 : ℝ) = x.1 - y.1 at h₁
  change (t.2 : ℝ) = x.2 - y.2 at h₂
  have ht₁ : |(t.1 : ℝ)| < 1 := by rw [h₁]; exact abs_lt.mpr ⟨by linarith [hx₁.1, hy₁.2], by linarith [hx₁.2, hy₁.1]⟩
  have ht₂ : |(t.2 : ℝ)| < 1 := by rw [h₂]; exact abs_lt.mpr ⟨by linarith [hx₂.1, hy₂.2], by linarith [hx₂.2, hy₂.1]⟩
  have ht₁' : |t.1| < (1 : ℤ) := by exact_mod_cast ht₁
  have ht₂' : |t.2| < (1 : ℤ) := by exact_mod_cast ht₂
  have hz₁ : t.1 = 0 := by have hh := abs_lt.mp ht₁'; omega
  have hz₂ : t.2 = 0 := by have hh := abs_lt.mp ht₂'; omega
  apply Prod.ext
  · norm_num [hz₁] at h₁
    linarith
  · norm_num [hz₂] at h₂
    linarith

/-- Exact area of each projected black inset. -/
theorem flatTorusArea_blackInset (n Θ₁ Θ₂ : ℕ+) (p : HexCoord) :
    flatTorusArea n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' blackInset p) =
      ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) := by
  rw [flatTorusArea_projection_eq n Θ₁ Θ₂ (blackInset p)
    (measurableSet_Icc.prod measurableSet_Icc) (flatTorusProjection_blackInset_injOn n Θ₁ Θ₂ p),
    diagonalArea, volume_blackInset]

/-- Black insets commute with integer translation. -/
theorem mem_blackInset_translate (t p : HexCoord) (x : DiagonalPoint) :
    x + realHex t ∈ blackInset (p + t) ↔ x ∈ blackInset p := by
  simp only [blackInset, Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add,
    realHex, Int.cast_add]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Insets at distinct quotient lattice sites are disjoint on the torus. -/
theorem flatTorusProjection_blackInset_disjoint (n Θ₁ Θ₂ : ℕ+) (p q : HexCoord)
    (hpq : (QuotientAddGroup.mk p : DiagonalTorus n Θ₁ Θ₂) ≠ QuotientAddGroup.mk q) :
    Disjoint (flatTorusProjection n Θ₁ Θ₂ '' blackInset p)
      (flatTorusProjection n Θ₁ Θ₂ '' blackInset q) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  obtain ⟨t, ht, htyx⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hyx.symm
  change realHex t = x - y at htyx
  have hxy : y + realHex t = x := by rw [htyx]; abel
  have hx' : x ∈ blackInset (q + t) := hxy ▸ (mem_blackInset_translate t q y).mpr hy
  have heq : p = q + t := by
    by_contra hn
    exact Set.disjoint_left.mp (blackInset_disjoint hn) hx hx'
  apply hpq
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hh : p - q = t := by rw [heq]; abel
  rw [hh]
  exact ht

/-- Uniform lower area bound for the actual periodic witness carrier.
The black insets, rather than a fundamental-cell boundary convention,
provide disjoint pieces of fixed positive area. -/
theorem card_le_flatTorusArea_periodicCoveredSupportRegion (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ) :
    ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * T.card ≤
      flatTorusArea n Θ₁ Θ₂ (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T)) := by
  classical
  let p := fun q : PeriodicTile n Θ₁ Θ₂ =>
    (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) q.1).1
  let F := fun q : PeriodicTile n Θ₁ Θ₂ => flatTorusProjection n Θ₁ Θ₂ '' blackInset (p q)
  have hblack (q : PeriodicTile n Θ₁ Θ₂) (hq : q ∈ T) : q.1.2 = true := by
    obtain ⟨e, he, rfl⟩ := hT hq
    exact projectPeriodicTile_black n Θ₁ Θ₂ e (hφ.1 e he)
  have hp (q : PeriodicTile n Θ₁ Θ₂) (hq : q ∈ T) :
      quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex (p q)) = q.1 := by
    have hs := quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) q.1
    apply Prod.ext
    · change (QuotientAddGroup.mk (p q) : DiagonalTorus n Θ₁ Θ₂) = q.1.1
      exact congrArg Prod.fst hs
    · exact (hblack q hq).symm
  have hdisj : (T : Set _).PairwiseDisjoint F := by
    intro q hq r hr hqr
    apply flatTorusProjection_blackInset_disjoint
    intro heq
    have hanchor : q.1 = r.1 := by
      rw [← hp q hq, ← hp r hr]
      exact Prod.ext heq rfl
    exact hqr ((projectedTileBlack_injOn n Θ₁ Θ₂ φ hφ M hM) (hT hq) (hT hr) hanchor)
  calc
    _ = ∑ q ∈ T, flatTorusArea n Θ₁ Θ₂ (F q) := by
      simp only [F, flatTorusArea_blackInset, Finset.sum_const, nsmul_eq_mul]
      ring
    _ = flatTorusArea n Θ₁ Θ₂ (⋃ q ∈ T, F q) :=
      (flatTorusArea_biUnion_finset n Θ₁ Θ₂ T F hdisj
        (fun q hq => measurableSet_lift_projection_image n Θ₁ Θ₂
          (measurableSet_Icc.prod measurableSet_Icc))).symm
    _ ≤ _ := by
      apply flatTorusArea_mono
      intro x hx
      obtain ⟨q, hq, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
      apply Set.mem_iUnion₂.mpr
      refine ⟨blackVertex (p q), ?_, y, blackInset_subset (p q) hy, rfl⟩
      rw [hp q hq]
      exact (mem_periodicPatternSupport_iff n Θ₁ Θ₂ T _).mpr ⟨q, hq, Or.inl rfl⟩

/-- A small remainder has small quotient covered area, with the same
absolute comparison factor as in the plane (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem periodicCoveredRegion_remainder_area (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (W E : Finset (PeriodicTile n Θ₁ Θ₂))
    (hW : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hEφ : (E : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hE : (E.card : ℝ) ≤ δ * W.card) :
    flatTorusArea n Θ₁ Θ₂ (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ E)) ≤
      ENNReal.ofReal (32 * δ) * flatTorusArea n Θ₁ Θ₂
        (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W)) := by
  have hcount : (E.card : ENNReal) ≤ ENNReal.ofReal δ * W.card := by
    simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hδ] using ENNReal.ofReal_le_ofReal hE
  have hupper := flatTorusArea_periodicCoveredSupportRegion_le n Θ₁ Θ₂
    (periodicPatternSupport n Θ₁ Θ₂ E)
  rw [periodicPatternSupport_card n Θ₁ Θ₂ φ hφ M hM E hEφ, Nat.cast_mul, Nat.cast_ofNat] at hupper
  have hlower := card_le_flatTorusArea_periodicCoveredSupportRegion n Θ₁ Θ₂ φ hφ M hM W hW
  calc
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (ENNReal.ofReal δ * W.card)) :=
      hupper.trans (mul_le_mul' le_rfl (mul_le_mul' (le_refl (2 : ENNReal)) hcount))
    _ = ENNReal.ofReal (32 * δ) *
        (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * W.card) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
      have hh : ENNReal.ofReal (32 : ℝ) * ENNReal.ofReal (1 / 16) = 2 := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
        norm_num
      calc
        _ = (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal δ * W.card) * 2 := by ring
        _ = _ := by rw [← hh]; ring
    _ ≤ _ := mul_le_mul' le_rfl hlower

end

end TiltedIsing.Impl.Lozenge

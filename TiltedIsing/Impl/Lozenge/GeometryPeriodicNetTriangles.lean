-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetEncoding

/-!
# Fine triangles in a periodic net cell

The uniform `O(l²)` number of elementary triangles per net cell, needed
when charging the fine information in §3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]. The integer lattice and quotient are the
honeycomb carriers.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory

/-- Nonzero triangular-lattice displacements have a uniform positive
Euclidean length, in the chart induced by Υ (§2 [`sec:tetris`]). -/
theorem latticePoint_norm_lower {p : HexCoord} (hp : p ≠ 0) :
    (1 / 2 : ℝ) ≤ ‖diagonalEuclideanEquiv (realHex p)‖ := by
  have hsq := diagonalEuclidean_dist_sq (realHex p) 0
  have hzero : diagonalEuclidean (0 : DiagonalPoint) = 0 := by
    change diagonalEuclideanEquiv 0 = 0
    exact map_zero _
  rw [hzero, dist_zero_right] at hsq
  have hint : (1 : ℤ) ≤ p.1 ^ 2 + p.2 ^ 2 := by
    have hx := sq_nonneg p.1
    have hy := sq_nonneg p.2
    by_cases h₁ : p.1 = 0
    · have h₂ : p.2 ≠ 0 := by intro h; exact hp (Prod.ext h₁ h)
      have hypos : 0 < p.2 ^ 2 := sq_pos_of_ne_zero h₂
      omega
    · have hxpos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero h₁
      omega
  have hreal : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast hint
  dsimp [triangularDistanceSq, realHex] at hsq
  change (1 / 2 : ℝ) ≤ ‖diagonalEuclidean ((p.1 : ℝ), (p.2 : ℝ))‖
  nlinarith [sq_nonneg ((p.1 : ℝ) - (p.2 : ℝ)),
    norm_nonneg (diagonalEuclidean ((p.1 : ℝ), (p.2 : ℝ)))]

/-- The real chart does not create new identifications of integer anchors
on the torus (§2 [`sec:tetris`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem realHexQuotientHom_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (realHexQuotientHom n Θ₁ Θ₂) := by
  intro x y h
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hm : realHexHom (p - q) ∈ (diagonalLattice n Θ₁ Θ₂).map realHexHom := by
    simpa only [map_sub] using QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨d, hd, he⟩ := hm
  have hinj : Function.Injective realHexHom := by
    intro a b hab
    apply Prod.ext
    · have h₁ : (a.1 : ℝ) = b.1 := congrArg Prod.fst hab
      exact_mod_cast h₁
    · have h₂ : (a.2 : ℝ) = b.2 := congrArg Prod.snd hab
      exact_mod_cast h₂
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (hinj he ▸ hd)

/-- Distinct integer anchors stay uniformly separated in the flat metric,
including across a period boundary (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotient_anchor_dist_lower (n Θ₁ Θ₂ : ℕ+)
    {p q : DiagonalTorus n Θ₁ Θ₂} (hpq : p ≠ q) :
    (1 / 2 : ℝ) ≤ flatTorusDist n Θ₁ Θ₂
      (realHexQuotientHom n Θ₁ Θ₂ p) (realHexQuotientHom n Θ₁ Θ₂ q) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
  by_contra hn
  have hlt := lt_of_not_ge hn
  change dist (QuotientAddGroup.mk (diagonalEuclideanEquiv (realHexHom a)) :
      GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)
    (QuotientAddGroup.mk (diagonalEuclideanEquiv (realHexHom b))) < 1 / 2 at hlt
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, ← map_sub, ← map_sub] at hlt
  obtain ⟨z, hz, hznorm⟩ := QuotientAddGroup.norm_lt_iff.mp hlt
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp hz
  obtain ⟨u, ⟨d, hd, rfl⟩, hu⟩ := hm
  have hzform : z = diagonalEuclideanEquiv (realHexHom (d + (a - b))) := by
    rw [map_add, map_add]
    exact (sub_eq_iff_eq_add.mp hu.symm)
  have hdne : d + (a - b) ≠ 0 := by
    intro he
    apply hpq
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hab : a - b = -d := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he)
    rw [hab]
    exact (diagonalLattice n Θ₁ Θ₂).neg_mem hd
  rw [hzform] at hznorm
  exact (not_lt_of_ge (latticePoint_norm_lower hdne)) hznorm

/-- Euclidean packing with an arbitrary outer radius and a fixed
separation. This is the per-cell fine-triangle estimate of the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem geometryPlane_packing_card_bound (S : Finset GeometryPlane) (c : GeometryPlane)
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hnear : ∀ x ∈ S, dist x c ≤ r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a ≤ dist x y) :
    (S.card : ℝ) * (a / 2) ^ 2 ≤ (r + a / 2) ^ 2 := by
  have hd : Set.PairwiseDisjoint (S : Set GeometryPlane) (fun x => ball x (a / 2)) := by
    intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ S, ball x (a / 2)) ⊆ ball c (r + a / 2) := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    have hx' := hnear x hx
    have hz' : dist z x < a / 2 := hzx
    change dist z c < r + a / 2
    linarith [dist_triangle z x c]
  have hv := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)] at hv
  have hvol (p : GeometryPlane) (s : ℝ) (hs : 0 ≤ s) :
      volume (ball p s) = ENNReal.ofReal (s ^ 2 * Real.pi) := by
    rw [EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (sq_nonneg s)]
  simp_rw [hvol _ (a / 2) (by positivity)] at hv
  rw [hvol _ (r + a / 2) (by positivity)] at hv
  simp only [Finset.sum_const, nsmul_eq_mul] at hv
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (a / 2) ^ 2 * Real.pi),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (r + a / 2) ^ 2 * Real.pi)] at hreal
  have hp := Real.pi_pos
  nlinarith

/-- Same-color quotient triangles near a point have a uniform quadratic
count. Lifts are chosen only in the proof and are never counted (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotient_triangles_oneColor_card_bound (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (b : Bool) (hb : ∀ v ∈ V, v.2 = b)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) {r : ℝ} (hr : 0 < r)
    (hnear : ∀ v ∈ V, flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) c ≤ r) :
    (V.card : ℝ) ≤ 16 * (2 * r + 1 / 4) ^ 2 := by
  classical
  let p := flatCenterRepresentative c
  have hex : ∀ v ∈ V, ∃ x ∈ ball p (2 * r),
      orthonormalTorusProjection n Θ₁ Θ₂ x = quotientTriangleAnchor n Θ₁ Θ₂ v := by
    intro v hv
    have hball : quotientTriangleAnchor n Θ₁ Θ₂ v ∈ flatTorusBall n Θ₁ Θ₂ c (2 * r) := by
      rw [flatTorusBall_eq_dist]
      exact (hnear v hv).trans_lt (by linarith)
    rw [← flatCenterRepresentative_spec c, flatTorusBall_eq_orthonormalRegion,
      orthonormalTorusRegion_eq_image] at hball
    exact hball
  choose f hf hproj using hex
  let g : V → GeometryPlane := fun v => f v.val v.property
  have hanchor : ∀ v w : V,
      quotientTriangleAnchor n Θ₁ Θ₂ v.val = quotientTriangleAnchor n Θ₁ Θ₂ w.val → v = w := by
    intro v w h
    apply Subtype.ext
    apply Prod.ext
    · exact realHexQuotientHom_injective n Θ₁ Θ₂ h
    · exact (hb v.val v.property).trans (hb w.val w.property).symm
  have hg : Function.Injective g := by
    intro v w h
    apply hanchor
    exact (hproj v.val v.property).symm.trans
      ((congrArg (orthonormalTorusProjection n Θ₁ Θ₂) h).trans (hproj w.val w.property))
  let S := V.attach.image g
  have hcard : S.card = V.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_attach]
  have hpack : (S.card : ℝ) * ((1 / 2 : ℝ) / 2) ^ 2 ≤
      (2 * r + (1 / 2 : ℝ) / 2) ^ 2 := by
    apply geometryPlane_packing_card_bound S p (by norm_num) (by positivity)
    · intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hf v.val v.property).le
    · intro x hx y hy hxy
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      have hpq : v.val.1 ≠ w.val.1 := by
        intro h
        have hvw : v = w := Subtype.ext (Prod.ext h
          ((hb v.val v.property).trans (hb w.val w.property).symm))
        exact hxy (congrArg g hvw)
      have hlow := quotient_anchor_dist_lower n Θ₁ Θ₂ hpq
      have hdist := flatTorusDist_projection_le n Θ₁ Θ₂ (g v) (g w)
      rw [hproj v.val v.property, hproj w.val w.property] at hdist
      exact hlow.trans hdist
  rw [hcard] at hpack
  nlinarith

/-- Each actual net cell contains at most `162 l²` assigned elementary
triangles, counting both colors and every tie-owned triangle (the proof of Lemma 3.9 [`lem:periodic-unions`]).
The constant is independent of the torus, including short periods. -/
theorem FlatTorusNet.cellTriangles_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 1 ≤ l)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) :
    ((N.cellTriangles c).card : ℝ) ≤ 162 * l ^ 2 := by
  classical
  let V := N.cellTriangles c
  let B := V.filter fun v => v.2 = true
  let W := V.filter fun v => v.2 = false
  have hnear (v) (hv : v ∈ V) :
      flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) c ≤ l := by
    have ho := (N.mem_cellTriangles c v).mp hv
    rw [← ho]
    exact N.cell_subset_closedBall _ (N.anchor_mem_ownerCell v)
  have hB := quotient_triangles_oneColor_card_bound n Θ₁ Θ₂ B true
    (fun v hv => (Finset.mem_filter.mp hv).2) c (by linarith : 0 < l)
    (fun v hv => hnear v (Finset.mem_filter.mp hv).1)
  have hW := quotient_triangles_oneColor_card_bound n Θ₁ Θ₂ W false
    (fun v hv => (Finset.mem_filter.mp hv).2) c (by linarith : 0 < l)
    (fun v hv => hnear v (Finset.mem_filter.mp hv).1)
  have hsplit : V = B ∪ W := by
    ext v
    simp only [B, W, Finset.mem_union, Finset.mem_filter]
    cases v.2 <;> simp
  have hcount : (V.card : ℝ) ≤ (B.card : ℝ) + W.card := by
    exact_mod_cast hsplit ▸ Finset.card_union_le B W
  change (V.card : ℝ) ≤ 162 * l ^ 2
  nlinarith

/-- The unique-owner cells of a discrete quotient support, as used for
the remainder in §3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
noncomputable def FlatTorusNet.supportCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact V.image N.triangleOwner

/-- The owner cells give an exact cover without discarding boundary
triangles (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.subset_supportCover {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    V ⊆ (by classical exact (N.supportCells V).biUnion N.cellTriangles) := by
  classical
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨N.triangleOwner v,
    Finset.mem_image.mpr ⟨v, hv, rfl⟩, (N.mem_cellTriangles _ v).mpr rfl⟩

/-- All assigned triangles in a collection of recorded net cells
(the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def FlatTorusNet.cellUnionTriangles {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  exact P.biUnion N.cellTriangles

/-- Any recorded `q` cells contain at most `162 l² q` elementary
triangles. Fine-cell locations may be arbitrary (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.cellUnion_triangles_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 1 ≤ l)
    (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) :
    ((N.cellUnionTriangles P).card : ℝ) ≤ 162 * l ^ 2 * P.card := by
  classical
  have hcard : ((P.biUnion N.cellTriangles).card : ℝ) ≤
      ∑ c ∈ P, ((N.cellTriangles c).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le :
      (P.biUnion N.cellTriangles).card ≤ ∑ c ∈ P, (N.cellTriangles c).card)
  calc
    _ ≤ ∑ c ∈ P, ((N.cellTriangles c).card : ℝ) := hcard
    _ ≤ ∑ _c ∈ P, 162 * l ^ 2 :=
      Finset.sum_le_sum fun c _ => N.cellTriangles_card_le hl c
    _ = _ := by simp; ring

/-- Recording all cells meeting a discrete remainder costs at most
`162 l²` times its triangle count (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.remainder_supportCover_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 1 ≤ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    ((N.cellUnionTriangles (N.supportCells V)).card : ℝ) ≤
      162 * l ^ 2 * V.card := by
  classical
  have hc : ((N.supportCells V).card : ℝ) ≤ V.card := by
    exact_mod_cast (Finset.card_image_le : (V.image N.triangleOwner).card ≤ V.card)
  exact (N.cellUnion_triangles_card_le hl _).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))

end TiltedIsing.Impl.Lozenge

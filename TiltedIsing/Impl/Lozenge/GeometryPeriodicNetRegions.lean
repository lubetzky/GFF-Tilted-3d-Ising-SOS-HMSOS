-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetClosure
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetTuples

/-!
# Connected geometric support shapes on the torus

The support animal in the proof of Lemma 3.9 [`lem:periodic-unions`], can be
recorded by all net cells meeting radius-two balls at its triangle
anchors. This retains every owner cell and has connected intersection
graph whenever the underlying quotient honeycomb support is connected.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory SimpleGraph

/-- Projection in the orthonormal chart is continuous in the existing
quotient topology, rather than a newly imposed topology. -/
theorem continuous_orthonormalTorusProjection (n Θ₁ Θ₂ : ℕ+) :
    Continuous (orthonormalTorusProjection n Θ₁ Θ₂) := by
  have he : orthonormalTorusProjection n Θ₁ Θ₂ =
      (flatTorusProjection n Θ₁ Θ₂) ∘ diagonalEuclideanEquiv.symm := by
    funext x
    simpa using orthonormalTorusProjection_diagonalEuclidean n Θ₁ Θ₂
      (diagonalEuclideanEquiv.symm x)
  rw [he]
  exact continuous_quotient_mk'.comp diagonalEuclideanEquiv.symm.continuous

/-- Every positive-radius flat ball is connected, including balls
crossing periods (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem isConnected_flatTorusBall (n Θ₁ Θ₂ : ℕ+)
    (c : FlatDiagonalTorus n Θ₁ Θ₂) {r : ℝ} (hr : 0 < r) :
    IsConnected (flatTorusBall n Θ₁ Θ₂ c r) := by
  rw [← flatCenterRepresentative_spec c, flatTorusBall_eq_orthonormalRegion,
    orthonormalTorusRegion_eq_image]
  exact (convex_ball (flatCenterRepresentative c) r).isConnected
    (Metric.nonempty_ball.mpr hr) |>.image _ (continuous_orthonormalTorusProjection n Θ₁ Θ₂).continuousOn

/-- Adjacent honeycomb quotient triangles have anchors within distance
one. The quotient only decreases the covering-plane distance. -/
theorem quotientHoneycomb_adj_anchor_dist_le_one (n Θ₁ Θ₂ : ℕ+)
    {v w : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (h : (honeycombTorus n Θ₁ Θ₂).Adj v w) :
    flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v)
      (quotientTriangleAnchor n Θ₁ Θ₂ w) ≤ 1 := by
  obtain ⟨a, b, rfl, rfl, hab⟩ :=
    (quotientHoneycomb_adj_iff (diagonalLattice n Θ₁ Θ₂) v w).mp h
  rw [quotientTriangleAnchor_projection, quotientTriangleAnchor_projection]
  have hp := flatTorusDist_projection_le n Θ₁ Θ₂
    (diagonalEuclideanEquiv (latticePoint a.1)) (diagonalEuclideanEquiv (latticePoint b.1))
  rw [orthonormalTorusProjection_diagonalEuclidean,
    orthonormalTorusProjection_diagonalEuclidean] at hp
  apply hp.trans
  have hs := diagonalEuclidean_dist_sq (latticePoint a.1) (latticePoint b.1)
  rcases a with ⟨p, color⟩
  cases color
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_white_iff p b).mp hab
    fin_cases i <;>
      simp [triangularDistanceSq, latticePoint, honeycombWhiteNeighborCoord, blackVertex] at hs ⊢ <;>
      nlinarith
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p b).mp hab
    fin_cases i <;>
      simp [triangularDistanceSq, latticePoint, honeycombNeighborCoord, whiteVertex] at hs ⊢ <;>
      nlinarith

/-- A connected neighborhood of the actual discrete support, used only
to select the recorded net animal (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def quotientAnchorRegion (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  ⋃ v ∈ V, flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 2

/-- A connected honeycomb quotient support has a connected anchor
region. No injective planar lift or contractibility is required. -/
theorem quotientAnchorRegion_connected (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hV : ((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).Connected) :
    IsConnected (quotientAnchorRegion n Θ₁ Θ₂ V) := by
  let F (v : V) := flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v.val) 2
  letI : Nonempty V := hV.nonempty
  have hF (v : V) : IsConnected (F v) := isConnected_flatTorusBall n Θ₁ Θ₂ _ (by norm_num)
  have hwalk (v w : V) : Relation.ReflTransGen (fun v w : V => (F v ∩ F w).Nonempty) v w := by
    have hr := ((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).reachable_iff_reflTransGen v w
    apply Relation.ReflTransGen.mono ?_ v w (hr.mp (hV.preconnected v w))
    intro a b hab
    refine ⟨quotientTriangleAnchor n Θ₁ Θ₂ a.val, ?_, ?_⟩
    · dsimp only [F]
      rw [flatTorusBall_eq_dist]
      change flatTorusDist n Θ₁ Θ₂ _ _ < 2
      simp [flatTorusDist]
    · dsimp only [F]
      rw [flatTorusBall_eq_dist]
      change flatTorusDist n Θ₁ Θ₂ _ _ < 2
      exact (quotientHoneycomb_adj_anchor_dist_le_one n Θ₁ Θ₂ hab).trans_lt (by norm_num)
  have hc := IsConnected.iUnion_of_reflTransGen hF hwalk
  have he : (⋃ v : V, F v) = quotientAnchorRegion n Θ₁ Θ₂ V := by
    ext x
    simp only [F, quotientAnchorRegion, Set.mem_iUnion, Finset.mem_coe,
      Subtype.exists, exists_prop]
  rwa [he] at hc

/-- Each owner cell is among the cells of the connected anchor region.
This relates the exact discrete decoder to the geometric animal. -/
theorem FlatTorusNet.supportCells_subset_anchorRegionCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    N.supportCells V ⊆ N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V) := by
  classical
  intro c hc
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
  apply Finset.mem_filter.mpr
  refine ⟨N.triangleOwner_mem v, quotientTriangleAnchor n Θ₁ Θ₂ v, ?_, N.anchor_mem_ownerCell v⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨v, hv, ?_⟩
  rw [flatTorusBall_eq_dist]
  change flatTorusDist n Θ₁ Θ₂ _ _ < 2
  simp [flatTorusDist]

/-- The anchor region of an actual tiling closure lies within a fixed
width-ten neighborhood of its underlying region (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotientClosure_anchorRegion_subset_thickening (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    quotientAnchorRegion n Θ₁ Θ₂ (quotientTilingClosureSupport n Θ₁ Θ₂ φ A) ⊆
      flatTorusThickening n Θ₁ Θ₂ A 10 := by
  intro x hx
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
  have ha := quotientClosure_anchor_mem_thickening n Θ₁ Θ₂ φ hφ A hv
  have hmem : x ∈ flatTorusThickening n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A 8) 2 := by
    apply (mem_flatTorusThickening_iff n Θ₁ Θ₂ _ 2 x).mpr
    refine ⟨quotientTriangleAnchor n Θ₁ Θ₂ v, ha, ?_⟩
    rw [flatTorusBall_eq_dist] at hxv
    exact hxv
  simpa only [show (8 : ℝ) + 2 = 10 by norm_num] using
    flatTorusThickening_add_subset n Θ₁ Θ₂ A 8 2 hmem

/-- The actual occupied-cell budget for the connected anchor-region
construction, before summing six classes (the proof of Lemma 3.9 [`lem:periodic-unions`]). The chart-area
normalization cancels, leaving an absolute discrete constant. -/
theorem FlatTorusNet.occupiedClosureAnchorRegion_card_le
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R : ℝ}
    (hR : 0 < R) (hwidth : 10 + 2 * l ≤ R) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    let V := quotientTilingClosureSupport n Θ₁ Θ₂ φ A
    l ^ 2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V)).card : ℝ) ≤
      144 * V.card := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  let V := quotientTilingClosureSupport n Θ₁ Θ₂ φ A
  let W := quotientAnchorRegion n Θ₁ Θ₂ V
  let P := N.occupiedCells W
  have hP : P ⊆ N.centers := Finset.filter_subset _ _
  have hWA := quotientClosure_anchorRegion_subset_thickening n Θ₁ Θ₂ φ hφ A
  have hsub : (⋃ c ∈ P, flatTorusBall n Θ₁ Θ₂ c (l / 2)) ⊆
      flatTorusThickening n Θ₁ Θ₂ A (10 + 2 * l) := by
    intro z hz
    have hzW := N.occupied_halfBalls_subset hl W hz
    obtain ⟨x, hx, hzx⟩ := (mem_flatTorusThickening_iff n Θ₁ Θ₂ W (2 * l) z).mp hzW
    have hnear : z ∈ flatTorusThickening n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A 10) (2 * l) :=
      (mem_flatTorusThickening_iff n Θ₁ Θ₂ _ (2 * l) z).mpr ⟨x, hWA hx, hzx⟩
    exact flatTorusThickening_add_subset n Θ₁ Θ₂ A 10 (2 * l) hnear
  have hp := N.halfBalls_area_bound hl hsys P hP _ hsub
  have hb := flatTorusBallUnion_outer_boundary n Θ₁ Θ₂ s hR
    (by positivity : 0 ≤ 10 + 2 * l)
  have hq0 : 0 ≤ (10 + 2 * l) / R := by positivity
  have hq1 : (10 + 2 * l) / R ≤ 1 := (div_le_one hR).mpr hwidth
  have hcoef : ENNReal.ofReal ((1 + (10 + 2 * l) / R) ^ 2) ≤ 4 := by
    rw [← show ENNReal.ofReal (4 : ℝ) = 4 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hA : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_flatTorusBall n Θ₁ Θ₂ _ R
  have ha := quotientClosure_area_le_support_card_real n Θ₁ Θ₂ φ hφ hA
  have hd := periodicNetAreaConstant_pos
  have he : 4 * ENNReal.ofReal (36 * periodicNetAreaConstant * (V.card : ℝ)) =
      ENNReal.ofReal (144 * periodicNetAreaConstant * (V.card : ℝ)) := by
    rw [← show ENNReal.ofReal (4 : ℝ) = 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hp' : P.card * ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) ≤
      ENNReal.ofReal (144 * periodicNetAreaConstant * (V.card : ℝ)) := by
    calc
      _ ≤ _ := hp.trans hb
      _ ≤ 4 * flatTorusArea n Θ₁ Θ₂ A := mul_le_mul_left hcoef _
      _ ≤ 4 * ENNReal.ofReal (36 * periodicNetAreaConstant * (V.card : ℝ)) :=
        mul_le_mul_right ha _
      _ = _ := he
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ periodicNetAreaConstant * l ^ 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 144 * periodicNetAreaConstant * (V.card : ℝ))] at hr
  change l ^ 2 * (P.card : ℝ) ≤ 144 * V.card
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith [hr]

/-- The remainder needs no area estimate: its radius-two anchor balls
meet at most 49 cells each (§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.occupiedAnchorRegion_remainder_card_le
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V)).card ≤ 49 * V.card := by
  classical
  have hsub : N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V) ⊆
      V.biUnion (fun v => N.occupiedCells
        (flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 2)) := by
    intro c hc
    obtain ⟨hcN, x, hx, hxc⟩ := Finset.mem_filter.mp hc
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hcN, x, hxv, hxc⟩⟩
  have hcell (v) : (N.occupiedCells
      (flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 2)).card ≤ 49 := by
    apply N.occupiedCells_card_le_of_small_region (by linarith : 0 < l) _
      (quotientTriangleAnchor n Θ₁ Θ₂ v)
    intro x hx
    rw [flatTorusBall_eq_dist] at hx
    exact (show flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ v) < 2 from hx).le.trans hl
  calc
    _ ≤ (V.biUnion (fun v => N.occupiedCells
        (flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 2))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V, (N.occupiedCells
        (flatTorusBall n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v) 2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ V, 49 := Finset.sum_le_sum fun v _ => hcell v
    _ = _ := by simp [mul_comm]

/-- The occupied centers viewed as vertices of the already proved net
graph. Subtyping changes no recorded center or cardinality. -/
noncomputable def FlatTorusNet.occupiedCenterSet {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    Finset N.centers := by
  classical
  exact (N.occupiedCells W).subtype (· ∈ N.centers)

@[simp] theorem FlatTorusNet.mem_occupiedCenterSet {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (c : N.centers) :
    c ∈ N.occupiedCenterSet W ↔ c.val ∈ N.occupiedCells W := by
  classical
  exact Finset.mem_subtype

@[simp] theorem FlatTorusNet.occupiedCenterSet_card {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    (N.occupiedCenterSet W).card = (N.occupiedCells W).card := by
  classical
  rw [FlatTorusNet.occupiedCenterSet, Finset.card_subtype]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro c hc
  exact (Finset.mem_filter.mp hc).1

/-- The topological closed-cell cover gives an actual connected animal
in `N.graph`, not just a separate isomorphic graph (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.occupiedCenterSet_connected {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (W : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hW : IsConnected W) :
    (N.graph.induce (N.occupiedCenterSet W : Set N.centers)).Connected := by
  classical
  let f : (closedCellGraph (fun c : N.occupiedCells W => N.cell c.val)) →g
      (N.graph.induce (N.occupiedCenterSet W : Set N.centers)) :=
    { toFun := fun c => ⟨⟨c.val, (Finset.mem_filter.mp c.property).1⟩,
        (N.mem_occupiedCenterSet W _).mpr c.property⟩
      map_rel' := by
        intro c d h
        exact ⟨fun he => h.1 (Subtype.ext (congrArg (fun z => z.val) he)), h.2⟩ }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨⟨c.val.val, (N.mem_occupiedCenterSet W c.val).mp c.property⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl
  exact (N.occupiedCells_connected W hW).map f hf

/-- The specified elementary root determines a root center belonging
to the actual connected anchor-region animal (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.owner_mem_occupiedAnchorRegion {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} (hroot : root ∈ V) :
    (⟨N.triangleOwner root, N.triangleOwner_mem root⟩ : N.centers) ∈
      N.occupiedCenterSet (quotientAnchorRegion n Θ₁ Θ₂ V) := by
  classical
  apply (N.mem_occupiedCenterSet _ _).mpr
  apply N.supportCells_subset_anchorRegionCells V
  exact Finset.mem_image.mpr ⟨root, hroot, rfl⟩

/-- The actual anchor-region cover is one of the counted rooted animal
shapes whenever its proved cardinal budget is within `M`. This helper
connects the geometric cover and the exact decoder carriers. -/
noncomputable def FlatTorusNet.anchorRegionAnimal_of_card_le
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hV : ((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).Connected)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (hroot : root ∈ V)
    (M : ℕ) (hcard : (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V)).card ≤ M) :
    N.animalShapes ⟨N.triangleOwner root, N.triangleOwner_mem root⟩ M :=
  ⟨N.occupiedCenterSet (quotientAnchorRegion n Θ₁ Θ₂ V),
    by simpa only [N.occupiedCenterSet_card] using hcard,
    N.owner_mem_occupiedAnchorRegion V hroot,
    N.occupiedCenterSet_connected _ (quotientAnchorRegion_connected n Θ₁ Θ₂ V hV)⟩

end TiltedIsing.Impl.Lozenge

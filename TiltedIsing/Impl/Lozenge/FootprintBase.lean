-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Projection
public import TiltedIsing.Impl.Lozenge.FootprintCore
public import TiltedIsing.Impl.Lozenge.GeometryPaths
public import TiltedIsing.Impl.Tetris.Sorting
public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Tetris.DotArrow
public import TiltedIsing.Impl.Tetris.FirstExit
public import TiltedIsing.Impl.Tetris.PolymerFactorization
public import TiltedIsing.Impl.Tetris.CorrectCountBasic
public import TiltedIsing.Impl.Tetris.CorrectCountLocal

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- Put the T₁ sorting direction of the source in the vertical position used by the
dot-and-arrow encoding: the original coordinates `(x₁,x₂,x₃)` become `(x₂,x₃,x₁)`.
The sorting plane is therefore indexed by `(x₂,x₃)` (Definition 3.1 [`def:footprint`]). -/
def t1SortingRelabel (σ : Cube → Bool) : Cube → Bool :=
  fun c => σ (c.2.2, c.1, c.2.1)

/-- A finite-volume HMSOS input has a monotone T₁ image, and that image retains the coordinate
fiber ends needed for its diagonal tiling. This uses the periodic sorting theorem rather than
assuming monotonicity or ends of the reference (Definition 3.1 [`def:footprint`]). -/
theorem tetrisZero_hmsosImage_properties (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    IsMonotoneSurface (tetris 0 H) ∧
      (∀ i : Fin 3, HasFiberEnds i (tetris 0 H)) := by
  have hendsH := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M H hperiodic
  have himage : tetris 0 H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ M H hperiodic 0
  have hendsImage := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M (tetris 0 H) himage
  have hantiH₁ : AntitoneIn 1 H := by
    intro c
    rcases c with ⟨x, y, z⟩
    change H (x, y + 1, z) ≤ H (x, y, z)
    rw [hH.1 (x, y + 1) z, hH.1 (x, y) z]
    by_cases hz : z < TiltedIsing.columnHeight H (x, y + 1)
    · have hz' : z < TiltedIsing.columnHeight H (x, y) :=
        lt_of_lt_of_le hz (hH.2 x y)
      simp [hz, hz']
    · simp [hz]
  have hantiH₂ : AntitoneIn 2 H := by
    intro c
    rcases c with ⟨x, y, z⟩
    change H (x, y, z + 1) ≤ H (x, y, z)
    rw [hH.1 (x, y) (z + 1), hH.1 (x, y) z]
    by_cases hz : z + 1 < TiltedIsing.columnHeight H (x, y)
    · have hz' : z < TiltedIsing.columnHeight H (x, y) := by omega
      simp [hz, hz']
    · simp [hz]
  refine ⟨?_, hendsImage⟩
  exact ⟨tetris_antitone_in 0 H (hendsH 0),
    tetris_preserves_monotone 0 1 (by decide) H (hendsH 0) hantiH₁,
    tetris_preserves_monotone 0 2 (by decide) H (hendsH 0) hantiH₂⟩

/-- Relabeling the monotone T₁ image makes it a monotone surface in the canonical vertical
sorting coordinates used by `Projection`. -/
theorem t1SortingRelabel_monotone (σ : Cube → Bool) (hσ : IsMonotoneSurface σ) :
    Monotone3 (t1SortingRelabel σ) := by
  intro c i hc
  have hle : t1SortingRelabel σ c ≤
      t1SortingRelabel σ (c - TiltedIsing.unitVec i) := by
    fin_cases i
    · have h := hσ.2.1 (c.2.2, c.1 - 1, c.2.1)
      simpa [t1SortingRelabel, AntitoneIn, stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec] using h
    · have h := hσ.2.2 (c.2.2, c.1, c.2.1 - 1)
      simpa [t1SortingRelabel, AntitoneIn, stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec] using h
    · have h := hσ.1 (c.2.2 - 1, c.1, c.2.1)
      simpa [t1SortingRelabel, AntitoneIn, stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec] using h
  cases hv : t1SortingRelabel σ (c - TiltedIsing.unitVec i) with
  | true => rfl
  | false =>
      have hnot : ¬ ((true : Bool) ≤ false) := by decide
      exact False.elim (hnot (by simpa [hc, hv] using hle))

/-- Relabeling carries coordinate fiber ends to the corresponding canonical directions. -/
theorem t1SortingRelabel_hasFiberEnds (σ : Cube → Bool)
    (hσ₀ : HasFiberEnds 0 σ) (hσ₁ : HasFiberEnds 1 σ) (hσ₂ : HasFiberEnds 2 σ) :
    ∀ i : Fin 3, HasFiberEnds i (t1SortingRelabel σ) := by
  intro i
  fin_cases i
  · intro c
    change HasEnds (fiber 0 (t1SortingRelabel σ) c)
    have hfiber : fiber 0 (t1SortingRelabel σ) c =
        fiber 1 σ (c.2.2, 0, c.2.1) := by
      funext z
      rfl
    rw [hfiber]
    exact hσ₁ (c.2.2, 0, c.2.1)
  · intro c
    change HasEnds (fiber 1 (t1SortingRelabel σ) c)
    have hfiber : fiber 1 (t1SortingRelabel σ) c =
        fiber 2 σ (c.2.2, c.1, 0) := by
      funext z
      rfl
    rw [hfiber]
    exact hσ₂ (c.2.2, c.1, 0)
  · intro c
    change HasEnds (fiber 2 (t1SortingRelabel σ) c)
    have hfiber : fiber 2 (t1SortingRelabel σ) c =
        fiber 0 σ (0, c.1, c.2.1) := by
      funext z
      rfl
    rw [hfiber]
    exact hσ₀ (0, c.1, c.2.1)

/-- The relabeled first Tetris image is a graph over the sorting plane. Its vertical columns are
the sorted original direction-zero fibers (Definition 3.1 [`def:footprint`]). -/
theorem t1SortingRelabel_tetris0_graph (H : Cube → Bool) (hends : HasFiberEnds 0 H) :
    IsGraphConfiguration (t1SortingRelabel (tetris 0 H)) := by
  intro x z
  let φ := t1SortingRelabel (tetris 0 H)
  let ω := fiber 0 H (z, x.1, x.2)
  have hsort (k : ℤ) : tetris 0 H (k, x.1, x.2) = sorted ω k := by
    have hfiber0 : fiber 0 H (k, x.1, x.2) = ω := by
      funext w
      rfl
    calc
      tetris 0 H (k, x.1, x.2) =
          decide (k < charge (fiber 0 H (k, x.1, x.2))) :=
        tetris_apply 0 H hends (k, x.1, x.2)
      _ = sorted ω k := by rw [hfiber0]; rfl
  have hfiber : fiber 2 φ (x.1, x.2, 0) = sorted ω := by
    funext k
    change φ (x.1, x.2, k) = sorted ω k
    simpa [φ, t1SortingRelabel] using hsort k
  have hcharge : charge (fiber 2 φ (x.1, x.2, 0)) =
      charge (fiber 0 H (z, x.1, x.2)) := by
    rw [hfiber]
    exact charge_sorted ω (hends (z, x.1, x.2))
  calc
    φ (x.1, x.2, z) = tetris 0 H (z, x.1, x.2) := rfl
    _ = decide (z < charge (fiber 0 H (z, x.1, x.2))) :=
      tetris_apply 0 H hends (z, x.1, x.2)
    _ = decide (z < charge (fiber 2 φ (x.1, x.2, 0))) := by rw [hcharge]
    _ = decide (z < TiltedIsing.columnHeight φ x) := by
      rw [← charge_column_eq_columnHeight φ x]

/-- A face-adjacent pair of sorting squares differs by one signed coordinate step. -/
private theorem sqAdj_coordinate_cases {x y : Square} (hxy : SqAdj x y) :
    (x.1 = y.1 ∧ x.2 = y.2 + 1) ∨
    (x.1 = y.1 ∧ y.2 = x.2 + 1) ∨
    (x.2 = y.2 ∧ x.1 = y.1 + 1) ∨
    (x.2 = y.2 ∧ y.1 = x.1 + 1) := by
  simp only [SqAdj] at hxy
  omega

private theorem sqAdj_symm {x y : Square} (hxy : SqAdj x y) : SqAdj y x := by
  unfold SqAdj at hxy ⊢
  rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg,
    show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
  exact hxy

private theorem sqStarDist_le_one_of_SqAdj {x y : Square} (hxy : SqAdj x y) :
    sqStarDist x y ≤ 1 := by
  have h₁ : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold SqAdj at hxy; omega
  have h₂ : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold SqAdj at hxy; omega
  have hmax : max (Int.natAbs (x.1 - y.1)) (Int.natAbs (x.2 - y.2)) ≤ 1 :=
    max_le_iff.mpr ⟨h₁, h₂⟩
  simpa [sqStarDist_eq_supDist] using hmax

/-- For a graph reference, each sorting-plane column has a unique reference dot in the footprint.
The dot's base height plus one is the column height (§3.1 [`sec:hmsos`]). -/
theorem footprintColumnDot_recovery (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    (D : Finset Square) {x : Square} (hx : x ∈ nbhd2 (D : Set Square)) :
    ∃! q : SurfacePlaquette φ,
      q ∈ footprintPlaquettes φ (nbhd2 (D : Set Square)) ∧
        q.1.2 = 2 ∧ squareOfCube q.1.1 = x ∧
          q.1.1.2.2 + 1 = TiltedIsing.columnHeight φ x := by
  let z := TiltedIsing.columnHeight φ x - 1
  let c : Cube := (x.1, x.2, z)
  have hface : IsSurfacePlaquette φ c 2 := by
    constructor
    · change φ (x.1, x.2, z) = true
      rw [hgraph x z]
      simp [z]
    · have hcoord : c + TiltedIsing.unitVec 2 = (x.1, x.2, z + 1) := by
        simp [c, TiltedIsing.unitVec]
      rw [hcoord, hgraph x (z + 1)]
      simp [z]
  let q : SurfacePlaquette φ := ⟨(c, 2), hface⟩
  have hqmem : q ∈ footprintPlaquettes φ (nbhd2 (D : Set Square)) := by
    change squareOfCube c ∈ nbhd2 (D : Set Square)
    simpa [c, squareOfCube] using hx
  have hqdata : q.1.2 = 2 ∧ squareOfCube q.1.1 = x ∧
      q.1.1.2.2 + 1 = TiltedIsing.columnHeight φ x := by
    simp [q, c, z, squareOfCube]
  refine ⟨q, ⟨hqmem, hqdata⟩, ?_⟩
  intro r hr
  rcases r with ⟨⟨a, i⟩, har⟩
  have hi : i = 2 := hr.2.1
  have hxy : squareOfCube a = x := hr.2.2.1
  have hz : a.2.2 + 1 = TiltedIsing.columnHeight φ x := hr.2.2.2
  have hxy' : a.1 = x.1 ∧ a.2.1 = x.2 := by
    constructor
    · have h := congrArg Prod.fst hxy
      simpa [squareOfCube] using h
    · have h := congrArg Prod.snd hxy
      simpa [squareOfCube] using h
  have ha : a = c := by
    have hz' : a.2.2 = z := by dsimp [z]; omega
    cases a with
    | mk a₁ a₂ => cases a₂ with
      | mk a₂₁ a₂₂ => simp_all [c]
  apply Subtype.ext
  simp [q, c, ha, hi]

/-- The radius-two sorting-plane block around a square (the proof of Lemma 3.2 [`lem:footprint-overlap`]).
-/
def footprintSquareBlock (v : Square) : Finset Square :=
  Finset.Icc (v.1 - 2, v.2 - 2) (v.1 + 2, v.2 + 2)

/-- The radius-two block contains exactly twenty-five sorting-plane squares. -/
theorem footprintSquareBlock_card (v : Square) :
    (footprintSquareBlock v).card = 25 := by
  rw [footprintSquareBlock, Finset.card_Icc_prod]
  simp [Int.card_Icc, show v.1 + 2 + 1 - (v.1 - 2) = 5 by omega,
    show v.2 + 2 + 1 - (v.2 - 2) = 5 by omega]

/-- Every plaquette selected for a footprint has its base square in the two-square
neighborhood (Definition 3.1 [`def:footprint`]). -/
theorem footprintPlaquette_base_mem_twoNeighborhood (φ : Cube → Bool)
    (D : Finset Square) {q : SurfacePlaquette φ}
    (hq : q ∈ footprintPlaquettes φ (nbhd2 (D : Set Square))) :
    squareOfCube q.1.1 ∈ nbhd2 (D : Set Square) := by
  rcases q with ⟨⟨c, i⟩, _⟩
  fin_cases i
  · change squareOfCube c ∈ nbhd2 (D : Set Square) ∧ _ at hq
    exact hq.1
  · change squareOfCube c ∈ nbhd2 (D : Set Square) ∧ _ at hq
    exact hq.1
  · change squareOfCube c ∈ nbhd2 (D : Set Square) at hq
    exact hq

private theorem mem_twoNeighborhood_exists_dist (D : Finset Square) (v : Square)
    (hv : v ∈ nbhd2 (D : Set Square)) :
    ∃ x ∈ D, sqStarDist v x ≤ 2 := by
  change sInf ((fun y => (sqStarDist v y : WithTop ℕ)) '' (D : Set Square)) ≤ 2 at hv
  by_cases hD : D.Nonempty
  · have hnonempty : ((fun y => (sqStarDist v y : WithTop ℕ)) ''
        (D : Set Square)).Nonempty := hD.to_set.image _
    obtain ⟨x, hx, heq⟩ := csInf_mem hnonempty
    refine ⟨x, hx, ?_⟩
    rw [← heq] at hv
    change (sqStarDist v x : WithTop ℕ) ≤ ((2 : ℕ) : WithTop ℕ) at hv
    exact WithTop.coe_le_coe.mp hv
  · have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    simp [sqStarDistToSet, hempty] at hv

/-- Face-connectedness of the sorting-plane two-square neighborhood. -/
def SortingPlaneFaceConnected (S : Set Square) : Prop :=
  ∀ ⦃x y : Square⦄, x ∈ S → y ∈ S →
    Relation.ReflTransGen (fun a b : Square => a ∈ S ∧ b ∈ S ∧ SqAdj a b) x y

private theorem sqStarDistToSet_le_of_mem (D : Set Square) {a : Square}
    (ha : a ∈ D) (x : Square) :
    sqStarDistToSet x D ≤ (sqStarDist x a : WithTop ℕ) := by
  change sInf ((fun z => (sqStarDist x z : WithTop ℕ)) '' D) ≤ _
  exact sInf_le ⟨a, ha, rfl⟩

private theorem mem_nbhd2_of_dist_to_mem (D : Set Square) {a : Square}
    (ha : a ∈ D) (x : Square) (hxa : sqStarDist x a ≤ 2) : x ∈ nbhd2 D := by
  change sqStarDistToSet x D ≤ 2
  exact (sqStarDistToSet_le_of_mem D ha x).trans (WithTop.coe_le_coe.mpr hxa)

private def footprintPlaneAdj (D : Set Square) (x y : Square) : Prop :=
  x ∈ nbhd2 D ∧ y ∈ nbhd2 D ∧ SqAdj x y

private theorem sqStarGraph_existsWalk (x y : Square) :
    ∃ p : sqStarGraph.Walk x y, p.length = sqStarDist x y := by
  by_cases hxy : x = y
  · subst y
    exact ⟨.nil, by simp [sqStarDist]⟩
  · have hdist : sqStarDist x y ≠ 0 := by
      rw [sqStarDist_eq_supDist]
      intro h
      have h₁ : (x.1 - y.1).natAbs = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc
          _ ≤ max (x.1 - y.1).natAbs (x.2 - y.2).natAbs := le_max_left _ _
          _ = 0 := h
      have h₂ : (x.2 - y.2).natAbs = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc
          _ ≤ max (x.1 - y.1).natAbs (x.2 - y.2).natAbs := le_max_right _ _
          _ = 0 := h
      exact hxy (Prod.ext (by omega : x.1 = y.1) (by omega : x.2 = y.2))
    have hdist' : sqStarGraph.dist x y ≠ 0 := by simpa [sqStarDist] using hdist
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hdist'
    exact ⟨p, by simpa [sqStarDist] using hp⟩

private theorem footprintFacePath_of_starAdj (D : Set Square) {a x y : Square}
    (ha : a ∈ D) (hxa : sqStarDist x a ≤ 2) (hya : sqStarDist y a ≤ 2)
    (hxy : SqStarAdj x y) :
    Relation.ReflTransGen (footprintPlaneAdj D) x y := by
  have hxmem := mem_nbhd2_of_dist_to_mem D ha x hxa
  have hymem := mem_nbhd2_of_dist_to_mem D ha y hya
  by_cases hface : SqAdj x y
  · exact .single ⟨hxmem, hymem, hface⟩
  · have hsup : max (x.1 - y.1).natAbs (x.2 - y.2).natAbs = 1 := hxy.2
    have h₁le : (x.1 - y.1).natAbs ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hsup)
    have h₂le : (x.2 - y.2).natAbs ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hsup)
    have h₁ : (x.1 - y.1).natAbs = 1 := by
      by_contra hneq
      have hzero : (x.1 - y.1).natAbs = 0 := by omega
      have h₂eq : (x.2 - y.2).natAbs = 1 := by rw [hzero] at hsup; simpa using hsup
      exact hface (by unfold SqAdj; rw [hzero, h₂eq])
    have h₂ : (x.2 - y.2).natAbs = 1 := by
      by_contra hneq
      have hzero : (x.2 - y.2).natAbs = 0 := by omega
      have h₁eq : (x.1 - y.1).natAbs = 1 := by rw [hzero] at hsup; simpa using hsup
      exact hface (by unfold SqAdj; rw [h₁eq, hzero])
    let z : Square := (x.1, y.2)
    have hxa' : max (x.1 - a.1).natAbs (x.2 - a.2).natAbs ≤ 2 := by
      simpa [sqStarDist_eq_supDist] using hxa
    have hya' : max (y.1 - a.1).natAbs (y.2 - a.2).natAbs ≤ 2 := by
      simpa [sqStarDist_eq_supDist] using hya
    have hz₁ : (z.1 - a.1).natAbs ≤ 2 := by
      dsimp [z]
      exact le_trans (le_max_left _ _) hxa'
    have hz₂ : (z.2 - a.2).natAbs ≤ 2 := by
      dsimp [z]
      exact le_trans (le_max_right _ _) hya'
    have hzmem := mem_nbhd2_of_dist_to_mem D ha z (by
      rw [sqStarDist_eq_supDist]
      exact max_le_iff.mpr ⟨hz₁, hz₂⟩)
    have hface₁ : SqAdj x z := by
      change (x.1 - x.1).natAbs + (x.2 - y.2).natAbs = 1
      rw [h₂]
      simp
    have hface₂ : SqAdj z y := by
      change (x.1 - y.1).natAbs + (y.2 - y.2).natAbs = 1
      rw [h₁]
      simp
    exact (Relation.ReflTransGen.single ⟨hxmem, hzmem, hface₁⟩).trans
      (Relation.ReflTransGen.single ⟨hzmem, hymem, hface₂⟩)

private theorem footprintWalk_facePath (D : Set Square) {a x : Square}
    (ha : a ∈ D) (p : sqStarGraph.Walk x a) (hp : p.length ≤ 2) :
    Relation.ReflTransGen (footprintPlaneAdj D) x a := by
  induction p with
  | nil => exact .refl
  | @cons x y a hxy p ih =>
      have hlength : p.length + 1 ≤ 2 := by
        simpa only [SimpleGraph.Walk.length_cons] using hp
      have htail : p.length ≤ 2 := by omega
      have hxDist : sqStarDist x a ≤ 2 := by
        have hdist := sqStarGraph.dist_le (SimpleGraph.Walk.cons hxy p)
        have hdist' : sqStarDist x a ≤ p.length + 1 := by simpa [sqStarDist] using hdist
        exact hdist'.trans hlength
      have hyDist : sqStarDist y a ≤ 2 := by
        have hdist := sqStarGraph.dist_le p
        have hdist' : sqStarDist y a ≤ p.length := by simpa [sqStarDist] using hdist
        exact hdist'.trans htail
      have hlocal : Relation.ReflTransGen (footprintPlaneAdj D) x y := by
        change SqStarAdj x y at hxy
        exact footprintFacePath_of_starAdj D ha hxDist hyDist hxy
      exact hlocal.trans (ih ha htail)

private theorem reflTransGen_symm_of_symmetric {α : Type*} {R : α → α → Prop}
    (hR : ∀ a b, R a b → R b a) {a b : α}
    (p : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction p with
  | refl => exact .refl
  | @tail b c p hbc ih => exact Relation.ReflTransGen.head (hR b c hbc) ih

private theorem footprintPath_of_starPath (D : Set Square) {a b : Square}
    (hpath : Relation.ReflTransGen
      (fun x y : Square => x ∈ D ∧ y ∈ D ∧ SqStarAdj x y) a b) :
    Relation.ReflTransGen (footprintPlaneAdj D) a b := by
  induction hpath with
  | refl => exact .refl
  | @tail p q hpath hpq ih =>
      have hdistP : sqStarDist p p ≤ 2 := by simp [sqStarDist_eq_supDist]
      have hdistQ : sqStarDist q p ≤ 2 := by
        have hs := hpq.2.2.2
        have h₁ : (q.1 - p.1).natAbs = (p.1 - q.1).natAbs := by
          rw [show q.1 - p.1 = -(p.1 - q.1) by ring, Int.natAbs_neg]
        have h₂ : (q.2 - p.2).natAbs = (p.2 - q.2).natAbs := by
          rw [show q.2 - p.2 = -(p.2 - q.2) by ring, Int.natAbs_neg]
        rw [sqStarDist_eq_supDist, h₁, h₂, hs]
        norm_num
      have hlocal := footprintFacePath_of_starAdj D hpq.1 hdistP hdistQ hpq.2.2
      exact ih.trans hlocal

/-- The radius-two neighborhood of a finite `*`-connected support is face-connected. The
intermediate squares used to split diagonal `*`-steps lie in the same radius-two block; the
reference footprint includes the complete wall plaquettes over those face steps
(Definition 3.1 [`def:footprint`]; see also the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem footprintNeighborhood_faceConnected (D : Finset Square)
    (hDconn : SqStarConnected (D : Set Square)) :
    SortingPlaneFaceConnected (nbhd2 (D : Set Square)) := by
  intro x y hx hy
  obtain ⟨a, ha, hxa⟩ := mem_twoNeighborhood_exists_dist D x hx
  obtain ⟨b, hb, hyb⟩ := mem_twoNeighborhood_exists_dist D y hy
  let R := footprintPlaneAdj (D : Set Square)
  have hR : ∀ p q, R p q → R q p := by
    intro p q hpq
    exact ⟨hpq.2.1, hpq.1, sqAdj_symm hpq.2.2⟩
  obtain ⟨px, hpx⟩ := sqStarGraph_existsWalk x a
  have hpxle : px.length ≤ 2 := by rw [hpx]; exact hxa
  have hxaPath := footprintWalk_facePath (D : Set Square) ha px hpxle
  obtain ⟨py, hpy⟩ := sqStarGraph_existsWalk y b
  have hpyle : py.length ≤ 2 := by rw [hpy]; exact hyb
  have hybPath := footprintWalk_facePath (D : Set Square) hb py hpyle
  have hab : Relation.ReflTransGen R a b := by
    exact footprintPath_of_starPath (D : Set Square) (hDconn ha hb)
  exact hxaPath.trans (hab.trans (reflTransGen_symm_of_symmetric hR hybPath))

private theorem mem_oneNeighborhood_exists_dist (D : Finset Square) (v : Square)
    (hv : v ∈ nbhd1 (D : Set Square)) :
    ∃ x ∈ D, sqStarDist v x ≤ 1 := by
  change sInf ((fun y => (sqStarDist v y : WithTop ℕ)) '' (D : Set Square)) ≤ 1 at hv
  by_cases hD : D.Nonempty
  · have hnonempty : ((fun y => (sqStarDist v y : WithTop ℕ)) ''
        (D : Set Square)).Nonempty := hD.to_set.image _
    obtain ⟨x, hx, heq⟩ := csInf_mem hnonempty
    refine ⟨x, hx, ?_⟩
    rw [← heq] at hv
    change (sqStarDist v x : WithTop ℕ) ≤ ((1 : ℕ) : WithTop ℕ) at hv
    exact WithTop.coe_le_coe.mp hv
  · have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    simp [sqStarDistToSet, hempty] at hv

private theorem nbhd1_mem_nbhd2 (D : Finset Square) {x : Square}
    (hx : x ∈ nbhd1 (D : Set Square)) : x ∈ nbhd2 (D : Set Square) := by
  change sqStarDistToSet x (D : Set Square) ≤ 1 at hx
  change sqStarDistToSet x (D : Set Square) ≤ 2
  exact le_trans hx (by norm_num)

private theorem sqAdj_mem_nbhd2_of_mem_nbhd1 (D : Finset Square) {x y : Square}
    (hxy : SqAdj x y) (hx : x ∈ nbhd1 (D : Set Square)) :
    y ∈ nbhd2 (D : Set Square) := by
  obtain ⟨a, ha, hdist⟩ := mem_oneNeighborhood_exists_dist D x hx
  have hdistSup : max (Int.natAbs (x.1 - a.1)) (Int.natAbs (x.2 - a.2)) ≤ 1 := by
    simpa [sqStarDist_eq_supDist] using hdist
  have hadjSup : max (Int.natAbs (y.1 - x.1)) (Int.natAbs (y.2 - x.2)) ≤ 1 := by
    simpa [sqStarDist_eq_supDist] using sqStarDist_le_one_of_SqAdj (sqAdj_symm hxy)
  have hy₁ : Int.natAbs (y.1 - a.1) ≤ 2 := by
    calc
      Int.natAbs (y.1 - a.1) = Int.natAbs ((y.1 - x.1) + (x.1 - a.1)) := by congr 1 <;> ring
      _ ≤ Int.natAbs (y.1 - x.1) + Int.natAbs (x.1 - a.1) := Int.natAbs_add_le _ _
      _ ≤ 2 := Nat.add_le_add
        (le_trans (le_max_left _ _) hadjSup) (le_trans (le_max_left _ _) hdistSup)
  have hy₂ : Int.natAbs (y.2 - a.2) ≤ 2 := by
    calc
      Int.natAbs (y.2 - a.2) = Int.natAbs ((y.2 - x.2) + (x.2 - a.2)) := by congr 1 <;> ring
      _ ≤ Int.natAbs (y.2 - x.2) + Int.natAbs (x.2 - a.2) := Int.natAbs_add_le _ _
      _ ≤ 2 := Nat.add_le_add
        (le_trans (le_max_right _ _) hadjSup) (le_trans (le_max_right _ _) hdistSup)
  have hdistYa : sqStarDist y a ≤ 2 := by
    simpa [sqStarDist_eq_supDist] using
      (max_le_iff.mpr ⟨hy₁, hy₂⟩ :
        max (Int.natAbs (y.1 - a.1)) (Int.natAbs (y.2 - a.2)) ≤ 2)
  have hle : sqStarDistToSet y (D : Set Square) ≤ sqStarDist y a := by
    change sInf ((fun t => (sqStarDist y t : WithTop ℕ)) '' (D : Set Square)) ≤ _
    exact sInf_le ⟨a, ha, rfl⟩
  change sqStarDistToSet y (D : Set Square) ≤ 2
  exact le_trans hle (WithTop.coe_le_coe.mpr hdistYa)

private theorem sqAdj_endpoints_mem_nbhd2 (D : Finset Square) {x y : Square}
    (hxy : SqAdj x y) (hincident : x ∈ nbhd1 (D : Set Square) ∨
      y ∈ nbhd1 (D : Set Square)) :
    x ∈ nbhd2 (D : Set Square) ∧ y ∈ nbhd2 (D : Set Square) := by
  rcases hincident with hx | hy
  · exact ⟨nbhd1_mem_nbhd2 D hx, sqAdj_mem_nbhd2_of_mem_nbhd1 D hxy hx⟩
  · exact ⟨sqAdj_mem_nbhd2_of_mem_nbhd1 D (sqAdj_symm hxy) hy,
      nbhd1_mem_nbhd2 D hy⟩

/-- Every reference arrow on an edge incident to `D†` is a reference wall plaquette in the
footprint over `D‡` (§3.1 [`sec:hmsos`]). -/
theorem footprintArrow_in_patch (φ : Cube → Bool) (hmono : Monotone3 φ)
    (D : Finset Square) {x y : Square} (hxy : SqAdj x y)
    (hincident : x ∈ nbhd1 (D : Set Square) ∨ y ∈ nbhd1 (D : Set Square))
    {z : ℤ} (hz : z ∈ arrowLevels φ x y) :
    ∃ q : SurfacePlaquette φ,
      q ∈ footprintPlaquettes φ (nbhd2 (D : Set Square)) ∧
        q.1.1 = (y.1, y.2, z) ∧
          ((q.1.2 = 0 ∧ x = (y.1 + 1, y.2)) ∨
            (q.1.2 = 1 ∧ x = (y.1, y.2 + 1))) := by
  have hends := sqAdj_endpoints_mem_nbhd2 D hxy hincident
  have harrow : φ (x.1, x.2, z) = false ∧ φ (y.1, y.2, z) = true := by
    simpa [arrowLevels, column, fiber, setCubeCoord] using hz
  have hcases := sqAdj_coordinate_cases hxy
  rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hwall : φ ((y.1, y.2, z) + TiltedIsing.unitVec 1) = false := by
      simpa [h₁, h₂, TiltedIsing.unitVec] using harrow.1
    let c : Cube := (y.1, y.2, z)
    let q : SurfacePlaquette φ := ⟨(c, 1), ⟨harrow.2, by simpa [c] using hwall⟩⟩
    have hqmem : q ∈ footprintPlaquettes φ (nbhd2 (D : Set Square)) := by
      simp only [q, footprintPlaquettes, c, squareOfCube]
      refine ⟨hends.2, ?_⟩
      have hnext : (y.1, y.2 + 1) = x := by
        apply Prod.ext
        · exact h₁.symm
        · exact h₂.symm
      rw [hnext]
      exact hends.1
    exact ⟨q, hqmem, rfl, Or.inr ⟨rfl, by ext <;> assumption⟩⟩
  · have htrue : φ (x.1, x.2, z) = true := by
      have h := hmono (y.1, y.2, z) 1 harrow.2
      simpa [h₁, h₂, TiltedIsing.unitVec] using h
    simp [htrue] at harrow
  · have hwall : φ ((y.1, y.2, z) + TiltedIsing.unitVec 0) = false := by
      simpa [h₁, h₂, TiltedIsing.unitVec] using harrow.1
    let c : Cube := (y.1, y.2, z)
    let q : SurfacePlaquette φ := ⟨(c, 0), ⟨harrow.2, by simpa [c] using hwall⟩⟩
    have hqmem : q ∈ footprintPlaquettes φ (nbhd2 (D : Set Square)) := by
      simp only [q, footprintPlaquettes, c, squareOfCube]
      refine ⟨hends.2, ?_⟩
      have hnext : (y.1 + 1, y.2) = x := by
        apply Prod.ext
        · exact h₂.symm
        · exact h₁.symm
      rw [hnext]
      exact hends.1
    exact ⟨q, hqmem, rfl, Or.inl ⟨rfl, by ext <;> assumption⟩⟩
  · have htrue : φ (x.1, x.2, z) = true := by
      have h := hmono (y.1, y.2, z) 0 harrow.2
      simpa [h₁, h₂, TiltedIsing.unitVec] using h
    simp [htrue] at harrow

private theorem incidentDirectedEdges_mem_of_endpoints (S : Set Square) (hS : S.Finite)
    {x y : Square} (hxy : SqAdj x y) (hx : x ∈ S) (hy : y ∈ S) :
    (x, y) ∈ incidentDirectedEdges S hS := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  have hneighbors : (y₁, y₂) ∈ squareNeighbors (x₁, x₂) := by
    rcases sqAdj_coordinate_cases hxy with h | h | h | h
    · rcases h with ⟨h₁, h₂⟩
      simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    · rcases h with ⟨h₁, h₂⟩
      simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    · rcases h with ⟨h₁, h₂⟩
      simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    · rcases h with ⟨h₁, h₂⟩
      simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
  apply Finset.mem_biUnion.mpr
  refine ⟨(x₁, x₂), hS.mem_toFinset.mpr hx, ?_⟩
  simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image]
  left
  exact ⟨(y₁, y₂), hneighbors, rfl⟩

/-- A radius-two neighborhood of a finite support is finite. -/
private theorem nbhd2_finite (D : Finset Square) : (nbhd2 (D : Set Square)).Finite := by
  let W := D.biUnion fun x => Finset.Icc (x.1 - 2, x.2 - 2) (x.1 + 2, x.2 + 2)
  have hball (x y : Square) :
      y ∈ Finset.Icc (x.1 - 2, x.2 - 2) (x.1 + 2, x.2 + 2) ↔ sqStarDist y x ≤ 2 := by
    simp only [Finset.mem_Icc, Prod.le_def, sqStarDist_eq_supDist, max_le_iff]
    omega
  have hW : (W : Set Square) = nbhd2 (D : Set Square) := by
    ext y
    simp only [W, Finset.mem_coe, Finset.mem_biUnion, hball]
    change (∃ x ∈ D, sqStarDist y x ≤ 2) ↔
      sInf ((fun x => (sqStarDist y x : WithTop ℕ)) '' (D : Set Square)) ≤ 2
    constructor
    · rintro ⟨x, hx, hdist⟩
      exact (sInf_le (Set.mem_image_of_mem _ hx)).trans (by exact_mod_cast hdist)
    · intro hdist
      by_cases hD : D.Nonempty
      · have hnonempty : ((fun x => (sqStarDist y x : WithTop ℕ)) ''
            (D : Set Square)).Nonempty := hD.to_set.image _
        obtain ⟨x, hx, heq⟩ := csInf_mem hnonempty
        refine ⟨x, hx, ?_⟩
        rw [← heq] at hdist
        change (sqStarDist y x : WithTop ℕ) ≤ ((2 : ℕ) : WithTop ℕ) at hdist
        exact WithTop.coe_le_coe.mp hdist
      · have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
        simp [hempty] at hdist
  rw [← hW]
  exact W.finite_toSet

private def footprintOccurrenceCode (φ : Cube → Bool) (q : SurfacePlaquette φ) :
    (Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ) :=
  match q.1.2 with
  | 0 => Sum.inr ⟨((q.1.1.1 + 1, q.1.1.2.1), squareOfCube q.1.1), q.1.1.2.2⟩
  | 1 => Sum.inr ⟨((q.1.1.1, q.1.1.2.1 + 1), squareOfCube q.1.1), q.1.1.2.2⟩
  | 2 => Sum.inl ⟨squareOfCube q.1.1, q.1.1.2.2⟩

private theorem footprintOccurrenceCode_injective (φ : Cube → Bool) :
    Function.Injective (footprintOccurrenceCode φ) := by
  intro q r hqr
  rcases q with ⟨⟨c, i⟩, hface⟩
  rcases r with ⟨⟨d, j⟩, hface'⟩
  apply Subtype.ext
  change (c, i) = (d, j)
  fin_cases i <;> fin_cases j <;>
    simp_all [footprintOccurrenceCode, squareOfCube, Prod.ext_iff] <;> omega

private theorem footprintOccurrenceCode_mem (φ : Cube → Bool) (S : Set Square)
    (hS : S.Finite) (hends : HasVerticalEnds φ) (q : SurfacePlaquette φ)
    (hq : q ∈ footprintPlaquettes φ S) :
    footprintOccurrenceCode φ q ∈ EnergyOccurrences φ S hS hends := by
  rcases q with ⟨⟨c, i⟩, hface⟩
  fin_cases i
  · have hq' : squareOfCube c ∈ S ∧
        ((squareOfCube c).1 + 1, (squareOfCube c).2) ∈ S := by
      change squareOfCube c ∈ S ∧
        ((squareOfCube c).1 + 1, (squareOfCube c).2) ∈ S
      exact hq
    have hlevels : c.2.2 ∈ arrowLevels φ
        ((squareOfCube c).1 + 1, (squareOfCube c).2) (squareOfCube c) := by
      have hu : c + TiltedIsing.unitVec 0 = (c.1 + 1, c.2) := by
        apply Prod.ext
        · simp [TiltedIsing.unitVec]
        · apply Prod.ext <;> simp [TiltedIsing.unitVec]
      have hfalse : φ (c.1 + 1, c.2) = false := by rw [← hu]; exact hface.2
      simpa [arrowLevels, column, fiber, setCubeCoord, squareOfCube] using
        (show φ (c.1 + 1, c.2) = false ∧ φ c = true from ⟨hfalse, hface.1⟩)
    have he : SqAdj ((squareOfCube c).1 + 1, (squareOfCube c).2) (squareOfCube c) := by
      simp [SqAdj, squareOfCube]
    have hmem := incidentDirectedEdges_mem_of_endpoints S hS he hq'.2 hq'.1
    have hhor :
        ⟨(((squareOfCube c).1 + 1, (squareOfCube c).2), squareOfCube c), c.2.2⟩ ∈
          HorizontalEnergyOccurrences φ S hS hends := by
      simp only [HorizontalEnergyOccurrences, Finset.mem_sigma]
      exact ⟨hmem,
        (arrowLevels_finite (hends ((squareOfCube c).1 + 1, (squareOfCube c).2))
          (hends (squareOfCube c))).mem_toFinset.mpr hlevels⟩
    have hresult : Sum.inr
        (⟨(((squareOfCube c).1 + 1, (squareOfCube c).2), squareOfCube c), c.2.2⟩ :
          Σ e : Square × Square, ℤ) ∈
        (VerticalEnergyOccurrences φ S hS hends).disjSum
          (HorizontalEnergyOccurrences φ S hS hends) := by
      rw [Finset.inr_mem_disjSum (s := VerticalEnergyOccurrences φ S hS hends)]
      exact hhor
    simpa [footprintOccurrenceCode, EnergyOccurrences, squareOfCube] using hresult
  · have hq' : squareOfCube c ∈ S ∧
        ((squareOfCube c).1, (squareOfCube c).2 + 1) ∈ S := by
      change squareOfCube c ∈ S ∧
        ((squareOfCube c).1, (squareOfCube c).2 + 1) ∈ S
      exact hq
    have hlevels : c.2.2 ∈ arrowLevels φ
        ((squareOfCube c).1, (squareOfCube c).2 + 1) (squareOfCube c) := by
      have hu : c + TiltedIsing.unitVec 1 = (c.1, (c.2.1 + 1, c.2.2)) := by
        apply Prod.ext
        · simp [TiltedIsing.unitVec]
        · apply Prod.ext <;> simp [TiltedIsing.unitVec]
      have hfalse : φ (c.1, (c.2.1 + 1, c.2.2)) = false := by rw [← hu]; exact hface.2
      simpa [arrowLevels, column, fiber, setCubeCoord, squareOfCube] using
        (show φ (c.1, (c.2.1 + 1, c.2.2)) = false ∧ φ c = true from ⟨hfalse, hface.1⟩)
    have he : SqAdj ((squareOfCube c).1, (squareOfCube c).2 + 1) (squareOfCube c) := by
      simp [SqAdj, squareOfCube]
    have hmem := incidentDirectedEdges_mem_of_endpoints S hS he hq'.2 hq'.1
    have hhor :
        ⟨(((squareOfCube c).1, (squareOfCube c).2 + 1), squareOfCube c), c.2.2⟩ ∈
          HorizontalEnergyOccurrences φ S hS hends := by
      simp only [HorizontalEnergyOccurrences, Finset.mem_sigma]
      exact ⟨hmem,
        (arrowLevels_finite (hends ((squareOfCube c).1, (squareOfCube c).2 + 1))
          (hends (squareOfCube c))).mem_toFinset.mpr hlevels⟩
    have hresult : Sum.inr
        (⟨(((squareOfCube c).1, (squareOfCube c).2 + 1), squareOfCube c), c.2.2⟩ :
          Σ e : Square × Square, ℤ) ∈
        (VerticalEnergyOccurrences φ S hS hends).disjSum
          (HorizontalEnergyOccurrences φ S hS hends) := by
      rw [Finset.inr_mem_disjSum (s := VerticalEnergyOccurrences φ S hS hends)]
      exact hhor
    simpa [footprintOccurrenceCode, EnergyOccurrences, squareOfCube] using hresult
  · have hq' : squareOfCube c ∈ S := by
      change squareOfCube c ∈ S
      exact hq
    have hlevels : c.2.2 ∈ dotLevels φ (squareOfCube c) := by
      change column φ (squareOfCube c) c.2.2 ≠
        column φ (squareOfCube c) (c.2.2 + 1)
      have hu : c + TiltedIsing.unitVec 2 = (c.1, (c.2.1, c.2.2 + 1)) := by
        apply Prod.ext
        · simp [TiltedIsing.unitVec]
        · apply Prod.ext <;> simp [TiltedIsing.unitVec]
      have hdiff : φ c ≠ φ (c.1, (c.2.1, c.2.2 + 1)) := by
        intro hEq
        have htrue : φ c = true := hface.1
        have hfalse : φ (c.1, (c.2.1, c.2.2 + 1)) = false := by
          rw [← hu]
          exact hface.2
        rw [htrue, hfalse] at hEq
        contradiction
      simpa [column, fiber, setCubeCoord, squareOfCube] using hdiff
    have hver :
        ⟨squareOfCube c, c.2.2⟩ ∈ VerticalEnergyOccurrences φ S hS hends := by
      simp only [VerticalEnergyOccurrences, Finset.mem_sigma]
      exact ⟨hS.mem_toFinset.mpr hq',
        (dotLevels_finite (hends (squareOfCube c))).mem_toFinset.mpr hlevels⟩
    have hresult : Sum.inl (⟨squareOfCube c, c.2.2⟩ : Σ x : Square, ℤ) ∈
        (VerticalEnergyOccurrences φ S hS hends).disjSum
          (HorizontalEnergyOccurrences φ S hS hends) := by
      rw [Finset.inl_mem_disjSum (t := HorizontalEnergyOccurrences φ S hS hends)]
      exact hver
    simpa [footprintOccurrenceCode, EnergyOccurrences, squareOfCube] using hresult

/-- The footprint over a finite sorting-plane region is finite when its reference columns have
vertical ends. Wall faces encode arrows and horizontal dots encode vertical disagreements
(Definition 3.1 [`def:footprint`]). -/
theorem footprintPlaquettes_finite (φ : Cube → Bool) (S : Set Square)
    (hS : S.Finite) (hends : HasVerticalEnds φ) :
    (footprintPlaquettes φ S).Finite := by
  let F := EnergyOccurrences φ S hS hends
  let code : (footprintPlaquettes φ S) → {a // a ∈ F} := fun q =>
    ⟨footprintOccurrenceCode φ q.1,
      footprintOccurrenceCode_mem φ S hS hends q.1 q.2⟩
  have hcode : Function.Injective code := by
    intro q r hqr
    apply Subtype.ext
    exact footprintOccurrenceCode_injective φ (congrArg Subtype.val hqr)
  letI : Finite {a // a ∈ F} := F.finite_toSet.to_subtype
  exact Finite.of_injective code hcode

private theorem incidentDirectedEdges_spec (S : Finset Square) (e : Square × Square)
    (he : e ∈ incidentDirectedEdges (S : Set Square) (by simp)) :
    SqAdj e.1 e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S) := by
  classical
  simp only [incidentDirectedEdges, Finset.finite_toSet_toFinset, Finset.mem_biUnion,
    directedEdgesAt, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨x, hx, ⟨y, hy, he⟩ | ⟨y, hy, he⟩⟩ <;> subst e <;>
    simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    constructor <;> first | exact Or.inl hx | exact Or.inr hx | norm_num [SqAdj]

theorem footprint_nbhd1_finite (D : Finset Square) :
    (nbhd1 (D : Set Square)).Finite := by
  rw [← defectNeighborhood_coe D]
  exact (defectNeighborhood D).finite_toSet

theorem hmsosFootprint_verticalEnds (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    HasVerticalEnds (t1SortingRelabel (tetris 0 H)) := by
  have hprops := tetrisZero_hmsosImage_properties n Θ₁ Θ₂ M H hH hperiodic
  have hendsAll := t1SortingRelabel_hasFiberEnds (tetris 0 H)
    (hprops.2 0) (hprops.2 1) (hprops.2 2)
  intro x
  exact hendsAll 2 (x.1, x.2, 0)

/-- Every horizontal arrow occurrence counted on `D†` injects into a distinct wall
plaquette of the footprint over `D‡` (§3.1 [`sec:hmsos`]). -/
private theorem hmsosFootprint_arrowOccurrenceInjection (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Finset Square) :
    ∃ f : {a : Σ e : Square × Square, ℤ // a ∈ HorizontalEnergyOccurrences
        (t1SortingRelabel (tetris 0 H)) (nbhd1 (D : Set Square))
        (footprint_nbhd1_finite D)
        (hmsosFootprint_verticalEnds n Θ₁ Θ₂ M H hH hperiodic)} →
      {q : SurfacePlaquette (t1SortingRelabel (tetris 0 H)) //
        q ∈ footprintPlaquettes (t1SortingRelabel (tetris 0 H))
          (nbhd2 (D : Set Square))},
      Function.Injective f ∧
        ∀ a : Σ e : Square × Square, ℤ,
          ∀ ha : a ∈ HorizontalEnergyOccurrences
            (t1SortingRelabel (tetris 0 H)) (nbhd1 (D : Set Square))
            (footprint_nbhd1_finite D)
            (hmsosFootprint_verticalEnds n Θ₁ Θ₂ M H hH hperiodic),
          (f ⟨a, ha⟩).1.1.1 = (a.1.2.1, a.1.2.2, a.2) ∧
            (((f ⟨a, ha⟩).1.1.2 = 0 ∧
                a.1.1 = (a.1.2.1 + 1, a.1.2.2)) ∨
              ((f ⟨a, ha⟩).1.1.2 = 1 ∧
                a.1.1 = (a.1.2.1, a.1.2.2 + 1))) := by
  classical
  let φ := t1SortingRelabel (tetris 0 H)
  let U := nbhd1 (D : Set Square)
  let V := nbhd2 (D : Set Square)
  have hmono : Monotone3 φ := by
    have hprops := tetrisZero_hmsosImage_properties n Θ₁ Θ₂ M H hH hperiodic
    exact t1SortingRelabel_monotone _ hprops.1
  have hends : HasVerticalEnds φ := hmsosFootprint_verticalEnds n Θ₁ Θ₂ M H hH hperiodic
  have hU : U.Finite := footprint_nbhd1_finite D
  have hV : V.Finite := nbhd2_finite D
  have hP : (footprintPlaquettes φ V).Finite := footprintPlaquettes_finite φ V hV hends
  let A := HorizontalEnergyOccurrences φ U hU hends
  have hspec (a : Σ e : Square × Square, ℤ) (ha : a ∈ A) :
      SqAdj a.1.1 a.1.2 ∧ a.2 ∈ arrowLevels φ a.1.1 a.1.2 ∧
        (a.1.1 ∈ U ∨ a.1.2 ∈ U) := by
    have ha' := Finset.mem_sigma.mp ha
    have he := incidentDirectedEdges_spec (defectNeighborhood D) a.1
      (by simpa [U, defectNeighborhood_coe] using ha'.1)
    have hz : a.2 ∈ arrowLevels φ a.1.1 a.1.2 := by
      exact (arrowLevels_finite (hends a.1.1) (hends a.1.2)).mem_toFinset.mp ha'.2
    refine ⟨he.1, hz, ?_⟩
    change a.1.1 ∈ U ∨ a.1.2 ∈ U
    have hUeq : (defectNeighborhood D : Set Square) = U := by
      simpa [U] using defectNeighborhood_coe D
    rw [← hUeq]
    exact he.2
  have hchoose (a : Σ e : Square × Square, ℤ) (ha : a ∈ A) :
      ∃ q : SurfacePlaquette φ,
        q ∈ footprintPlaquettes φ V ∧
          q.1.1 = (a.1.2.1, a.1.2.2, a.2) ∧
            ((q.1.2 = 0 ∧ a.1.1 = (a.1.2.1 + 1, a.1.2.2)) ∨
              (q.1.2 = 1 ∧ a.1.1 = (a.1.2.1, a.1.2.2 + 1))) := by
    exact footprintArrow_in_patch φ hmono D (hspec a ha).1 (hspec a ha).2.2
      (hspec a ha).2.1
  let f : {a : Σ e : Square × Square, ℤ // a ∈ A} → SurfacePlaquette φ := fun a =>
    Classical.choose (hchoose a.1 a.2)
  have hfmem (a : {a : Σ e : Square × Square, ℤ // a ∈ A}) :
      f a ∈ footprintPlaquettes φ V :=
    (Classical.choose_spec (hchoose a.1 a.2)).1
  have hfcode (a : {a : Σ e : Square × Square, ℤ // a ∈ A}) :
      footprintOccurrenceCode φ (f a) = Sum.inr a.1 := by
    have hq := Classical.choose_spec (hchoose a.1 a.2)
    have hbase := hq.2.1
    rcases hq.2.2 with hzero | hone
    · rcases hzero with ⟨haxis, hdir⟩
      change footprintOccurrenceCode φ (Classical.choose (hchoose a.1 a.2)) = Sum.inr a.1
      unfold footprintOccurrenceCode
      rw [haxis]
      dsimp
      rw [hbase]
      apply congrArg Sum.inr
      apply Sigma.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact congrArg Prod.fst hdir.symm
          · exact congrArg Prod.snd hdir.symm
        · have hsquare := congrArg squareOfCube hbase
          simpa [squareOfCube] using hsquare.symm
      · rfl
    · rcases hone with ⟨haxis, hdir⟩
      change footprintOccurrenceCode φ (Classical.choose (hchoose a.1 a.2)) = Sum.inr a.1
      unfold footprintOccurrenceCode
      rw [haxis]
      dsimp
      rw [hbase]
      apply congrArg Sum.inr
      apply Sigma.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact congrArg Prod.fst hdir.symm
          · exact congrArg Prod.snd hdir.symm
        · have hsquare := congrArg squareOfCube hbase
          simpa [squareOfCube] using hsquare.symm
      · rfl
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hcode := congrArg (footprintOccurrenceCode φ) hab
    rw [hfcode a, hfcode b] at hcode
    exact Sum.inr.inj hcode
  refine ⟨fun a => ⟨f a, hfmem a⟩, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have hq : f a = f b := congrArg
      (fun q : {q : SurfacePlaquette φ // q ∈ footprintPlaquettes φ V} => q.1) hab
    exact congrArg Subtype.val (hinj hq)
  · intro a ha
    exact (Classical.choose_spec (hchoose a ha)).2

/-- Every arrow occurrence counted by `Arr_φ(D†)` injects into a wall plaquette of
`P_φ(D)` (§3.1 [`sec:hmsos`]). -/
theorem hmsosFootprint_arrowContainment (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Finset Square) (_hDconn : SqStarConnected (D : Set Square)) :
    ∃ f : {a : Σ e : Square × Square, ℤ // a ∈ HorizontalEnergyOccurrences
        (t1SortingRelabel (tetris 0 H)) (nbhd1 (D : Set Square))
        (footprint_nbhd1_finite D)
        (hmsosFootprint_verticalEnds n Θ₁ Θ₂ M H hH hperiodic)} →
      {q : SurfacePlaquette (t1SortingRelabel (tetris 0 H)) //
        q ∈ footprintPlaquettes (t1SortingRelabel (tetris 0 H))
          (nbhd2 (D : Set Square))},
      Function.Injective f ∧
        ∀ a : Σ e : Square × Square, ℤ,
          ∀ ha : a ∈ HorizontalEnergyOccurrences
            (t1SortingRelabel (tetris 0 H)) (nbhd1 (D : Set Square))
            (footprint_nbhd1_finite D)
            (hmsosFootprint_verticalEnds n Θ₁ Θ₂ M H hH hperiodic),
          (f ⟨a, ha⟩).1.1.1 = (a.1.2.1, a.1.2.2, a.2) ∧
            (((f ⟨a, ha⟩).1.1.2 = 0 ∧
                a.1.1 = (a.1.2.1 + 1, a.1.2.2)) ∨
              ((f ⟨a, ha⟩).1.1.2 = 1 ∧
                a.1.1 = (a.1.2.1, a.1.2.2 + 1))) := by
  exact hmsosFootprint_arrowOccurrenceInjection n Θ₁ Θ₂ M H hH hperiodic D

/-- Counting the injected occurrences gives the cardinality bound
(§3.1 [`sec:hmsos`]). -/
theorem hmsosFootprint_arrowCardinality (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Finset Square) (hDconn : SqStarConnected (D : Set Square)) :
    arrowsOn (t1SortingRelabel (tetris 0 H)) (nbhd1 (D : Set Square))
        (by rw [← defectNeighborhood_coe D]; simp) ≤
      (footprintPlaquettes (t1SortingRelabel (tetris 0 H))
        (nbhd2 (D : Set Square))).ncard := by
  classical
  let φ := t1SortingRelabel (tetris 0 H)
  let U := nbhd1 (D : Set Square)
  let V := nbhd2 (D : Set Square)
  have hends : HasVerticalEnds φ := by
    have hprops := tetrisZero_hmsosImage_properties n Θ₁ Θ₂ M H hH hperiodic
    have hendsAll := t1SortingRelabel_hasFiberEnds (tetris 0 H)
      (hprops.2 0) (hprops.2 1) (hprops.2 2)
    intro x
    exact hendsAll 2 (x.1, x.2, 0)
  have hU : U.Finite := by
    change (nbhd1 (D : Set Square)).Finite
    rw [← defectNeighborhood_coe D]
    exact (defectNeighborhood D).finite_toSet
  let A := HorizontalEnergyOccurrences φ U hU hends
  have hAcard : A.card = arrowsOn φ U hU := by
    simp only [A, HorizontalEnergyOccurrences, Finset.card_sigma, arrowsOn, arrows]
    apply Finset.sum_congr rfl
    intro e he
    exact (Set.ncard_eq_toFinset_card _
      (arrowLevels_finite (hends e.1) (hends e.2))).symm
  have hP : (footprintPlaquettes φ V).Finite :=
    footprintPlaquettes_finite φ V (nbhd2_finite D) hends
  obtain ⟨f, hf⟩ := hmsosFootprint_arrowContainment
    n Θ₁ Θ₂ M H hH hperiodic D hDconn
  letI : Finite {q : SurfacePlaquette φ // q ∈ footprintPlaquettes φ V} := hP.to_subtype
  letI : Fintype {q : SurfacePlaquette φ // q ∈ footprintPlaquettes φ V} := Fintype.ofFinite _
  have hcard : Fintype.card A ≤
      Fintype.card {q : SurfacePlaquette φ // q ∈ footprintPlaquettes φ V} :=
    Fintype.card_le_of_injective f hf.1
  have hPcard : Fintype.card {q : SurfacePlaquette φ // q ∈ footprintPlaquettes φ V} =
      (footprintPlaquettes φ V).ncard := by
    simpa using (Set.fintypeCard_eq_ncard (footprintPlaquettes φ V))
  calc
    arrowsOn φ U hU = A.card := hAcard.symm
    _ = Fintype.card A := by simp [A]
    _ ≤ Fintype.card {q : SurfacePlaquette φ // q ∈ footprintPlaquettes φ V} := hcard
    _ = (footprintPlaquettes φ V).ncard := hPcard
/-- For a compatible finite family, at most twenty-five supports have a given reference
plaquette in their footprint (the proof of Lemma 3.2 [`lem:footprint-overlap`]). The assigned square is
the base square of that plaquette; the source's alternative endpoint assignment gives the same
radius-two block bound. -/
noncomputable def footprintOverlapFamily {k : ℕ} (φ : Cube → Bool)
    (D : Fin k → Finset Square) (q : SurfacePlaquette φ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i =>
    q ∈ footprintPlaquettes φ (nbhd2 (D i : Set Square))

/-- For a compatible finite family, at most twenty-five supports have a given reference
plaquette in their footprint (the proof of Lemma 3.2 [`lem:footprint-overlap`]). The assigned square is
the base square of that plaquette; the source's alternative endpoint assignment gives the same
radius-two block bound. -/
theorem footprintOverlap_blockCount {k : ℕ} (φ : Cube → Bool)
    (D : Fin k → Finset Square) (hsep : PairwiseSeparatedSupports D)
    (q : SurfacePlaquette φ) :
    (∀ i, q ∈ footprintPlaquettes φ (nbhd2 (D i : Set Square)) →
      ∃ x ∈ D i, x ∈ footprintSquareBlock (squareOfCube q.1.1)) ∧
    (footprintOverlapFamily φ D q).card ≤ 25 := by
  classical
  let A := footprintOverlapFamily φ D q
  let v := squareOfCube q.1.1
  have hitBlock (i : Fin k) (hi : i ∈ A) :
      ∃ x, x ∈ D i ∧ x ∈ footprintSquareBlock v := by
    obtain ⟨x, hx, hdist⟩ := mem_twoNeighborhood_exists_dist (D i) v
      (footprintPlaquette_base_mem_twoNeighborhood φ (D i) (Finset.mem_filter.mp hi).2)
    have hsup : max (Int.natAbs (v.1 - x.1)) (Int.natAbs (v.2 - x.2)) ≤ 2 := by
      simpa [sqStarDist_eq_supDist] using hdist
    have hx₁ : Int.natAbs (v.1 - x.1) ≤ 2 := le_trans (le_max_left _ _) hsup
    have hx₂ : Int.natAbs (v.2 - x.2) ≤ 2 := le_trans (le_max_right _ _) hsup
    have hs₁ : (v.1 - x.1) ^ 2 ≤ 4 := by
      have hNat : Int.natAbs (v.1 - x.1) ≤ Int.natAbs (2 : ℤ) := by simpa using hx₁
      have h := (Int.natAbs_le_iff_sq_le).mp hNat
      simpa using h
    have hs₂ : (v.2 - x.2) ^ 2 ≤ 4 := by
      have hNat : Int.natAbs (v.2 - x.2) ≤ Int.natAbs (2 : ℤ) := by simpa using hx₂
      have h := (Int.natAbs_le_iff_sq_le).mp hNat
      simpa using h
    refine ⟨x, hx, ?_⟩
    simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def]
    constructor <;> constructor <;> nlinarith
  let f : Fin k → Square := fun i =>
    if hi : i ∈ A then Classical.choose (hitBlock i hi) else (0, 0)
  have hf (i : Fin k) (hi : i ∈ A) : f i ∈ D i ∧ f i ∈ footprintSquareBlock v := by
    simpa [f, hi] using Classical.choose_spec (hitBlock i hi)
  have hcard : A.card ≤ (footprintSquareBlock v).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact (hf i hi).2
    · intro i hi j hj heq
      by_contra hne
      have h := hsep i j hne (f i) (hf i hi).1 (f j) (hf j hj).1
      exact h (Or.inl heq)
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hitBlock i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · simpa [A, footprintOverlapFamily, footprintSquareBlock_card] using hcard

/-!
## `lem:footprint-overlap#block-count` statement

The declared theorem `footprintOverlap_blockCount` is the source step in the proof of Lemma 3.2 [`lem:footprint-overlap`]. Its parameters `D : Fin k → Finset Square` and
`hsep : PairwiseSeparatedSupports D` express a finite compatible family, and `q` is the
reference plaquette. It returns (i) that every support whose footprint contains `q` meets the
radius-two block about the assigned base square `squareOfCube q.1.1`, and (ii) that at most 25
members of the family have `q` in their footprint. `footprintSquareBlock_card` proves that
this block has exactly 25 squares. The injection argument uses `hsep` to show that two
distinct supports cannot select the same square in this block.
-/

/-- A step within this particular reference footprint. -/
abbrev FootprintPatchStep (φ : Cube → Bool) (S : Set Square) :=
  PlaquettePatchStep (footprintPlaquettes φ S)

/-- Plaquette-edge connectedness of the reference footprint patch. -/
abbrev FootprintPlaquettesConnected (φ : Cube → Bool) (S : Set Square) :=
  PlaquettePatchConnected (footprintPlaquettes φ S)

/-- The dot-and-wall patch and its diagonal projection to lozenges. -/
structure ReferenceFootprint (φ : Cube → Bool) (D : Finset Square) where
  plaquettes : Set (SurfacePlaquette φ)
  plaquettes_eq : plaquettes = footprintPlaquettes φ (nbhd2 (D : Set Square))
  pattern : Set (HexVertex × HexVertex)
  pattern_eq : pattern = footprintTileSet φ (nbhd2 (D : Set Square))
  patternIsTiling : ∃ T : LozengePattern, T.1 = pattern
  patternCardinality : pattern.ncard = plaquettes.ncard
  projectedRegion : Set DiagonalPoint
  projectedRegion_eq : projectedRegion = coveredRegion pattern
  connected : FootprintPlaquettesConnected φ (nbhd2 (D : Set Square))

noncomputable def footprintPattern (φ : Cube → Bool) (hmono : Monotone3 φ)
    (hends : ∀ i : Fin 3, HasFiberEnds i φ) (S : Set Square) :
    LozengePattern := by
  classical
  let T := footprintTileSet φ S
  have hmatching := monotoneSurface_isPerfectMatching φ hmono hends
  have hsubset : T ⊆ surfacePlaquetteImage φ := by
    rintro e ⟨q, hq, rfl⟩
    exact ⟨q, rfl⟩
  refine ⟨T, ?_⟩
  constructor
  · rintro e ⟨q, hq, rfl⟩
    exact plaquetteEdge_adj q.1.1 q.1.2
  · intro e he f hf hshare
    have he' : e ∈ surfacePlaquetteImage φ := hsubset he
    have hf' : f ∈ surfacePlaquetteImage φ := hsubset hf
    have hEqAt (v : HexVertex) (hev : v = e.1 ∨ v = e.2)
        (hfv : v = f.1 ∨ v = f.2) : e = f := by
      obtain ⟨g, hg, huniq⟩ := hmatching.2.2 v
      exact (huniq e ⟨he', hev⟩).trans (huniq f ⟨hf', hfv⟩).symm
    rcases hshare with h₁ | h₂ | h₃ | h₄
    · exact hEqAt e.1 (Or.inl rfl) (Or.inl h₁)
    · exact hEqAt e.1 (Or.inl rfl) (Or.inr h₂)
    · exact hEqAt e.2 (Or.inr rfl) (Or.inl h₃)
    · exact hEqAt e.2 (Or.inr rfl) (Or.inr h₄)

/-- Under the monotone-surface matching property, diagonal projection preserves the number of
plaquettes in a finite footprint, so the pattern has one lozenge per plaquette
(Definition 3.1 [`def:footprint`]). -/
theorem footprintPattern_cardinality (φ : Cube → Bool) (hmono : Monotone3 φ)
    (hends : ∀ i : Fin 3, HasFiberEnds i φ) (S : Set Square) :
    (footprintPattern φ hmono hends S).1.ncard = (footprintPlaquettes φ S).ncard := by
  have hinj : Set.InjOn (surfacePlaquetteEdge φ) (footprintPlaquettes φ S) := by
    intro q hq r hr heq
    exact (monotoneSurface_isPerfectMatching φ hmono hends).1 heq
  change (surfacePlaquetteEdge φ '' footprintPlaquettes φ S).ncard = _
  exact hinj.ncard_image

/-- Original one-step support incompatibility: two polymer supports overlap or are square-`*`
adjacent (Definition 3.1 [`def:footprint`]). -/
def footprintIncompatible (D E : Finset Square) : Prop :=
  ∃ x ∈ D, ∃ y ∈ E, x = y ∨ SqStarAdj x y

/-- A defect support is bad when its reference footprint has at least `B` plaquettes per
support square; good means the negation. The `encard` formulation agrees with cardinality on
the finite periodic footprints and remains meaningful on the full carrier
(§3.1.2 [`sec:fattening`]). -/
def IsBadFootprintSupport (φ : Cube → Bool) (B : {b : ℕ // 1 ≤ b})
    (D : Finset Square) : Prop :=
  ((B.1 * D.card : ℕ) : ENNReal) ≤
    (footprintPlaquettes φ (nbhd2 (D : Set Square))).encard

/-- A support is good exactly when it is not bad (§3.1.2 [`sec:fattening`]). -/
def IsGoodFootprintSupport (φ : Cube → Bool) (B : {b : ℕ // 1 ≤ b})
    (D : Finset Square) : Prop :=
  ¬ IsBadFootprintSupport φ B D

/-- The good/bad split is exactly the threshold comparison in
§3.1.2 [`sec:fattening`]. -/
theorem isGoodFootprintSupport_iff (φ : Cube → Bool) (B : {b : ℕ // 1 ≤ b})
    (D : Finset Square) :
    IsGoodFootprintSupport φ B D ↔
      (footprintPlaquettes φ (nbhd2 (D : Set Square))).encard <
        ((B.1 * D.card : ℕ) : ENNReal) := by
  simp [IsGoodFootprintSupport, IsBadFootprintSupport, not_le]

/-- The additional HMSOS constraints after relabeling are coordinatewise inclusion between
columns in the two directions transverse to the sorting direction.  In the canonical
coordinates the sorting direction is `2`, so the two local constraints are antitonicity in
directions `0` and `1` (§3.1 [`sec:hmsos`]). -/
def HMSOSLocalMonotonicity (σ : Cube → Bool) : Prop :=
  AntitoneIn 0 σ ∧ AntitoneIn 1 σ

/-- The one-step preimages retained by the HMSOS local monotonicity constraints. -/
def HMSOSOneStepPreimages (h : Square → ℤ) (D : Finset Square) (E : ℕ) : Set (Cube → Bool) :=
  {σ | σ ∈ OneStepPreimages h D E ∧ HMSOSLocalMonotonicity σ}

private theorem sosSpin_antitone_of_monotone3 (h : Square → ℤ)
    (hmono : Monotone3 (sosSpin h)) (i : Fin 3) : AntitoneIn i (sosSpin h) := by
  intro c
  change sosSpin h (stepCube c i) ≤ sosSpin h c
  cases hnext : sosSpin h (stepCube c i) with
  | false => simp
  | true =>
      have hprev := hmono (stepCube c i) i hnext
      have hcoord : stepCube c i - TiltedIsing.unitVec i = c := by
        fin_cases i <;>
          simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] <;> ext <;> simp
      rw [hcoord] at hprev
      simp [hnext, hprev]

/-- Restricting the one-step enumeration to the HMSOS local constraints cannot increase its
count (§3.1 [`sec:hmsos`]). -/
theorem hmsosOneStepPreimageCount_le (h : Square → ℤ) (D : Finset Square) (E : ℕ) :
    (HMSOSOneStepPreimages h D E).ncard ≤ oneStepPreimageCount h D E := by
  apply Set.ncard_le_ncard
  · intro σ hσ
    exact hσ.1
  · exact oneStepPreimages_finite h D E

/-- HMSOS-restricted polymer factorization and the corresponding count decrease. The finite
family clause states that coordinatewise inclusion constraints in the two non-sorting
directions are preserved by independent insertion and recovered by restriction to each
support. The excess remains additive by plane polymer factorization. The final clause is the
source's removal-only comparison with the unrestricted one-step enumeration
(§3.1 [`sec:hmsos`]). -/
theorem hmsosLocalRestriction {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D)
    (hmono : Monotone3 (sosSpin h)) :
    (∀ (I : Fin k → Cube → Bool),
      (hI : ∀ i, IsPlaneModification (I i) h (D i) ∧ HMSOSLocalMonotonicity (I i)) →
      IsAdmissiblePreimage (combinePatches h D I) h ∧
        PlaneDiffSupport (combinePatches h D I) h = ⋃ i, (D i : Set Square) ∧
        HMSOSLocalMonotonicity (combinePatches h D I) ∧
      ∀ (S : Set Square) (hS : S.Finite),
        (interfaceEnergyOn (combinePatches h D I) S hS
          ((polymerFactorization_plane_insertion h D I hconnected hsep
            (fun i => (hI i).1)).1.1.1) : ℤ) -
          interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
        ∑ i, ((interfaceEnergyOn (I i) S hS
            ((hI i).1).1.1.1 : ℤ) -
          interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h))) ∧
    (∀ (σ : Cube → Bool), IsAdmissiblePreimage σ h →
      PlaneDiffSupport σ h = ⋃ i, (D i : Set Square) → HMSOSLocalMonotonicity σ →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsPlaneModification (I i) h (D i) ∧ HMSOSLocalMonotonicity (I i)) ∧
          combinePatches h D I = σ) ∧
    ∀ D' : Finset Square, ∀ E : ℕ,
      (HMSOSOneStepPreimages h D' E).ncard ≤ oneStepPreimageCount h D' E := by
  classical
  have hbase : HMSOSLocalMonotonicity (sosSpin h) :=
    ⟨sosSpin_antitone_of_monotone3 h hmono 0,
      sosSpin_antitone_of_monotone3 h hmono 1⟩
  have hfactor := polymerFactorization_plane h D hconnected hsep
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    have hmods : ∀ i, IsPlaneModification (I i) h (D i) := fun i => (hI i).1
    have hplain := hfactor.1 I hmods
    have hmono₀ := polymerFactorization_plane_antitone_insertion h D I hsep hmods 0
      hbase.1 (fun i => (hI i).2.1)
    have hmono₁ := polymerFactorization_plane_antitone_insertion h D I hsep hmods 1
      hbase.2 (fun i => (hI i).2.2)
    refine ⟨hplain.1.1, hplain.1.2, ⟨hmono₀, hmono₁⟩, ?_⟩
    intro S hS
    exact hplain.2 S hS
  · intro σ hσ hsupport hmono
    obtain ⟨I, hI, hIunique⟩ := hfactor.2 σ hσ hsupport
    refine ⟨I, ?_, ?_⟩
    · refine ⟨?_, hI.2⟩
      intro i
      have hrestrict := isolatePatch_combinePatches h D I hsep
        (fun j => (hI.1 j)) i
      rw [hI.2] at hrestrict
      have hloc₀ := polymerFactorization_plane_antitone_deletion h D σ hsep hsupport 0
        hbase.1 hmono.1 i
      have hloc₁ := polymerFactorization_plane_antitone_deletion h D σ hsep hsupport 1
        hbase.2 hmono.2 i
      have hlocI₀ : AntitoneIn 0 (I i) := by rw [← hrestrict]; exact hloc₀
      have hlocI₁ : AntitoneIn 1 (I i) := by rw [← hrestrict]; exact hloc₁
      exact ⟨hI.1 i, ⟨hlocI₀, hlocI₁⟩⟩
    · intro J hJ
      apply hIunique J
      exact ⟨fun i => (hJ.1 i).1, hJ.2⟩
  · intro D' E
    exact hmsosOneStepPreimageCount_le h D' E

/-!
## §3.1.2 [`sec:fattening`] statement

`IsBadFootprintSupport` and `IsGoodFootprintSupport` define the two classes for each reference
surface `φ`, finite sorting-plane support `D`, and threshold `B : {b : ℕ // 1 ≤ b}`. The bad
condition is `B * |D| ≤ |Pφ(D)|`, represented by the `encard` comparison of the footprint's
plaquette set with the natural-number product. The good condition is its negation; the theorem
`isGoodFootprintSupport_iff` records the equivalent strict reverse inequality.

The source's fixed reference is `φ`, its support is `D`, and its hypothesis `B ≥ 1` is the
subtype condition on `B`. The count is expressed with extended cardinality so the predicate is
defined on its full carrier without needing a separate finiteness premise.
-/

end TiltedIsing.Impl.Lozenge

end

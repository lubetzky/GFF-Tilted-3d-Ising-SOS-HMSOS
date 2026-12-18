-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusSurface

/-!
# Plane matchings, heights, and hexagon flips

-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- A complete perfect matching of the plane honeycomb, represented on the triangle carrier by taking the period subgroup to be bottom. -/
abbrev PlaneHoneycombMatching := PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)

/-- The absolute height after a fixed additive alignment. -/
@[expose] def shiftedMatchingHeight (M : PlaneHoneycombMatching) (c : ℤ)
    (p : HexCoord) : ℤ := matchingHeight M p + c

/-- The black-to-white coordinate bijection encoded by a complete plane matching. -/
noncomputable def planeMatchingEquiv (M : PlaneHoneycombMatching) : HexCoord ≃ HexCoord where
  toFun p := (M.mate (blackVertex p)).1
  invFun q := (M.mate (whiteVertex q)).1
  left_inv p := by
    have h := M.involutive (blackVertex p)
    have hcolor : (M.mate (blackVertex p)).2 = false := by
      rcases (honeycomb_adj_black_iff p (M.mate (blackVertex p))).mp
        (M.adjacent (blackVertex p)) with ⟨i, hi⟩
      rw [hi]
      rfl
    have hwhite : M.mate (blackVertex p) = whiteVertex (M.mate (blackVertex p)).1 := by
      exact Prod.ext rfl hcolor
    rw [hwhite] at h
    exact congrArg Prod.fst h
  right_inv q := by
    have h := M.involutive (whiteVertex q)
    have hcolor : (M.mate (whiteVertex q)).2 = true := by
      rcases (honeycomb_adj_white_iff q (M.mate (whiteVertex q))).mp
        (M.adjacent (whiteVertex q)) with ⟨i, hi⟩
      rw [hi]
      rfl
    have hblack : M.mate (whiteVertex q) = blackVertex (M.mate (whiteVertex q)).1 := by
      exact Prod.ext rfl hcolor
    rw [hblack] at h
    exact congrArg Prod.fst h

/-- The two height increments at a black triangle determine its selected orientation. -/
theorem planeMatching_orientation_eq_of_height_steps
    (M N : PlaneHoneycombMatching)
    (he : ∀ p, matchingEastStep M p = matchingEastStep N p)
    (hd : ∀ p,
      matchingHeight M (p+(1,1)) - matchingHeight M p =
        matchingHeight N (p+(1,1)) - matchingHeight N p)
    (p : HexCoord) : M.val (blackVertex p) = N.val (blackVertex p) := by
  have he0 := he p
  have hd0 := hd p
  rw [matchingHeight_diagonal M p, matchingHeight_diagonal N p] at hd0
  have hzero : (M.val (blackVertex p) = 0) ↔ (N.val (blackVertex p) = 0) := by
    constructor
    · intro hm
      by_contra hn
      simp [matchingEastStep, hm, hn] at he0
    · intro hn
      by_contra hm
      simp [matchingEastStep, hm, hn] at he0
  have htwo : (M.val (blackVertex p) = 2) ↔ (N.val (blackVertex p) = 2) := by
    constructor
    · intro hm
      by_contra hn
      simp [hm, hn] at hd0
    · intro hn
      by_contra hm
      simp [hm, hn] at hd0
  apply Fin.ext
  omega

/-- Complete plane matchings are determined by their two integrated height
increments. The east increment detects orientation zero; the diagonal increment
distinguishes orientations one and two. -/
theorem planeMatching_ext_of_height_steps (M N : PlaneHoneycombMatching)
    (he : ∀ p, matchingEastStep M p = matchingEastStep N p)
    (hd : ∀ p,
      matchingHeight M (p+(1,1)) - matchingHeight M p =
        matchingHeight N (p+(1,1)) - matchingHeight N p) : M = N := by
  apply Subtype.ext
  funext v
  cases v with
  | mk p c =>
    cases c
    · let q := M.mate (whiteVertex p)
      have hqcolor : q.2 = true := by
        rcases (honeycomb_adj_white_iff p q).mp (M.adjacent (whiteVertex p)) with ⟨i, hi⟩
        rw [hi]
        rfl
      have hq : q = blackVertex q.1 := Prod.ext rfl hqcolor
      have hblack := planeMatching_orientation_eq_of_height_steps M N he hd q.1
      have hmateBlack : M.mate q = N.mate q := by
        change lozengeNeighbor q (M.val q) = lozengeNeighbor q (N.val q)
        rw [hq, hblack]
      have hMback := M.involutive (whiteVertex p)
      have hMmate : M.mate q = whiteVertex p := by simpa [q] using hMback
      have hmate := congrArg N.mate hmateBlack
      rw [hMmate, N.involutive q] at hmate
      have hq' : N.mate (whiteVertex p) = q := hmate
      have hMv : M.val (whiteVertex p) = M.val q := (M.property.2 (whiteVertex p)).symm
      have hNv : N.val (whiteVertex p) = N.val q := by
        have h := N.property.2 (whiteVertex p)
        change N.val (N.mate (whiteVertex p)) = N.val (whiteVertex p) at h
        rw [hq'] at h
        exact h.symm
      change M.val (whiteVertex p) = N.val (whiteVertex p)
      rw [hMv, hNv]
      rw [← hq] at hblack
      exact hblack
    · exact planeMatching_orientation_eq_of_height_steps M N he hd p

/-- The selected edge orientation is recoverable from the mate map. -/
theorem PlaneHoneycombMatching.orientation_eq_edgeOrientation
    (M : PlaneHoneycombMatching) (v : HexVertex) :
    M.val v = edgeOrientation v (M.mate v) := by
  rcases v with ⟨p, c⟩
  cases c
  · change M.val (whiteVertex p) =
      edgeOrientation (whiteVertex p)
        (blackVertex (honeycombWhiteNeighborCoord p (M.val (whiteVertex p))))
    exact (edgeOrientation_whiteNeighbor p _).symm
  · change M.val (blackVertex p) =
      edgeOrientation (blackVertex p)
        (whiteVertex (honeycombNeighborCoord p (M.val (blackVertex p))))
    exact (edgeOrientation_blackNeighbor p _).symm

/-- Equal mate maps give equal orientation labels. -/
theorem planeMatching_orientation_eq_of_mate_eq (M N : PlaneHoneycombMatching)
    {v : HexVertex} (h : M.mate v = N.mate v) : M.val v = N.val v := by
  rw [M.orientation_eq_edgeOrientation, N.orientation_eq_edgeOrientation, h]

/-- Finite disagreement of complete plane matchings gives finite disagreement of both
integrated height cochains. -/
theorem planeMatching_stepDisagreement_finite (M N : PlaneHoneycombMatching)
    (hfinite : {v : HexVertex | M.mate v ≠ N.mate v}.Finite) :
    {p : HexCoord | matchingEastStep M p ≠ matchingEastStep N p ∨
      matchingNorthStep M p ≠ matchingNorthStep N p}.Finite := by
  classical
  let D : Set HexVertex := {v | M.mate v ≠ N.mate v}
  let S : Set HexCoord := (fun v : HexVertex => v.1) '' D
  have hS : S.Finite := hfinite.image (fun v : HexVertex => v.1)
  apply hS.subset
  intro p hp
  change p ∈ S
  by_cases he : matchingEastStep M p ≠ matchingEastStep N p
  · have hmate : M.mate (blackVertex p) ≠ N.mate (blackVertex p) := by
      intro hm
      have hval := planeMatching_orientation_eq_of_mate_eq M N hm
      simp [matchingEastStep, hval] at he
    exact ⟨blackVertex p, hmate, rfl⟩
  · by_cases hn : matchingNorthStep M p ≠ matchingNorthStep N p
    · have hmate : M.mate (whiteVertex p) ≠ N.mate (whiteVertex p) := by
        intro hm
        have hval := planeMatching_orientation_eq_of_mate_eq M N hm
        simp [matchingNorthStep, hval] at hn
      exact ⟨whiteVertex p, hmate, rfl⟩
    · rcases hp with he' | hn'
      · exact False.elim (he he')
      · exact False.elim (hn hn')

/-- If the two height cochains differ only on a finite set, their integrated heights
agree up to a constant off a finite coordinate rectangle. -/
theorem matchingHeight_eq_const_off_finite_of_stepDisagreement
    (M N : PlaneHoneycombMatching)
    (hfinite : {p : HexCoord | matchingEastStep M p ≠ matchingEastStep N p ∨
      matchingNorthStep M p ≠ matchingNorthStep N p}.Finite) :
    ∃ c : ℤ, {p : HexCoord | matchingHeight M p - matchingHeight N p - c ≠ 0}.Finite := by
  classical
  let T : Set ℤ := (fun p : HexCoord => |p.1|) ''
      {p : HexCoord | matchingEastStep M p ≠ matchingEastStep N p ∨
        matchingNorthStep M p ≠ matchingNorthStep N p} ∪
      (fun p : HexCoord => |p.2|) ''
      {p : HexCoord | matchingEastStep M p ≠ matchingEastStep N p ∨
        matchingNorthStep M p ≠ matchingNorthStep N p}
  have hT : T.Finite :=
    (hfinite.image (fun p : HexCoord => |p.1|)).union
      (hfinite.image (fun p : HexCoord => |p.2|))
  obtain ⟨b, hb⟩ := hT.bddAbove
  let B : ℤ := max b 0
  have hB : 0 ≤ B := le_max_right b 0
  have hbound (p : HexCoord) (hp : p ∈
      {p : HexCoord | matchingEastStep M p ≠ matchingEastStep N p ∨
        matchingNorthStep M p ≠ matchingNorthStep N p}) :
      |p.1| ≤ B ∧ |p.2| ≤ B := by
    constructor
    · have hmem : |p.1| ∈ T := by
        exact Or.inl ⟨p, hp, rfl⟩
      exact (hb hmem).trans (le_max_left b 0)
    · have hmem : |p.2| ∈ T := by
        exact Or.inr ⟨p, hp, rfl⟩
      exact (hb hmem).trans (le_max_left b 0)
  have hnot (p : HexCoord) (hout : B < |p.1| ∨ B < |p.2|) :
      p ∉ {p : HexCoord | matchingEastStep M p ≠ matchingEastStep N p ∨
        matchingNorthStep M p ≠ matchingNorthStep N p} := by
    intro hp
    have hbnd := hbound p hp
    rcases hout with hx | hy <;> omega
  have he (p : HexCoord) (hout : B < |p.1| ∨ B < |p.2|) :
      matchingEastStep M p = matchingEastStep N p := by
    by_contra h
    exact hnot p hout (Or.inl h)
  have hn (p : HexCoord) (hout : B < |p.1| ∨ B < |p.2|) :
      matchingNorthStep M p = matchingNorthStep N p := by
    by_contra h
    exact hnot p hout (Or.inr h)
  let d : HexCoord → ℤ := fun p => matchingHeight M p - matchingHeight N p
  have hVert (x : ℤ) (hx : B < |x|) (y : ℤ) :
      d (x,y) = d (x,0) := by
    let f : ℤ → ℤ := fun y => d (x,y) - d (x,0)
    have hzero : f 0 = 0 := by simp [f]
    have hstep : ∀ y, f (y+1) = f y := by
      intro y
      have hm := matchingHeight_north M (x,y)
      have hn' := matchingHeight_north N (x,y)
      have hs := hn (x,y) (Or.inl hx)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at hm hn'
      dsimp [f, d]
      rw [hm, hn', hs]
      ring
    have hz := int_eq_zero_of_step f hzero hstep y
    dsimp [f] at hz
    omega
  have hHoriz (y : ℤ) (hy : B < |y|) (x : ℤ) :
      d (x,y) = d (0,y) := by
    let f : ℤ → ℤ := fun x => d (x,y) - d (0,y)
    have hzero : f 0 = 0 := by simp [f]
    have hstep : ∀ x, f (x+1) = f x := by
      intro x
      have hm := matchingHeight_east M (x,y)
      have hn' := matchingHeight_east N (x,y)
      have hs := he (x,y) (Or.inr hy)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at hm hn'
      dsimp [f, d]
      rw [hm, hn', hs]
      ring
    have hz := int_eq_zero_of_step f hzero hstep x
    dsimp [f] at hz
    omega
  let c : ℤ := d (B+1,B+1)
  have hBplus : B < |B+1| := by
    rw [abs_of_nonneg (by omega : 0 ≤ B+1)]
    omega
  have hconst (p : HexCoord) (hout : B < |p.1| ∨ B < |p.2|) : d p = c := by
    by_cases hx : B < |p.1|
    · change d (p.1,p.2) = d (B+1,B+1)
      have h₁ : d (p.1,p.2) = d (p.1,B+1) :=
        (hVert p.1 hx p.2).trans (hVert p.1 hx (B+1)).symm
      have h₂ : d (p.1,B+1) = d (B+1,B+1) :=
        (hHoriz (B+1) hBplus p.1).trans (hHoriz (B+1) hBplus (B+1)).symm
      exact h₁.trans h₂
    · have hy : B < |p.2| := by rcases hout with h | h <;> omega
      change d (p.1,p.2) = d (B+1,B+1)
      have h₁ : d (p.1,p.2) = d (B+1,p.2) :=
        (hHoriz p.2 hy p.1).trans (hHoriz p.2 hy (B+1)).symm
      have h₂ : d (B+1,p.2) = d (B+1,B+1) :=
        (hVert (B+1) hBplus p.2).trans (hVert (B+1) hBplus (B+1)).symm
      exact h₁.trans h₂
  refine ⟨c, ?_⟩
  have hbox : {p : HexCoord | -B ≤ p.1 ∧ p.1 ≤ B ∧ -B ≤ p.2 ∧ p.2 ≤ B}.Finite := by
    have hx : (Set.Icc (-B) B : Set ℤ).Finite := Set.finite_Icc _ _
    have hy : (Set.Icc (-B) B : Set ℤ).Finite := Set.finite_Icc _ _
    have hp := hx.prod hy
    have hEq : {p : HexCoord | -B ≤ p.1 ∧ p.1 ≤ B ∧ -B ≤ p.2 ∧ p.2 ≤ B} =
        Set.Icc (-B) B ×ˢ Set.Icc (-B) B := by
      ext p
      rcases p with ⟨x,y⟩
      simp [Set.mem_prod, Set.mem_Icc]
      omega
    rw [hEq]
    exact hp
  apply hbox.subset
  intro p hp
  by_contra hout
  have hout' : B < |p.1| ∨ B < |p.2| := by
    rcases p with ⟨x,y⟩
    simp only [Set.mem_setOf_eq, not_and_or, not_le] at hout
    rcases hout with hx | hx | hy | hy
    · left
      rw [abs_of_nonpos (by omega : x ≤ 0)]
      omega
    · left
      rw [abs_of_nonneg (by omega : 0 ≤ x)]
      omega
    · right
      rw [abs_of_nonpos (by omega : y ≤ 0)]
      omega
    · right
      rw [abs_of_nonneg (by omega : 0 ≤ y)]
      omega
  have hval := hconst p hout'
  apply hp
  dsimp [d] at hval
  omega

/-- The aligned-height conclusion for finitely differing complete plane matchings. -/
theorem matchingHeight_eq_const_off_finite_of_planeDisagreement
    (M N : PlaneHoneycombMatching)
    (hfinite : {v : HexVertex | M.mate v ≠ N.mate v}.Finite) :
    ∃ c : ℤ, {p : HexCoord | matchingHeight M p - matchingHeight N p - c ≠ 0}.Finite := by
  exact matchingHeight_eq_const_off_finite_of_stepDisagreement M N
    (planeMatching_stepDisagreement_finite M N hfinite)

/-- The coordinate down-set under an aligned plane height. -/
@[expose] def matchingHeightDownSet (H : HexCoord → ℤ) : Set (ℤ × ℤ × ℤ) :=
  {c | c.2.2 ≤ H (diagProj c)}

/-- A set of cubes closed under lowering any one coordinate. -/
def CubeDownClosed (I : Set (ℤ × ℤ × ℤ)) : Prop :=
  ∀ c ∈ I, ∀ i : Fin 3, c - TiltedIsing.unitVec i ∈ I

/-- The cube subgraph below a matching height is a down-set. Its three coordinate
inequalities are exactly the east, north, and diagonal slope bounds of the height. -/
theorem matchingHeightDownSet_cubeDownClosed (M : PlaneHoneycombMatching) (c : ℤ) :
    CubeDownClosed (matchingHeightDownSet (shiftedMatchingHeight M c)) := by
  intro cube hc i
  rcases cube with ⟨x,⟨y,k⟩⟩
  fin_cases i
  · simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec] at hc ⊢
    have hstep : matchingEastStep M (x-1-k,y-k) ≤ 0 := by
      unfold matchingEastStep
      split_ifs <;> norm_num
    have hinc := matchingHeight_east M (x-1-k,y-k)
    have hcoord : (x-1-k,y-k)+(1,0) = (x-k,y-k) := by
      ext <;> simp <;> ring
    rw [hcoord] at hinc
    omega
  · simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec] at hc ⊢
    have hstep : matchingNorthStep M (x-k,y-1-k) ≤ 0 := by
      unfold matchingNorthStep
      split_ifs <;> norm_num
    have hinc := matchingHeight_north M (x-k,y-1-k)
    have hcoord : (x-k,y-1-k)+(0,1) = (x-k,y-k) := by
      ext <;> simp <;> ring
    rw [hcoord] at hinc
    omega
  · simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec] at hc ⊢
    have hdiag := matchingHeight_diagonal M (x-k,y-k)
    have hcoord : (x-k,y-k)+(1,1) = (x-(k-1),y-(k-1)) := by
      ext <;> simp <;> ring
    rw [hcoord] at hdiag
    split_ifs at hdiag <;> omega

/-- A cube is determined by its diagonal projection and its third coordinate. -/
theorem cube_eq_from_diagProj (cube : ℤ × ℤ × ℤ) :
    cube = ((diagProj cube).1 + cube.2.2,
      (diagProj cube).2 + cube.2.2, cube.2.2) := by
  rcases cube with ⟨x,⟨y,k⟩⟩
  simp [diagProj]

/-- If two integer height functions differ at finitely many sites, their cube
down-sets have finite one-sided difference. -/
theorem matchingHeightDownSet_sdiff_finite_of_heightDiff_finite
    (H K : HexCoord → ℤ)
    (hfinite : {p : HexCoord | H p ≠ K p}.Finite) :
    (matchingHeightDownSet H \ matchingHeightDownSet K).Finite := by
  classical
  let S : Set HexCoord := {p | H p ≠ K p}
  let U : Set (ℤ × ℤ × ℤ) := ⋃ p ∈ S,
    (fun k : ℤ => (p.1+k, p.2+k, k)) '' Set.Icc (min (H p) (K p)) (max (H p) (K p))
  have hU : U.Finite := by
    apply hfinite.biUnion
    intro p hp
    exact (Set.finite_Icc (min (H p) (K p)) (max (H p) (K p))).image
      (fun k => (p.1+k, p.2+k, k))
  apply hU.subset
  intro cube hc
  rcases (Set.mem_sdiff cube).mp hc with ⟨hI, hnotJ⟩
  let p := diagProj cube
  let k := cube.2.2
  change k ≤ H p at hI
  change ¬ k ≤ K p at hnotJ
  have hpS : p ∈ S := by
    by_contra hp
    have hp' : H p = K p := by simpa [S] using hp
    omega
  have hk : min (H p) (K p) ≤ k ∧ k ≤ max (H p) (K p) := by omega
  have hrepr := cube_eq_from_diagProj cube
  change cube ∈ U
  exact Set.mem_iUnion.mpr ⟨p,
    Set.mem_iUnion.mpr ⟨hpS, ⟨k, hk, hrepr.symm⟩⟩⟩

/-- A maximal cube in a matching-height down-set exposes the alternating pattern
for removing that cube by a hexagon flip. -/
theorem planeMatching_maximalCube_orientationPattern (M : PlaneHoneycombMatching)
    (c : ℤ) (cube : ℤ × ℤ × ℤ)
    (hcube : cube ∈ matchingHeightDownSet (shiftedMatchingHeight M c))
    (hmax : ∀ i : Fin 3,
      cube + TiltedIsing.unitVec i ∉ matchingHeightDownSet (shiftedMatchingHeight M c)) :
    M.val (blackVertex (diagProj cube)) = 0 ∧
      M.val (blackVertex (diagProj cube-(1,0))) = 1 ∧
      M.val (blackVertex (diagProj cube-(1,1))) = 2 := by
  rcases cube with ⟨x,⟨y,k⟩⟩
  let p : HexCoord := (x-k,y-k)
  have hcube' : k ≤ matchingHeight M p + c := by
    simpa [p, matchingHeightDownSet, shiftedMatchingHeight, diagProj] using hcube
  have hmax₀ : ¬ k ≤ matchingHeight M (p+(1,0)) + c := by
    have h := hmax 0
    simp [p, matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec] at h
    have hcoord : (x+1-k,y-k) = p+(1,0) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    omega
  have hmax₁ : ¬ k ≤ matchingHeight M (p+(0,1)) + c := by
    have h := hmax 1
    simp [p, matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec] at h
    have hcoord : (x-k,y+1-k) = p+(0,1) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    omega
  have hmax₂ : ¬ k+1 ≤ matchingHeight M (p-(1,1)) + c := by
    have h := hmax 2
    simp [p, matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec] at h
    have hcoord : (x-(k+1),y-(k+1)) = p-(1,1) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    omega
  have heast := matchingHeight_east M p
  have heastBounds : -1 ≤ matchingEastStep M p ∧ matchingEastStep M p ≤ 0 := by
    unfold matchingEastStep
    split_ifs <;> norm_num
  have hheight : matchingHeight M p + c = k := by
    omega
  have heastValue : matchingEastStep M p = -1 := by
    omega
  have hzero : M.val (blackVertex p) = 0 := by
    by_contra hv
    simp [matchingEastStep, hv] at heastValue
  have hnorth := matchingHeight_north M p
  have hnorthBounds : -1 ≤ matchingNorthStep M p ∧ matchingNorthStep M p ≤ 0 := by
    unfold matchingNorthStep
    split_ifs <;> norm_num
  have hnorthValue : matchingNorthStep M p = -1 := by
    omega
  have hwhite : M.val (whiteVertex p) = 1 := by
    by_contra hv
    simp [matchingNorthStep, hv] at hnorthValue
  have hone : M.val (blackVertex (p-(1,0))) = 1 := by
    have h := (M.choice_neighbor_iff (whiteVertex p) 1).mpr hwhite
    simpa [lozengeNeighbor, honeycombWhiteNeighborCoord, blackVertex, whiteVertex] using h
  have hdiag := matchingHeight_diagonal M (p-(1,1))
  have hcoordDiag : (p-(1,1))+(1,1) = p := by ext <;> simp <;> ring
  rw [hcoordDiag] at hdiag
  have htwo : M.val (blackVertex (p-(1,1))) = 2 := by
    by_contra hne
    have hne' : M.val (blackVertex (p-(1,1))) ≠ 2 := by
      intro h
      exact hne h
    rw [if_neg hne'] at hdiag
    omega
  exact ⟨hzero, hone, htwo⟩

/-- The rank used to select a maximal excess cube. Every upward coordinate step
increases the rank by one. -/
def cubeRank (c : ℤ × ℤ × ℤ) : ℤ := c.1 + c.2.1 + c.2.2

theorem cubeRank_unitVec (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    cubeRank (c + TiltedIsing.unitVec i) = cubeRank c + 1 := by
  fin_cases i <;> simp [cubeRank, TiltedIsing.unitVec] <;> omega

/-- In a finite difference of two down-sets, some cube is maximal in the first
down-set itself. A strict upper neighbour cannot lie in the other down-set by
down-closure, and cannot remain in the finite difference by maximal rank. -/
theorem exists_maximal_cube_of_finite_downSetDifference
    {I J : Set (ℤ × ℤ × ℤ)} (hJ : CubeDownClosed J)
    (hfinite : (I \ J).Finite) (hne : (I \ J).Nonempty) :
    ∃ c ∈ I \ J, ∀ i : Fin 3, c + TiltedIsing.unitVec i ∉ I := by
  classical
  obtain ⟨c, hc, hmax⟩ := hfinite.toFinset.exists_max_image cubeRank
    (hfinite.toFinset_nonempty.mpr hne)
  refine ⟨c, hfinite.mem_toFinset.mp hc, ?_⟩
  intro i hupper
  have hcJ : c ∉ J := (Set.mem_sdiff c).mp (hfinite.mem_toFinset.mp hc) |>.2
  have hupperJ : c + TiltedIsing.unitVec i ∉ J := by
    intro hmem
    have : c ∈ J := by simpa using hJ _ hmem i
    exact hcJ this
  have hmem : c + TiltedIsing.unitVec i ∈ hfinite.toFinset :=
    hfinite.mem_toFinset.mpr ⟨hupper, hupperJ⟩
  have hle := hmax _ hmem
  have hrank := cubeRank_unitVec c i
  omega

/-- A minimal cube in the opposite finite down-set difference can be added while
preserving the first down-set condition: every immediate predecessor is already in it. -/
theorem exists_minimal_missing_cube_of_finite_downSetDifference
    {I J : Set (ℤ × ℤ × ℤ)} (hJ : CubeDownClosed J)
    (hfinite : (J \ I).Finite) (hne : (J \ I).Nonempty) :
    ∃ c ∈ J \ I, ∀ i : Fin 3, c - TiltedIsing.unitVec i ∈ I := by
  classical
  obtain ⟨c, hc, hmax⟩ := hfinite.toFinset.exists_max_image (fun c => -cubeRank c)
    (hfinite.toFinset_nonempty.mpr hne)
  refine ⟨c, hfinite.mem_toFinset.mp hc, ?_⟩
  intro i
  have hcJ : c ∈ J := (Set.mem_sdiff c).mp (hfinite.mem_toFinset.mp hc) |>.1
  have hpredJ : c - TiltedIsing.unitVec i ∈ J := hJ c hcJ i
  by_contra hpredI
  have hpred : c - TiltedIsing.unitVec i ∈ hfinite.toFinset :=
    hfinite.mem_toFinset.mpr ⟨hpredJ, hpredI⟩
  have hle := hmax _ hpred
  have hrank : cubeRank (c - TiltedIsing.unitVec i) = cubeRank c - 1 := by
    have h := cubeRank_unitVec (c - TiltedIsing.unitVec i) i
    have h' : cubeRank (c - TiltedIsing.unitVec i) + 1 = cubeRank c := by
      simpa [cubeRank, TiltedIsing.unitVec] using h.symm
    omega
  rw [hrank] at hle
  omega

/-- The orientation function recovered from a black-to-white coordinate equivalence. -/
def planeMatchingOrientationOfEquiv (m : HexCoord ≃ HexCoord) (v : HexVertex) : Fin 3 :=
  if v.2 then edgeOrientation v (whiteVertex (m v.1))
  else edgeOrientation v (blackVertex (m.symm v.1))

/-- An adjacency-preserving bijection from black coordinates to white coordinates
recovers a complete plane matching. -/
def planeMatchingOfEquiv (m : HexCoord ≃ HexCoord)
    (hm : ∀ p, honeycomb.Adj (blackVertex p) (whiteVertex (m p))) :
    PlaneHoneycombMatching := by
  refine ⟨planeMatchingOrientationOfEquiv m, ?_, ?_⟩
  · intro v w h
    rcases v with ⟨p, b⟩
    rcases w with ⟨q, c⟩
    have h' := (quotientHex_eq_iff (⊥ : AddSubgroup HexCoord) (p,b) (q,c)).mp h
    have hpq : p = q := by
      have hpq0 : p - q = 0 := by simpa using h'.1
      exact sub_eq_zero.mp hpq0
    have hbc : b = c := h'.2
    subst q
    subst c
    rfl
  · intro v
    cases v with
    | mk p color =>
      cases color
      · have hadj : honeycomb.Adj (whiteVertex p) (blackVertex (m.symm p)) := by
          simpa using (hm (m.symm p)).symm
        have hmate := lozengeNeighbor_eq_of_adj (whiteVertex p)
          (blackVertex (m.symm p)) hadj
        change planeMatchingOrientationOfEquiv m
          (lozengeNeighbor (whiteVertex p) (planeMatchingOrientationOfEquiv m (whiteVertex p))) = _
        rw [show planeMatchingOrientationOfEquiv m (whiteVertex p) =
            edgeOrientation (whiteVertex p) (blackVertex (m.symm p)) by rfl, hmate]
        simpa [planeMatchingOrientationOfEquiv, blackVertex, whiteVertex,
          m.apply_symm_apply] using
          (edgeOrientation_symm hadj).symm
      · have hadj := hm p
        have hmate := lozengeNeighbor_eq_of_adj (blackVertex p)
          (whiteVertex (m p)) hadj
        change planeMatchingOrientationOfEquiv m
          (lozengeNeighbor (blackVertex p) (planeMatchingOrientationOfEquiv m (blackVertex p))) = _
        rw [show planeMatchingOrientationOfEquiv m (blackVertex p) =
            edgeOrientation (blackVertex p) (whiteVertex (m p)) by rfl, hmate]
        simpa [planeMatchingOrientationOfEquiv, blackVertex, whiteVertex,
          m.symm_apply_apply] using
          (edgeOrientation_symm hadj).symm

/-- The coordinate equivalence recovered from a plane matching has the required
honeycomb incidence property. -/
theorem planeMatchingEquiv_adjacent (M : PlaneHoneycombMatching) (p : HexCoord) :
    honeycomb.Adj (blackVertex p) (whiteVertex (planeMatchingEquiv M p)) := by
  have hadj := M.adjacent (blackVertex p)
  have hcolor : (M.mate (blackVertex p)).2 = false := by
    rcases (honeycomb_adj_black_iff p _).mp hadj with ⟨i, hi⟩
    rw [hi]
    rfl
  have hmate : M.mate (blackVertex p) =
      whiteVertex (planeMatchingEquiv M p) := Prod.ext rfl hcolor
  rw [← hmate]
  exact hadj

/-- Reconstructing a matching from its coordinate equivalence preserves that equivalence. -/
theorem planeMatchingEquiv_planeMatchingOfEquiv (m : HexCoord ≃ HexCoord)
    (hm : ∀ p, honeycomb.Adj (blackVertex p) (whiteVertex (m p))) :
    planeMatchingEquiv (planeMatchingOfEquiv m hm) = m := by
  apply Equiv.ext
  intro p
  change ((planeMatchingOfEquiv m hm).mate (blackVertex p)).1 = m p
  have hmate : (planeMatchingOfEquiv m hm).mate (blackVertex p) = whiteVertex (m p) := by
    change lozengeNeighbor (blackVertex p)
      (edgeOrientation (blackVertex p) (whiteVertex (m p))) = whiteVertex (m p)
    exact lozengeNeighbor_eq_of_adj (blackVertex p) (whiteVertex (m p)) (hm p)
  rw [hmate]
  rfl

/-- The mate of a black triangle is represented by the matching coordinate
equivalence. -/
theorem planeMatching_mate_black (M : PlaneHoneycombMatching) (p : HexCoord) :
    M.mate (blackVertex p) = whiteVertex (planeMatchingEquiv M p) := by
  have hadj := M.adjacent (blackVertex p)
  have hcolor : (M.mate (blackVertex p)).2 = false := by
    rcases (honeycomb_adj_black_iff p _).mp hadj with ⟨i, hi⟩
    rw [hi]
    rfl
  exact Prod.ext rfl hcolor

/-- The three white vertices of an elementary honeycomb hexagon are permuted by
the matching change associated with an upward cube flip. -/
def planeHexagonWhitePerm (p : HexCoord) : Equiv.Perm HexCoord :=
  Equiv.swap (p-(1,1)) p * Equiv.swap p (p-(0,1))

theorem planeHexagonWhiteCoords_distinct (p : HexCoord) :
    p ≠ p-(0,1) ∧ p ≠ p-(1,1) ∧ p-(0,1) ≠ p-(1,1) := by
  constructor
  · intro h
    have hy := congrArg Prod.snd h
    simp at hy
    omega
  constructor
  · intro h
    have hy := congrArg Prod.snd h
    simp at hy
    omega
  · intro h
    have hx := congrArg Prod.fst h
    simp at hx
    omega

theorem planeHexagonWhitePerm_apply_origin (p : HexCoord) :
    planeHexagonWhitePerm p p = p-(0,1) := by
  have h := planeHexagonWhiteCoords_distinct p
  change Equiv.swap (p-(1,1)) p (Equiv.swap p (p-(0,1)) p) = p-(0,1)
  rw [Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne h.2.2 (Ne.symm h.1)

theorem planeHexagonWhitePerm_apply_lowerLeft (p : HexCoord) :
    planeHexagonWhitePerm p (p-(1,1)) = p := by
  have h := planeHexagonWhiteCoords_distinct p
  change Equiv.swap (p-(1,1)) p (Equiv.swap p (p-(0,1)) (p-(1,1))) = p
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h.2.1) h.2.2.symm]
  exact Equiv.swap_apply_left _ _

theorem planeHexagonWhitePerm_apply_lowerRight (p : HexCoord) :
    planeHexagonWhitePerm p (p-(0,1)) = p-(1,1) := by
  have h := planeHexagonWhiteCoords_distinct p
  change Equiv.swap (p-(1,1)) p (Equiv.swap p (p-(0,1)) (p-(0,1))) = p-(1,1)
  rw [Equiv.swap_apply_right]
  exact Equiv.swap_apply_right _ _

theorem planeHexagonWhitePerm_apply_of_ne (p q : HexCoord)
    (h₀ : q ≠ p) (h₁ : q ≠ p-(1,1)) (h₂ : q ≠ p-(0,1)) :
    planeHexagonWhitePerm p q = q := by
  change Equiv.swap (p-(1,1)) p (Equiv.swap p (p-(0,1)) q) = q
  rw [Equiv.swap_apply_of_ne_of_ne h₀ h₂]
  exact Equiv.swap_apply_of_ne_of_ne h₁ h₀

/-- The inverse face cycle sends the first white vertex to the lower-left one. -/
theorem planeHexagonWhitePerm_symm_apply_origin (p : HexCoord) :
    (planeHexagonWhitePerm p).symm p = p-(1,1) := by
  apply (planeHexagonWhitePerm p).injective
  simp [planeHexagonWhitePerm_apply_lowerLeft]

/-- The inverse face cycle sends the lower-left white vertex to the lower-right one. -/
theorem planeHexagonWhitePerm_symm_apply_lowerLeft (p : HexCoord) :
    (planeHexagonWhitePerm p).symm (p-(1,1)) = p-(0,1) := by
  apply (planeHexagonWhitePerm p).injective
  simp [planeHexagonWhitePerm_apply_lowerRight]

/-- The inverse face cycle sends the lower-right white vertex to the origin. -/
theorem planeHexagonWhitePerm_symm_apply_lowerRight (p : HexCoord) :
    (planeHexagonWhitePerm p).symm (p-(0,1)) = p := by
  apply (planeHexagonWhitePerm p).injective
  simp [planeHexagonWhitePerm_apply_origin]

/-- Points outside the three face vertices are fixed by the inverse face cycle. -/
theorem planeHexagonWhitePerm_symm_apply_of_ne (p q : HexCoord)
    (h₀ : q ≠ p) (h₁ : q ≠ p-(1,1)) (h₂ : q ≠ p-(0,1)) :
    (planeHexagonWhitePerm p).symm q = q := by
  apply (planeHexagonWhitePerm p).injective
  rw [Equiv.apply_symm_apply]
  exact (planeHexagonWhitePerm_apply_of_ne p q h₀ h₁ h₂).symm

/-- The black-to-white equivalence after rotating the three white vertices of
one elementary honeycomb hexagon. -/
noncomputable def planeHexagonFlipEquiv (M : PlaneHoneycombMatching) (p : HexCoord) :
    HexCoord ≃ HexCoord := (planeMatchingEquiv M).trans (planeHexagonWhitePerm p)

/-- The three alternating edges around the chosen hexagon remain honeycomb edges
after the white-vertex 3-cycle. -/
theorem planeHexagonFlipEquiv_adjacent (M : PlaneHoneycombMatching) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    ∀ q, honeycomb.Adj (blackVertex q)
      (whiteVertex (planeHexagonFlipEquiv M p q)) := by
  let m := planeMatchingEquiv M
  intro q
  by_cases hq₀ : q = p
  · subst q
    have hm₀ : m p = p := by
      change honeycombNeighborCoord p (M.val (blackVertex p)) = p
      rw [h₀]
      simp [honeycombNeighborCoord]
    change honeycomb.Adj (blackVertex p)
      (whiteVertex (planeHexagonWhitePerm p (m p)))
    rw [hm₀, planeHexagonWhitePerm_apply_origin]
    exact (honeycomb_adj_black_iff p _).2 ⟨0, by simp [honeycombNeighborCoord]⟩
  · by_cases hq₁ : q = p-(1,0)
    · subst q
      have hm₁ : m (p-(1,0)) = p-(1,1) := by
        change honeycombNeighborCoord (p-(1,0))
          (M.val (blackVertex (p-(1,0)))) = p-(1,1)
        rw [h₁]
        ext <;> simp [honeycombNeighborCoord] <;> ring
      change honeycomb.Adj (blackVertex (p-(1,0)))
        (whiteVertex (planeHexagonWhitePerm p (m (p-(1,0)))))
      rw [hm₁, planeHexagonWhitePerm_apply_lowerLeft]
      exact (honeycomb_adj_black_iff (p-(1,0)) _).2
        ⟨1, by
          have heq : honeycombNeighborCoord (p-(1,0)) 1 = p := by
            ext <;> simp [honeycombNeighborCoord] <;> ring
          simpa [heq]⟩
    · by_cases hq₂ : q = p-(1,1)
      · subst q
        have hm₂ : m (p-(1,1)) = p-(0,1) := by
          change honeycombNeighborCoord (p-(1,1))
            (M.val (blackVertex (p-(1,1)))) = p-(0,1)
          rw [h₂]
          ext <;> simp [honeycombNeighborCoord] <;> ring
        change honeycomb.Adj (blackVertex (p-(1,1)))
          (whiteVertex (planeHexagonWhitePerm p (m (p-(1,1)))))
        rw [hm₂, planeHexagonWhitePerm_apply_lowerRight]
        exact (honeycomb_adj_black_iff (p-(1,1)) _).2
          ⟨2, by simp [honeycombNeighborCoord]⟩
      · have hm₀ : m p = p := by
          change honeycombNeighborCoord p (M.val (blackVertex p)) = p
          rw [h₀]
          simp [honeycombNeighborCoord]
        have hm₁ : m (p-(1,0)) = p-(1,1) := by
          change honeycombNeighborCoord (p-(1,0))
            (M.val (blackVertex (p-(1,0)))) = p-(1,1)
          rw [h₁]
          ext <;> simp [honeycombNeighborCoord] <;> ring
        have hm₂ : m (p-(1,1)) = p-(0,1) := by
          change honeycombNeighborCoord (p-(1,1))
            (M.val (blackVertex (p-(1,1)))) = p-(0,1)
          rw [h₂]
          ext <;> simp [honeycombNeighborCoord] <;> ring
        have hqA : m q ≠ p := by
          intro hm
          apply hq₀
          exact m.injective (hm.trans hm₀.symm)
        have hqB : m q ≠ p-(1,1) := by
          intro hm
          apply hq₁
          exact m.injective (hm.trans hm₁.symm)
        have hqC : m q ≠ p-(0,1) := by
          intro hm
          apply hq₂
          exact m.injective (hm.trans hm₂.symm)
        change honeycomb.Adj (blackVertex q)
          (whiteVertex (planeHexagonWhitePerm p (m q)))
        rw [planeHexagonWhitePerm_apply_of_ne p (m q) hqA hqB hqC]
        exact planeMatchingEquiv_adjacent M q

/-- The coordinate equivalence after reversing the alternating edges of a face. -/
noncomputable def planeHexagonReverseFlipEquiv (M : PlaneHoneycombMatching)
    (p : HexCoord) : HexCoord ≃ HexCoord :=
  (planeMatchingEquiv M).trans (planeHexagonWhitePerm p).symm

/-- A matching with the opposite alternating pattern can be flipped by the inverse
white-vertex cycle, again preserving every honeycomb edge. -/
theorem planeHexagonReverseFlipEquiv_adjacent (M : PlaneHoneycombMatching)
    (p : HexCoord) (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) :
    ∀ q, honeycomb.Adj (blackVertex q)
      (whiteVertex (planeHexagonReverseFlipEquiv M p q)) := by
  let m := planeMatchingEquiv M
  intro q
  by_cases hq₀ : q = p
  · subst q
    have hm₀ : m p = p-(0,1) := by
      change honeycombNeighborCoord p (M.val (blackVertex p)) = p-(0,1)
      rw [h₀]
      simp [honeycombNeighborCoord]
    change honeycomb.Adj (blackVertex p)
      (whiteVertex ((planeHexagonWhitePerm p).symm (m p)))
    rw [hm₀, planeHexagonWhitePerm_symm_apply_lowerRight]
    exact (honeycomb_adj_black_iff p _).2 ⟨2, by simp [honeycombNeighborCoord]⟩
  · by_cases hq₁ : q = p-(1,0)
    · subst q
      have hm₁ : m (p-(1,0)) = p := by
        change honeycombNeighborCoord (p-(1,0))
          (M.val (blackVertex (p-(1,0)))) = p
        rw [h₁]
        have heq : honeycombNeighborCoord (p-(1,0)) 1 = p := by
          ext <;> simp [honeycombNeighborCoord] <;> ring
        rw [heq]
      change honeycomb.Adj (blackVertex (p-(1,0)))
        (whiteVertex ((planeHexagonWhitePerm p).symm (m (p-(1,0)))))
      rw [hm₁, planeHexagonWhitePerm_symm_apply_origin]
      exact (honeycomb_adj_black_iff (p-(1,0)) _).2
        ⟨0, by
          ext <;> simp [honeycombNeighborCoord, whiteVertex] <;> ring_nf⟩
    · by_cases hq₂ : q = p-(1,1)
      · subst q
        have hm₂ : m (p-(1,1)) = p-(1,1) := by
          change honeycombNeighborCoord (p-(1,1))
            (M.val (blackVertex (p-(1,1)))) = p-(1,1)
          rw [h₂]
          simp [honeycombNeighborCoord]
        change honeycomb.Adj (blackVertex (p-(1,1)))
          (whiteVertex ((planeHexagonWhitePerm p).symm (m (p-(1,1)))))
        rw [hm₂, planeHexagonWhitePerm_symm_apply_lowerLeft]
        exact (honeycomb_adj_black_iff (p-(1,1)) _).2
          ⟨1, by
            have heq : honeycombNeighborCoord (p-(1,1)) 1 = p-(0,1) := by
              ext <;> simp [honeycombNeighborCoord] <;> ring
            simpa [heq]⟩
      · have hm₀ : m p = p-(0,1) := by
          change honeycombNeighborCoord p (M.val (blackVertex p)) = p-(0,1)
          rw [h₀]
          simp [honeycombNeighborCoord]
        have hm₁ : m (p-(1,0)) = p := by
          change honeycombNeighborCoord (p-(1,0))
            (M.val (blackVertex (p-(1,0)))) = p
          rw [h₁]
          have heq : honeycombNeighborCoord (p-(1,0)) 1 = p := by
            ext <;> simp [honeycombNeighborCoord] <;> ring
          rw [heq]
        have hm₂ : m (p-(1,1)) = p-(1,1) := by
          change honeycombNeighborCoord (p-(1,1))
            (M.val (blackVertex (p-(1,1)))) = p-(1,1)
          rw [h₂]
          simp [honeycombNeighborCoord]
        have hqA : m q ≠ p := by
          intro hm
          apply hq₁
          exact m.injective (hm.trans hm₁.symm)
        have hqB : m q ≠ p-(1,1) := by
          intro hm
          apply hq₂
          exact m.injective (hm.trans hm₂.symm)
        have hqC : m q ≠ p-(0,1) := by
          intro hm
          apply hq₀
          exact m.injective (hm.trans hm₀.symm)
        change honeycomb.Adj (blackVertex q)
          (whiteVertex ((planeHexagonWhitePerm p).symm (m q)))
        rw [planeHexagonWhitePerm_symm_apply_of_ne p (m q) hqA hqB hqC]
        exact planeMatchingEquiv_adjacent M q

/-- Perform the local hexagon flip that raises the aligned height at `p` by one.
The three input orientations are the alternating lozenges before the flip. -/
noncomputable def planeMatchingAddCubeFlip (M : PlaneHoneycombMatching) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) : PlaneHoneycombMatching :=
  planeMatchingOfEquiv (planeHexagonFlipEquiv M p)
    (planeHexagonFlipEquiv_adjacent M p h₀ h₁ h₂)

/-- Remove a maximal cube by reversing the local face cycle. -/
noncomputable def planeMatchingRemoveCubeFlip (M : PlaneHoneycombMatching)
    (p : HexCoord) (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) : PlaneHoneycombMatching :=
  planeMatchingOfEquiv (planeHexagonReverseFlipEquiv M p)
    (planeHexagonReverseFlipEquiv_adjacent M p h₀ h₁ h₂)

/-- On black coordinates, the cube flip composes the matching equivalence with
the three-cycle on the corresponding white vertices. -/
theorem planeMatchingEquiv_addCubeFlip (M : PlaneHoneycombMatching) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    planeMatchingEquiv (planeMatchingAddCubeFlip M p h₀ h₁ h₂) =
      planeHexagonWhitePerm p * planeMatchingEquiv M := by
  change planeMatchingEquiv
    (planeMatchingOfEquiv (planeHexagonFlipEquiv M p)
      (planeHexagonFlipEquiv_adjacent M p h₀ h₁ h₂)) = _
  rw [planeMatchingEquiv_planeMatchingOfEquiv]
  apply Equiv.ext
  intro q
  rfl

/-- The black-to-white equivalence of a reverse face flip is the inverse 3-cycle
composed with the original matching equivalence. -/
theorem planeMatchingEquiv_removeCubeFlip (M : PlaneHoneycombMatching) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) :
    planeMatchingEquiv (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂) =
      (planeHexagonWhitePerm p).symm * planeMatchingEquiv M := by
  change planeMatchingEquiv
    (planeMatchingOfEquiv (planeHexagonReverseFlipEquiv M p)
      (planeHexagonReverseFlipEquiv_adjacent M p h₀ h₁ h₂)) = _
  rw [planeMatchingEquiv_planeMatchingOfEquiv]
  apply Equiv.ext
  intro q
  rfl

/-- Equal black-to-white coordinate equivalences determine the whole plane matching. -/
theorem planeMatching_ext_of_equiv_eq (M N : PlaneHoneycombMatching)
    (h : planeMatchingEquiv M = planeMatchingEquiv N) : M = N := by
  apply planeMatching_ext_of_height_steps M N
  · intro p
    have hm : M.mate (blackVertex p) = N.mate (blackVertex p) := by
      rw [planeMatching_mate_black, planeMatching_mate_black, h]
    have hv := planeMatching_orientation_eq_of_mate_eq M N hm
    simp [matchingEastStep, hv]
  · intro p
    rw [matchingHeight_diagonal M p, matchingHeight_diagonal N p]
    have hm : M.mate (blackVertex p) = N.mate (blackVertex p) := by
      rw [planeMatching_mate_black, planeMatching_mate_black, h]
    have hv := planeMatching_orientation_eq_of_mate_eq M N hm
    simp [hv]

/-- The reverse face flip changes orientation labels to the other alternating pattern. -/
theorem planeMatchingRemoveCubeFlip_blackOrientation (M : PlaneHoneycombMatching)
    (p q : HexCoord) (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) :
    (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂).val (blackVertex q) =
      if q = p then 2 else if q = p-(1,0) then 0
        else if q = p-(1,1) then 1 else M.val (blackVertex q) := by
  classical
  let N := planeMatchingRemoveCubeFlip M p h₀ h₁ h₂
  have hm₀ : planeMatchingEquiv M p = p-(0,1) := by
    change honeycombNeighborCoord p (M.val (blackVertex p)) = p-(0,1)
    rw [h₀]
    simp [honeycombNeighborCoord]
  have hm₁ : planeMatchingEquiv M (p-(1,0)) = p := by
    change honeycombNeighborCoord (p-(1,0))
      (M.val (blackVertex (p-(1,0)))) = p
    rw [h₁]
    have heq : honeycombNeighborCoord (p-(1,0)) 1 = p := by
      ext <;> simp [honeycombNeighborCoord] <;> ring
    rw [heq]
  have hm₂ : planeMatchingEquiv M (p-(1,1)) = p-(1,1) := by
    change honeycombNeighborCoord (p-(1,1))
      (M.val (blackVertex (p-(1,1)))) = p-(1,1)
    rw [h₂]
    simp [honeycombNeighborCoord]
  by_cases hq₀ : q = p
  · subst q
    have hmate : N.mate (blackVertex p) = whiteVertex p := by
      rw [planeMatching_mate_black, planeMatchingEquiv_removeCubeFlip]
      change whiteVertex ((planeHexagonWhitePerm p).symm (planeMatchingEquiv M p)) = _
      rw [hm₀, planeHexagonWhitePerm_symm_apply_lowerRight]
    rw [N.orientation_eq_edgeOrientation, hmate]
    have horient : edgeOrientation (blackVertex p) (whiteVertex p) = 2 := by
      have heq : honeycombNeighborCoord p 2 = p := by simp [honeycombNeighborCoord]
      have h := edgeOrientation_blackNeighbor p 2
      rw [heq] at h
      exact h
    rw [horient]
    simp
  · by_cases hq₁ : q = p-(1,0)
    · subst q
      have hmate : N.mate (blackVertex (p-(1,0))) = whiteVertex (p-(1,1)) := by
        rw [planeMatching_mate_black, planeMatchingEquiv_removeCubeFlip]
        change whiteVertex ((planeHexagonWhitePerm p).symm
          (planeMatchingEquiv M (p-(1,0)))) = _
        rw [hm₁, planeHexagonWhitePerm_symm_apply_origin]
      rw [N.orientation_eq_edgeOrientation, hmate]
      have heq : honeycombNeighborCoord (p-(1,0)) 0 = p-(1,1) := by
        ext <;> simp [honeycombNeighborCoord, whiteVertex] <;> ring_nf
      have horient : edgeOrientation (blackVertex (p-(1,0)))
          (whiteVertex (p-(1,1))) = 0 := by
        have h := edgeOrientation_blackNeighbor (p-(1,0)) 0
        rw [heq] at h
        exact h
      rw [horient]
      simp
    · by_cases hq₂ : q = p-(1,1)
      · subst q
        have hmate : N.mate (blackVertex (p-(1,1))) = whiteVertex (p-(0,1)) := by
          rw [planeMatching_mate_black, planeMatchingEquiv_removeCubeFlip]
          change whiteVertex ((planeHexagonWhitePerm p).symm
            (planeMatchingEquiv M (p-(1,1)))) = _
          rw [hm₂, planeHexagonWhitePerm_symm_apply_lowerLeft]
        rw [N.orientation_eq_edgeOrientation, hmate]
        have horient : edgeOrientation (blackVertex (p-(1,1)))
            (whiteVertex (p-(0,1))) = 1 := by
          have heq : honeycombNeighborCoord (p-(1,1)) 1 = p-(0,1) := by
            ext <;> simp [honeycombNeighborCoord] <;> ring
          have h := edgeOrientation_blackNeighbor (p-(1,1)) 1
          rw [heq] at h
          exact h
        rw [horient]
        simp
      · have hqA : planeMatchingEquiv M q ≠ p := by
          intro hm
          apply hq₁
          exact (planeMatchingEquiv M).injective (hm.trans hm₁.symm)
        have hqB : planeMatchingEquiv M q ≠ p-(1,1) := by
          intro hm
          apply hq₂
          exact (planeMatchingEquiv M).injective (hm.trans hm₂.symm)
        have hqC : planeMatchingEquiv M q ≠ p-(0,1) := by
          intro hm
          apply hq₀
          exact (planeMatchingEquiv M).injective (hm.trans hm₀.symm)
        have hmate : N.mate (blackVertex q) = M.mate (blackVertex q) := by
          rw [planeMatching_mate_black, planeMatching_mate_black,
            planeMatchingEquiv_removeCubeFlip]
          congr 1
          exact planeHexagonWhitePerm_symm_apply_of_ne p (planeMatchingEquiv M q)
            hqA hqB hqC
        have horient := planeMatching_orientation_eq_of_mate_eq N M hmate
        simpa [hq₀, hq₁, hq₂, N] using horient

/-- Adding a cube immediately after removing it restores the matching. -/
theorem planeMatchingAddCubeFlip_removeCubeFlip (M : PlaneHoneycombMatching)
    (p : HexCoord) (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) :
    planeMatchingAddCubeFlip (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂) p
      (by
        have h := planeMatchingRemoveCubeFlip_blackOrientation M p p h₀ h₁ h₂
        simpa using h)
      (by
        have h := planeMatchingRemoveCubeFlip_blackOrientation M p (p-(1,0)) h₀ h₁ h₂
        simpa using h)
      (by
        have h := planeMatchingRemoveCubeFlip_blackOrientation M p (p-(1,1)) h₀ h₁ h₂
        simpa using h) = M := by
  let N := planeMatchingRemoveCubeFlip M p h₀ h₁ h₂
  have hN₀ : N.val (blackVertex p) = 2 := by
    have h := planeMatchingRemoveCubeFlip_blackOrientation M p p h₀ h₁ h₂
    simpa [N] using h
  have hN₁ : N.val (blackVertex (p-(1,0))) = 0 := by
    have h := planeMatchingRemoveCubeFlip_blackOrientation M p (p-(1,0)) h₀ h₁ h₂
    simpa [N] using h
  have hN₂ : N.val (blackVertex (p-(1,1))) = 1 := by
    have h := planeMatchingRemoveCubeFlip_blackOrientation M p (p-(1,1)) h₀ h₁ h₂
    simpa [N] using h
  apply planeMatching_ext_of_equiv_eq
  have hAdd : planeMatchingEquiv
      (planeMatchingAddCubeFlip N p hN₀ hN₁ hN₂) =
        planeHexagonWhitePerm p * planeMatchingEquiv N :=
    planeMatchingEquiv_addCubeFlip N p hN₀ hN₁ hN₂
  rw [hAdd, planeMatchingEquiv_removeCubeFlip]
  apply Equiv.ext
  intro q
  change planeHexagonWhitePerm p
      ((planeHexagonWhitePerm p).symm (planeMatchingEquiv M q)) = _
  simp

/-- A hexagon flip changes the black orientation labels only on its three black
triangles, with the new alternating pattern around the face. -/
theorem planeMatchingAddCubeFlip_blackOrientation (M : PlaneHoneycombMatching)
    (p q : HexCoord) (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    (planeMatchingAddCubeFlip M p h₀ h₁ h₂).val (blackVertex q) =
      if q = p then 0 else if q = p-(1,0) then 1
        else if q = p-(1,1) then 2 else M.val (blackVertex q) := by
  classical
  let N := planeMatchingAddCubeFlip M p h₀ h₁ h₂
  have hm₀ : planeMatchingEquiv M p = p := by
    change honeycombNeighborCoord p (M.val (blackVertex p)) = p
    rw [h₀]
    simp [honeycombNeighborCoord]
  have hm₁ : planeMatchingEquiv M (p-(1,0)) = p-(1,1) := by
    change honeycombNeighborCoord (p-(1,0))
      (M.val (blackVertex (p-(1,0)))) = p-(1,1)
    rw [h₁]
    ext <;> simp [honeycombNeighborCoord] <;> ring
  have hm₂ : planeMatchingEquiv M (p-(1,1)) = p-(0,1) := by
    change honeycombNeighborCoord (p-(1,1))
      (M.val (blackVertex (p-(1,1)))) = p-(0,1)
    rw [h₂]
    ext <;> simp [honeycombNeighborCoord] <;> ring
  have hdistinct := planeHexagonWhiteCoords_distinct p
  by_cases hq₀ : q = p
  · subst q
    have hmate : N.mate (blackVertex p) = whiteVertex (p-(0,1)) := by
      rw [planeMatching_mate_black, planeMatchingEquiv_addCubeFlip]
      change whiteVertex (planeHexagonWhitePerm p (planeMatchingEquiv M p)) = _
      rw [hm₀, planeHexagonWhitePerm_apply_origin]
    rw [N.orientation_eq_edgeOrientation, hmate]
    have heq : honeycombNeighborCoord p 0 = p-(0,1) := by
      simp [honeycombNeighborCoord]
    have horient : edgeOrientation (blackVertex p)
        (whiteVertex (p-(0,1))) = 0 := by
      simpa [heq] using (edgeOrientation_blackNeighbor p 0)
    rw [horient]
    simp
  · by_cases hq₁ : q = p-(1,0)
    · subst q
      have hmate : N.mate (blackVertex (p-(1,0))) = whiteVertex p := by
        rw [planeMatching_mate_black, planeMatchingEquiv_addCubeFlip]
        change whiteVertex (planeHexagonWhitePerm p
          (planeMatchingEquiv M (p-(1,0)))) = _
        rw [hm₁, planeHexagonWhitePerm_apply_lowerLeft]
      rw [N.orientation_eq_edgeOrientation, hmate]
      have heq : honeycombNeighborCoord (p-(1,0)) 1 = p := by
        ext <;> simp [honeycombNeighborCoord] <;> ring
      have horient : edgeOrientation (blackVertex (p-(1,0)))
          (whiteVertex p) = 1 := by
        have h := edgeOrientation_blackNeighbor (p-(1,0)) 1
        rw [heq] at h
        exact h
      rw [horient]
      simp
    · by_cases hq₂ : q = p-(1,1)
      · subst q
        have hmate : N.mate (blackVertex (p-(1,1))) =
            whiteVertex (p-(1,1)) := by
          rw [planeMatching_mate_black, planeMatchingEquiv_addCubeFlip]
          change whiteVertex (planeHexagonWhitePerm p
            (planeMatchingEquiv M (p-(1,1)))) = _
          rw [hm₂, planeHexagonWhitePerm_apply_lowerRight]
        rw [N.orientation_eq_edgeOrientation, hmate]
        have heq : honeycombNeighborCoord (p-(1,1)) 2 = p-(1,1) := by
          simp [honeycombNeighborCoord]
        have horient : edgeOrientation (blackVertex (p-(1,1)))
            (whiteVertex (p-(1,1))) = 2 := by
          have h := edgeOrientation_blackNeighbor (p-(1,1)) 2
          rw [heq] at h
          exact h
        rw [horient]
        simp
      · have hqA : planeMatchingEquiv M q ≠ p := by
          intro hm
          apply hq₀
          exact (planeMatchingEquiv M).injective (hm.trans hm₀.symm)
        have hqB : planeMatchingEquiv M q ≠ p-(1,1) := by
          intro hm
          apply hq₁
          exact (planeMatchingEquiv M).injective (hm.trans hm₁.symm)
        have hqC : planeMatchingEquiv M q ≠ p-(0,1) := by
          intro hm
          apply hq₂
          exact (planeMatchingEquiv M).injective (hm.trans hm₂.symm)
        have hmate : N.mate (blackVertex q) = M.mate (blackVertex q) := by
          rw [planeMatching_mate_black, planeMatching_mate_black,
            planeMatchingEquiv_addCubeFlip]
          congr 1
          exact planeHexagonWhitePerm_apply_of_ne p (planeMatchingEquiv M q)
            hqA hqB hqC
        have horient := planeMatching_orientation_eq_of_mate_eq N M hmate
        simpa [hq₀, hq₁, hq₂, N] using horient

/-- The indicator of the cube at `p`, used to express the height change of a
single elementary flip. -/
def planeCubeHeightIndicator (p q : HexCoord) : ℤ := if q = p then 1 else 0

/-- Coordinate cancellation for the east edge of a cube. -/
theorem planeCoord_eq_of_east_eq (q p : HexCoord) :
    q+(1,0) = p ↔ q = p-(1,0) := by
  rcases q with ⟨x,y⟩
  rcases p with ⟨a,b⟩
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

/-- Coordinate cancellation for the diagonal edge of a cube. -/
theorem planeCoord_eq_of_diagonal_eq (q p : HexCoord) :
    q+(1,1) = p ↔ q = p-(1,1) := by
  rcases q with ⟨x,y⟩
  rcases p with ⟨a,b⟩
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

/-- The three black coordinates around an elementary face are distinct. -/
theorem planeHexagonBlackCoords_distinct (p : HexCoord) :
    p ≠ p-(1,0) ∧ p ≠ p-(1,1) ∧ p-(1,0) ≠ p-(1,1) := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    simp at hx
    omega
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp at hx hy
    omega
  · intro h
    have hy := congrArg Prod.snd h
    simp at hy
    omega

/-- The east cochain changes by the coboundary of the flipped cube indicator. -/
theorem planeMatchingAddCubeFlip_eastStep (M : PlaneHoneycombMatching)
    (p q : HexCoord) (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    matchingEastStep (planeMatchingAddCubeFlip M p h₀ h₁ h₂) q =
      matchingEastStep M q + planeCubeHeightIndicator p (q+(1,0)) -
        planeCubeHeightIndicator p q := by
  have hd := planeHexagonBlackCoords_distinct p
  have hpplus : p+(1,0) ≠ p := by
    intro h
    exact hd.1 ((planeCoord_eq_of_east_eq p p).mp h)
  have hq₂plus : p-(1,1)+(1,0) ≠ p := by
    intro h
    exact hd.2.2 ((planeCoord_eq_of_east_eq (p-(1,1)) p).mp h).symm
  by_cases hq₀ : q = p
  · subst q
    rw [matchingEastStep, matchingEastStep,
      planeMatchingAddCubeFlip_blackOrientation M p p h₀ h₁ h₂]
    simp [planeCubeHeightIndicator, hpplus, hd.1, hd.2.1, h₀]
  · by_cases hq₁ : q = p-(1,0)
    · subst q
      rw [matchingEastStep, matchingEastStep,
        planeMatchingAddCubeFlip_blackOrientation M p (p-(1,0)) h₀ h₁ h₂]
      have hqplus : p-(1,0)+(1,0) = p := by ext <;> simp <;> ring
      simp [planeCubeHeightIndicator, hqplus, hd.1, hd.2.2, h₁]
    · by_cases hq₂ : q = p-(1,1)
      · subst q
        rw [matchingEastStep, matchingEastStep,
          planeMatchingAddCubeFlip_blackOrientation M p (p-(1,1)) h₀ h₁ h₂]
        simp [planeCubeHeightIndicator, hq₂plus, hd.2.1, hd.2.2, h₂]
      · rw [matchingEastStep, matchingEastStep,
          planeMatchingAddCubeFlip_blackOrientation M p q h₀ h₁ h₂]
        have hqplus : q+(1,0) ≠ p := by
          intro h
          exact hq₁ ((planeCoord_eq_of_east_eq q p).mp h)
        simp [planeCubeHeightIndicator, hq₀, hq₁, hq₂, hqplus]

/-- The diagonal height increment changes by the same cube coboundary. -/
theorem planeMatchingAddCubeFlip_diagonalStep (M : PlaneHoneycombMatching)
    (p q : HexCoord) (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    (if (planeMatchingAddCubeFlip M p h₀ h₁ h₂).val (blackVertex q) = 2 then 0 else -1) =
      (if M.val (blackVertex q) = 2 then 0 else -1) +
        planeCubeHeightIndicator p (q+(1,1)) - planeCubeHeightIndicator p q := by
  have hd := planeHexagonBlackCoords_distinct p
  have hpplus : p+(1,1) ≠ p := by
    intro h
    exact hd.2.1 ((planeCoord_eq_of_diagonal_eq p p).mp h)
  have hq₁plus : p-(1,0)+(1,1) ≠ p := by
    intro h
    exact hd.2.2 ((planeCoord_eq_of_diagonal_eq (p-(1,0)) p).mp h)
  by_cases hq₀ : q = p
  · subst q
    rw [planeMatchingAddCubeFlip_blackOrientation M p p h₀ h₁ h₂]
    simp [planeCubeHeightIndicator, hpplus, hd.1, hd.2.1, h₀]
  · by_cases hq₁ : q = p-(1,0)
    · subst q
      rw [planeMatchingAddCubeFlip_blackOrientation M p (p-(1,0)) h₀ h₁ h₂]
      simp [planeCubeHeightIndicator, hq₁plus, hd.1, hd.2.2, h₁]
    · by_cases hq₂ : q = p-(1,1)
      · subst q
        rw [planeMatchingAddCubeFlip_blackOrientation M p (p-(1,1)) h₀ h₁ h₂]
        have hqplus : p-(1,1)+(1,1) = p := by ext <;> simp <;> ring
        simp [planeCubeHeightIndicator, hqplus, hd.2.1, hd.2.2, h₂]
      · rw [planeMatchingAddCubeFlip_blackOrientation M p q h₀ h₁ h₂]
        have hqplus : q+(1,1) ≠ p := by
          intro h
          exact hq₂ ((planeCoord_eq_of_diagonal_eq q p).mp h)
        simp [planeCubeHeightIndicator, hq₀, hq₁, hq₂, hqplus]

/-- A legal upward face flip raises its aligned integrated height by one at that
cube and leaves all other height differences unchanged. -/
theorem planeMatchingAddCubeFlip_height (M : PlaneHoneycombMatching)
    (p q : HexCoord) (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    matchingHeight (planeMatchingAddCubeFlip M p h₀ h₁ h₂) q =
      matchingHeight M q + planeCubeHeightIndicator p q -
        planeCubeHeightIndicator p 0 := by
  let N := planeMatchingAddCubeFlip M p h₀ h₁ h₂
  let f : HexCoord → ℤ := fun x => matchingHeight M x + planeCubeHeightIndicator p x
  have he : ∀ x, f (x+(1,0)) = f x + matchingEastStep N x := by
    intro x
    dsimp [f]
    rw [matchingHeight_east M x,
      planeMatchingAddCubeFlip_eastStep M p x h₀ h₁ h₂]
    ring
  have hn : ∀ x, f (x+(0,1)) = f x + matchingNorthStep N x := by
    intro x
    let r : HexCoord := x-(1,0)
    have hrx : r+(1,0) = x := by
      dsimp [r]
      ext <;> simp <;> ring
    have hrdiag : r+(1,1) = x+(0,1) := by
      dsimp [r]
      ext <;> simp <;> ring
    have heN : matchingHeight N x = matchingHeight N r + matchingEastStep N r := by
      have h := matchingHeight_east N r
      rw [hrx] at h
      exact h
    have hdN : matchingHeight N (x+(0,1)) = matchingHeight N r +
        (if N.val (blackVertex r) = 2 then 0 else -1) := by
      have h := matchingHeight_diagonal N r
      rw [hrdiag] at h
      exact h
    have hnN : matchingHeight N (x+(0,1)) =
        matchingHeight N x + matchingNorthStep N x := matchingHeight_north N x
    have heM : matchingHeight M x = matchingHeight M r + matchingEastStep M r := by
      have h := matchingHeight_east M r
      rw [hrx] at h
      exact h
    have hdM : matchingHeight M (x+(0,1)) = matchingHeight M r +
        (if M.val (blackVertex r) = 2 then 0 else -1) := by
      have h := matchingHeight_diagonal M r
      rw [hrdiag] at h
      exact h
    have hdiagChange := planeMatchingAddCubeFlip_diagonalStep M p r h₀ h₁ h₂
    have heChange := planeMatchingAddCubeFlip_eastStep M p r h₀ h₁ h₂
    dsimp [f, planeCubeHeightIndicator]
    rw [hrdiag] at hdiagChange
    rw [hrx] at heChange
    dsimp only [N] at heN hdN hnN
    dsimp [planeCubeHeightIndicator] at hdiagChange heChange
    have hNorth : matchingNorthStep N x =
        (if M.val (blackVertex r) = 2 then 0 else -1) - matchingEastStep M r +
          (if x+(0,1) = p then 1 else 0) - (if x = p then 1 else 0) := by
      calc
        matchingNorthStep N x =
            matchingHeight N (x+(0,1)) - matchingHeight N x := by rw [hnN]; ring
        _ = (if N.val (blackVertex r) = 2 then 0 else -1) -
            matchingEastStep N r := by rw [hdN, heN]; ring
        _ = _ := by rw [hdiagChange, heChange]; ring
    rw [hNorth, hdM, heM]
    ring
  have hu := matchingHeight_unique N f he hn q
  simp [f, matchingHeight_zero] at hu
  dsimp [planeCubeHeightIndicator] at hu ⊢
  dsimp only [N] at hu ⊢
  omega

/-- A reverse face flip lowers its aligned integrated height by one at the flipped
cube and leaves every other height difference unchanged. -/
theorem planeMatchingRemoveCubeFlip_height (M : PlaneHoneycombMatching)
    (p q : HexCoord) (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) :
    matchingHeight (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂) q =
      matchingHeight M q - planeCubeHeightIndicator p q +
        planeCubeHeightIndicator p 0 := by
  let N := planeMatchingRemoveCubeFlip M p h₀ h₁ h₂
  have hN₀ : N.val (blackVertex p) = 2 := by
    have h := planeMatchingRemoveCubeFlip_blackOrientation M p p h₀ h₁ h₂
    simpa [N] using h
  have hN₁ : N.val (blackVertex (p-(1,0))) = 0 := by
    have h := planeMatchingRemoveCubeFlip_blackOrientation M p (p-(1,0)) h₀ h₁ h₂
    simpa [N] using h
  have hN₂ : N.val (blackVertex (p-(1,1))) = 1 := by
    have h := planeMatchingRemoveCubeFlip_blackOrientation M p (p-(1,1)) h₀ h₁ h₂
    simpa [N] using h
  have hBack := planeMatchingAddCubeFlip_removeCubeFlip M p h₀ h₁ h₂
  have hAdd := planeMatchingAddCubeFlip_height N p q hN₀ hN₁ hN₂
  rw [show planeMatchingAddCubeFlip N p hN₀ hN₁ hN₂ = M by
    simpa [N] using hBack] at hAdd
  dsimp [planeCubeHeightIndicator] at hAdd ⊢
  dsimp only [N] at hAdd ⊢
  omega

end TiltedIsing.Impl.Lozenge

end

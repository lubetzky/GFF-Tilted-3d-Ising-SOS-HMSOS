-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.PlaneFlip

/-!
# Finite height differences and legal face flips

Finite cube-difference selectors for complete plane honeycomb matchings.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- If two aligned matching heights differ at finitely many sites and one cube
down-set has excess cubes, a maximal excess cube exposes a legal downward flip. -/
theorem exists_downFlip_site_of_finite_heightDifference
    (M N : PlaneHoneycombMatching) (c : ℤ)
    (hfinite : {p : HexCoord |
      shiftedMatchingHeight M c p ≠ matchingHeight N p}.Finite)
    (hne : (matchingHeightDownSet (shiftedMatchingHeight M c) \
      matchingHeightDownSet (matchingHeight N)).Nonempty) :
    ∃ p : HexCoord,
      M.val (blackVertex p) = 0 ∧
      M.val (blackVertex (p-(1,0))) = 1 ∧
      M.val (blackVertex (p-(1,1))) = 2 := by
  let I := matchingHeightDownSet (shiftedMatchingHeight M c)
  let J := matchingHeightDownSet (matchingHeight N)
  have hfinite' : (I \ J).Finite := by
    exact matchingHeightDownSet_sdiff_finite_of_heightDiff_finite
      (shiftedMatchingHeight M c) (matchingHeight N) hfinite
  have hJ : CubeDownClosed J := by
    simpa [J, matchingHeightDownSet, shiftedMatchingHeight] using
      matchingHeightDownSet_cubeDownClosed N 0
  obtain ⟨cube, hcube, hmax⟩ := exists_maximal_cube_of_finite_downSetDifference
    hJ hfinite' hne
  have hcI : cube ∈ I := (Set.mem_sdiff cube).mp hcube |>.1
  have hpattern := planeMatching_maximalCube_orientationPattern M c cube
    (by simpa [I] using hcI) (by simpa [I] using hmax)
  exact ⟨diagProj cube, hpattern.1, hpattern.2.1, hpattern.2.2⟩

/-- A minimal cube missing from a matching-height down-set exposes the alternating
pattern for adding that cube by a hexagon flip. -/
theorem planeMatching_minimalCube_orientationPattern (M : PlaneHoneycombMatching)
    (c : ℤ) (cube : ℤ × ℤ × ℤ)
    (hnot : cube ∉ matchingHeightDownSet (shiftedMatchingHeight M c))
    (hpred : ∀ i : Fin 3,
      cube - TiltedIsing.unitVec i ∈ matchingHeightDownSet (shiftedMatchingHeight M c)) :
    M.val (blackVertex (diagProj cube)) = 2 ∧
      M.val (blackVertex (diagProj cube-(1,0))) = 0 ∧
      M.val (blackVertex (diagProj cube-(1,1))) = 1 := by
  rcases cube with ⟨x,⟨y,k⟩⟩
  let p : HexCoord := (x-k,y-k)
  have hproj : diagProj (x,y,k) = p := by simp [diagProj, p]
  have hnot' : matchingHeight M p + c < k := by
    have h := hnot
    simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj, p] at h
    omega
  have hpred₀ : k ≤ matchingHeight M (p-(1,0)) + c := by
    have h := hpred 0
    simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec, p] at h
    have hcoord : (x-1-k,y-k) = p-(1,0) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    exact h
  have hpred₁ : k ≤ matchingHeight M (p-(0,1)) + c := by
    have h := hpred 1
    simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec, p] at h
    have hcoord : (x-k,y-1-k) = p-(0,1) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    exact h
  have hpred₂ : k-1 ≤ matchingHeight M (p+(1,1)) + c := by
    have h := hpred 2
    simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec, p] at h
    have hcoord : (x-(k-1),y-(k-1)) = p+(1,1) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    omega
  have heastBounds : -1 ≤ matchingEastStep M (p-(1,0)) ∧
      matchingEastStep M (p-(1,0)) ≤ 0 := by
    unfold matchingEastStep
    split_ifs <;> norm_num
  have heast := matchingHeight_east M (p-(1,0))
  have hecoord : p-(1,0)+(1,0) = p := by ext <;> simp <;> ring
  rw [hecoord] at heast
  have heastValue : matchingEastStep M (p-(1,0)) = -1 := by omega
  have hzero : M.val (blackVertex (p-(1,0))) = 0 := by
    by_contra hv
    simp [matchingEastStep, hv] at heastValue
  have hnorthBounds : -1 ≤ matchingNorthStep M (p-(0,1)) ∧
      matchingNorthStep M (p-(0,1)) ≤ 0 := by
    unfold matchingNorthStep
    split_ifs <;> norm_num
  have hnorth := matchingHeight_north M (p-(0,1))
  have hncoord : p-(0,1)+(0,1) = p := by ext <;> simp <;> ring
  rw [hncoord] at hnorth
  have hnorthValue : matchingNorthStep M (p-(0,1)) = -1 := by omega
  have hwhite : M.val (whiteVertex (p-(0,1))) = 1 := by
    by_contra hv
    simp [matchingNorthStep, hv] at hnorthValue
  have hone : M.val (blackVertex (p-(1,1))) = 1 := by
    have h := (M.choice_neighbor_iff (whiteVertex (p-(0,1))) 1).mpr hwhite
    simp only [lozengeNeighbor, honeycombWhiteNeighborCoord,
      blackVertex, whiteVertex] at h
    have hcoord : p-(0,1)-(1,0) = p-(1,1) := by
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    exact h
  have hdiag := matchingHeight_diagonal M p
  have htwo : M.val (blackVertex p) = 2 := by
    by_contra hne
    have hne' : M.val (blackVertex p) ≠ 2 := by
      intro h
      exact hne h
    rw [if_neg hne'] at hdiag
    omega
  exact ⟨htwo, hzero, hone⟩

/-- If two aligned heights differ at finitely many sites and the target down-set has
missing cubes, a minimal missing cube exposes a legal upward flip. -/
theorem exists_upFlip_site_of_finite_heightDifference
    (M N : PlaneHoneycombMatching) (c : ℤ)
    (hfinite : {p : HexCoord |
      shiftedMatchingHeight M c p ≠ matchingHeight N p}.Finite)
    (hne : (matchingHeightDownSet (matchingHeight N) \
      matchingHeightDownSet (shiftedMatchingHeight M c)).Nonempty) :
    ∃ p : HexCoord,
      M.val (blackVertex p) = 2 ∧
      M.val (blackVertex (p-(1,0))) = 0 ∧
      M.val (blackVertex (p-(1,1))) = 1 := by
  let I := matchingHeightDownSet (shiftedMatchingHeight M c)
  let J := matchingHeightDownSet (matchingHeight N)
  have hfinite' : (J \ I).Finite := by
    apply matchingHeightDownSet_sdiff_finite_of_heightDiff_finite
    apply hfinite.subset
    intro p hp
    exact fun h => hp h.symm
  have hJ : CubeDownClosed J := by
    simpa [J, matchingHeightDownSet, shiftedMatchingHeight] using
      matchingHeightDownSet_cubeDownClosed N 0
  obtain ⟨cube, hcube, hpred⟩ := exists_minimal_missing_cube_of_finite_downSetDifference
    hJ hfinite' hne
  have hnotI : cube ∉ I := (Set.mem_sdiff cube).mp hcube |>.2
  have hpattern := planeMatching_minimalCube_orientationPattern M c cube
    (by simpa [I] using hnotI)
    (by intro i; simpa [I] using hpred i)
  exact ⟨diagProj cube, hpattern.1, hpattern.2.1, hpattern.2.2⟩

/-- A maximal cube sits at the top level of its diagonal fiber. -/
theorem planeMatching_maximalCube_level (M : PlaneHoneycombMatching) (c : ℤ)
    (cube : ℤ × ℤ × ℤ)
    (hcube : cube ∈ matchingHeightDownSet (shiftedMatchingHeight M c))
    (hmax : ∀ i : Fin 3,
      cube + TiltedIsing.unitVec i ∉ matchingHeightDownSet (shiftedMatchingHeight M c)) :
    cube.2.2 = shiftedMatchingHeight M c (diagProj cube) := by
  rcases cube with ⟨x,⟨y,k⟩⟩
  let p : HexCoord := (x-k,y-k)
  have hcube' : k ≤ matchingHeight M p + c := by
    simpa [p, matchingHeightDownSet, shiftedMatchingHeight, diagProj] using hcube
  have hmax₀ : matchingHeight M (p+(1,0)) + c < k := by
    have h := hmax 0
    simp [p, matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec] at h
    have hcoord : (x+1-k,y-k) = p+(1,0) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    omega
  have heast := matchingHeight_east M p
  have hcoord : p+(1,0) = (x+1-k,y-k) := by
    dsimp [p]
    ext <;> simp <;> ring_nf
  rw [hcoord] at heast
  rw [hcoord] at hmax₀
  have hb : -1 ≤ matchingEastStep M p ∧ matchingEastStep M p ≤ 0 := by
    unfold matchingEastStep
    split_ifs <;> norm_num
  have hlevel : k = matchingHeight M p + c := by omega
  simpa [shiftedMatchingHeight, diagProj, p] using hlevel

/-- A selected maximal excess cube gives both a legal reverse flip and a strict
positive height difference at its projected face. -/
theorem exists_downFlip_site_with_height
    (M N : PlaneHoneycombMatching) (c : ℤ)
    (hfinite : {p : HexCoord |
      shiftedMatchingHeight M c p ≠ matchingHeight N p}.Finite)
    (hne : (matchingHeightDownSet (shiftedMatchingHeight M c) \
      matchingHeightDownSet (matchingHeight N)).Nonempty) :
    ∃ p : HexCoord,
      M.val (blackVertex p) = 0 ∧
      M.val (blackVertex (p-(1,0))) = 1 ∧
      M.val (blackVertex (p-(1,1))) = 2 ∧
      matchingHeight N p < shiftedMatchingHeight M c p := by
  let I := matchingHeightDownSet (shiftedMatchingHeight M c)
  let J := matchingHeightDownSet (matchingHeight N)
  have hfinite' : (I \ J).Finite := by
    exact matchingHeightDownSet_sdiff_finite_of_heightDiff_finite
      (shiftedMatchingHeight M c) (matchingHeight N) hfinite
  have hJ : CubeDownClosed J := by
    simpa [J, matchingHeightDownSet, shiftedMatchingHeight] using
      matchingHeightDownSet_cubeDownClosed N 0
  obtain ⟨cube, hcube, hmax⟩ := exists_maximal_cube_of_finite_downSetDifference
    hJ hfinite' hne
  have hcI : cube ∈ I := (Set.mem_sdiff cube).mp hcube |>.1
  have hpattern := planeMatching_maximalCube_orientationPattern M c cube
    (by simpa [I] using hcI) (by simpa [I] using hmax)
  have hlevel := planeMatching_maximalCube_level M c cube
    (by simpa [I] using hcI) (by simpa [I] using hmax)
  let p := diagProj cube
  have hnotJ : cube ∉ J := (Set.mem_sdiff cube).mp hcube |>.2
  have hheightN : ¬ cube.2.2 ≤ matchingHeight N p := by
    simpa [J, matchingHeightDownSet, p] using hnotJ
  have hpos : matchingHeight N p < shiftedMatchingHeight M c p := by
    rw [← hlevel]
    exact lt_of_not_ge hheightN
  exact ⟨p, hpattern.1, hpattern.2.1, hpattern.2.2, hpos⟩

/-- A selected minimal missing cube gives both a legal upward flip and a strict
negative height difference at its projected face. -/
theorem exists_upFlip_site_with_height
    (M N : PlaneHoneycombMatching) (c : ℤ)
    (hfinite : {p : HexCoord |
      shiftedMatchingHeight M c p ≠ matchingHeight N p}.Finite)
    (hne : (matchingHeightDownSet (matchingHeight N) \
      matchingHeightDownSet (shiftedMatchingHeight M c)).Nonempty) :
    ∃ p : HexCoord,
      M.val (blackVertex p) = 2 ∧
      M.val (blackVertex (p-(1,0))) = 0 ∧
      M.val (blackVertex (p-(1,1))) = 1 ∧
      shiftedMatchingHeight M c p < matchingHeight N p := by
  let I := matchingHeightDownSet (shiftedMatchingHeight M c)
  let J := matchingHeightDownSet (matchingHeight N)
  have hfinite' : (J \ I).Finite := by
    apply matchingHeightDownSet_sdiff_finite_of_heightDiff_finite
    apply hfinite.subset
    intro p hp
    exact fun h => hp h.symm
  have hJ : CubeDownClosed J := by
    simpa [J, matchingHeightDownSet, shiftedMatchingHeight] using
      matchingHeightDownSet_cubeDownClosed N 0
  obtain ⟨cube, hcube, hpred⟩ := exists_minimal_missing_cube_of_finite_downSetDifference
    hJ hfinite' hne
  have hnotI : cube ∉ I := (Set.mem_sdiff cube).mp hcube |>.2
  have hpattern := planeMatching_minimalCube_orientationPattern M c cube
    (by simpa [I] using hnotI)
    (by intro i; simpa [I] using hpred i)
  let p := diagProj cube
  have hnotHeight : ¬ cube.2.2 ≤ shiftedMatchingHeight M c p := by
    simpa [I, matchingHeightDownSet, p] using hnotI
  have hheightN : cube.2.2 ≤ matchingHeight N p := by
    exact (Set.mem_sdiff cube).mp hcube |>.1
  have hneg : shiftedMatchingHeight M c p < matchingHeight N p := by omega
  exact ⟨p, hpattern.1, hpattern.2.1, hpattern.2.2, hneg⟩

/-- A minimal missing cube is exactly one level above the current height in its
diagonal fiber. -/
theorem planeMatching_minimalCube_level (M : PlaneHoneycombMatching) (c : ℤ)
    (cube : ℤ × ℤ × ℤ)
    (hnot : cube ∉ matchingHeightDownSet (shiftedMatchingHeight M c))
    (hpred : ∀ i : Fin 3,
      cube - TiltedIsing.unitVec i ∈ matchingHeightDownSet (shiftedMatchingHeight M c)) :
    cube.2.2 = shiftedMatchingHeight M c (diagProj cube) + 1 := by
  rcases cube with ⟨x,⟨y,k⟩⟩
  let p : HexCoord := (x-k,y-k)
  have hproj : diagProj (x,y,k) = p := by simp [diagProj, p]
  have hnot' : matchingHeight M p + c < k := by
    have h := hnot
    simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj, p] at h
    omega
  have hpred₀ : k ≤ matchingHeight M (p-(1,0)) + c := by
    have h := hpred 0
    simp [matchingHeightDownSet, shiftedMatchingHeight, diagProj,
      TiltedIsing.unitVec, p] at h
    have hcoord : (x-1-k,y-k) = p-(1,0) := by
      dsimp [p]
      ext <;> simp <;> ring_nf
    rw [hcoord] at h
    exact h
  have heast := matchingHeight_east M (p-(1,0))
  have hcoord : p-(1,0)+(1,0) = p := by ext <;> simp <;> ring
  rw [hcoord] at heast
  have hb : -1 ≤ matchingEastStep M (p-(1,0)) ∧
      matchingEastStep M (p-(1,0)) ≤ 0 := by
    unfold matchingEastStep
    split_ifs <;> norm_num
  have hlevel : k = matchingHeight M p + c + 1 := by omega
  simpa [shiftedMatchingHeight, diagProj, p] using hlevel

/-- The finite `ℓ¹` distance between two height functions, measured on a carrier
containing their disagreement. -/
@[expose] def planeHeightDistanceOn (S : Finset HexCoord)
    (H K : HexCoord → ℤ) : ℕ :=
  ∑ p ∈ S, Int.natAbs (H p - K p)

/-- Lowering one height at a site where it is above the target decreases the finite
height distance by exactly one. -/
theorem planeHeightDistanceOn_remove_one (S : Finset HexCoord)
    (H H' K : HexCoord → ℤ) (p : HexCoord) (hp : p ∈ S)
    (hpos : K p < H p) (hupdate : H' p = H p - 1)
    (hother : ∀ q, q ≠ p → H' q = H q) :
    planeHeightDistanceOn S H' K + 1 = planeHeightDistanceOn S H K := by
  unfold planeHeightDistanceOn
  rw [← Finset.add_sum_erase S (fun q => Int.natAbs (H' q - K q)) hp,
    ← Finset.add_sum_erase S (fun q => Int.natAbs (H q - K q)) hp]
  have hterm : Int.natAbs (H' p - K p) + 1 = Int.natAbs (H p - K p) := by
    have htermInt : (Int.natAbs (H' p - K p) : ℤ) + 1 =
        (Int.natAbs (H p - K p) : ℤ) := by
      rw [hupdate, Int.natAbs_of_nonneg (by omega : 0 ≤ H p - 1 - K p),
        Int.natAbs_of_nonneg (by omega : 0 ≤ H p - K p)]
      omega
    exact_mod_cast htermInt
  have hrest : (∑ q ∈ S.erase p, Int.natAbs (H' q - K q)) =
      ∑ q ∈ S.erase p, Int.natAbs (H q - K q) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hother q (Finset.mem_erase.mp hq).1]
  omega

/-- Raising one height at a site where it is below the target decreases the finite
height distance by exactly one. -/
theorem planeHeightDistanceOn_add_one (S : Finset HexCoord)
    (H H' K : HexCoord → ℤ) (p : HexCoord) (hp : p ∈ S)
    (hneg : H p < K p) (hupdate : H' p = H p + 1)
    (hother : ∀ q, q ≠ p → H' q = H q) :
    planeHeightDistanceOn S H' K + 1 = planeHeightDistanceOn S H K := by
  unfold planeHeightDistanceOn
  rw [← Finset.add_sum_erase S (fun q => Int.natAbs (H' q - K q)) hp,
    ← Finset.add_sum_erase S (fun q => Int.natAbs (H q - K q)) hp]
  have hterm : Int.natAbs (H' p - K p) + 1 = Int.natAbs (H p - K p) := by
    have htermInt : (Int.natAbs (H' p - K p) : ℤ) + 1 =
        (Int.natAbs (H p - K p) : ℤ) := by
      rw [hupdate]
      rw [show H p + 1 - K p = -(K p - H p - 1) by omega]
      rw [show H p - K p = -(K p - H p) by omega]
      rw [Int.natAbs_neg, Int.natAbs_neg]
      rw [Int.natAbs_of_nonneg (by omega : 0 ≤ K p - H p - 1),
        Int.natAbs_of_nonneg (by omega : 0 ≤ K p - H p)]
      omega
    exact_mod_cast htermInt
  have hrest : (∑ q ∈ S.erase p, Int.natAbs (H' q - K q)) =
      ∑ q ∈ S.erase p, Int.natAbs (H q - K q) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hother q (Finset.mem_erase.mp hq).1]
  omega

/-- The root correction in the integrated height formula makes an upward face flip
exactly a one-cube addition to the fixed aligned height. -/
theorem planeMatchingAddCubeFlip_shiftedHeight (M : PlaneHoneycombMatching)
    (p q : HexCoord) (c : ℤ) (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    shiftedMatchingHeight (planeMatchingAddCubeFlip M p h₀ h₁ h₂)
        (c + planeCubeHeightIndicator p (0,0)) q =
      shiftedMatchingHeight M c q + planeCubeHeightIndicator p q := by
  rw [shiftedMatchingHeight, planeMatchingAddCubeFlip_height M p q h₀ h₁ h₂,
    shiftedMatchingHeight]
  have hzero : ((0,0) : HexCoord) = 0 := by ext <;> simp
  have hroot : planeCubeHeightIndicator p (0,0) = planeCubeHeightIndicator p 0 := by
    simp [planeCubeHeightIndicator, hzero]
  rw [hroot]
  ring

/-- The root correction in the integrated height formula makes a reverse face flip
exactly a one-cube removal from the fixed aligned height. -/
theorem planeMatchingRemoveCubeFlip_shiftedHeight (M : PlaneHoneycombMatching)
    (p q : HexCoord) (c : ℤ) (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) :
    shiftedMatchingHeight (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂)
        (c - planeCubeHeightIndicator p (0,0)) q =
      shiftedMatchingHeight M c q - planeCubeHeightIndicator p q := by
  rw [shiftedMatchingHeight, planeMatchingRemoveCubeFlip_height M p q h₀ h₁ h₂,
    shiftedMatchingHeight]
  have hzero : ((0,0) : HexCoord) = 0 := by ext <;> simp
  have hroot : planeCubeHeightIndicator p (0,0) = planeCubeHeightIndicator p 0 := by
    simp [planeCubeHeightIndicator, hzero]
  rw [hroot]
  ring

/-- A strict pointwise height inequality produces a cube in the corresponding
one-sided down-set difference. -/
theorem planeHeightDownSet_sdiff_nonempty_of_lt (H K : HexCoord → ℤ)
    (p : HexCoord) (hlt : K p < H p) :
    (matchingHeightDownSet H \ matchingHeightDownSet K).Nonempty := by
  let k := K p + 1
  let cube := (p.1+k, p.2+k, k)
  have hproj : diagProj cube = p := by
    dsimp [cube, diagProj, k]
    ext <;> simp <;> omega
  refine ⟨cube, ?_⟩
  simp only [Set.mem_sdiff, matchingHeightDownSet, Set.mem_setOf_eq]
  constructor
  · rw [hproj]
    dsimp [cube, k]
    omega
  · rw [hproj]
    dsimp [cube, k]
    omega

/-- A strict height inequality in the opposite direction produces a cube in the
opposite one-sided down-set difference. -/
theorem planeHeightDownSet_reverse_sdiff_nonempty_of_lt (H K : HexCoord → ℤ)
    (p : HexCoord) (hlt : H p < K p) :
    (matchingHeightDownSet K \ matchingHeightDownSet H).Nonempty := by
  exact planeHeightDownSet_sdiff_nonempty_of_lt K H p hlt

/-- A one-site lowering cannot create height disagreement outside the previous
disagreement support. -/
theorem planeHeightDiff_finite_after_remove {H H' K : HexCoord → ℤ}
    (hfinite : {q : HexCoord | H q ≠ K q}.Finite) (p : HexCoord)
    (hpos : K p < H p) (hupdate : H' p = H p - 1)
    (hother : ∀ q, q ≠ p → H' q = H q) :
    {q : HexCoord | H' q ≠ K q}.Finite := by
  apply hfinite.subset
  intro q hq
  change H' q ≠ K q at hq
  by_contra hOld
  have heq : H q = K q := by simpa using hOld
  by_cases hqp : q = p
  · subst q
    rw [hupdate] at hq
    omega
  · rw [hother q hqp] at hq
    exact hq heq

/-- A one-site raising cannot create height disagreement outside the previous
disagreement support. -/
theorem planeHeightDiff_finite_after_add {H H' K : HexCoord → ℤ}
    (hfinite : {q : HexCoord | H q ≠ K q}.Finite) (p : HexCoord)
    (hneg : H p < K p) (hupdate : H' p = H p + 1)
    (hother : ∀ q, q ≠ p → H' q = H q) :
    {q : HexCoord | H' q ≠ K q}.Finite := by
  apply hfinite.subset
  intro q hq
  change H' q ≠ K q at hq
  by_contra hOld
  have heq : H q = K q := by simpa using hOld
  by_cases hqp : q = p
  · subst q
    rw [hupdate] at hq
    omega
  · rw [hother q hqp] at hq
    exact hq heq

/-- If a finite aligned-height distance is nonzero, a legal face flip decreases it
by one and preserves finite disagreement with the target. The offset is adjusted by
the root correction so the change remains a single cube in the down-set. -/
theorem planeMatching_exists_distanceReducingFlip
    (M N : PlaneHoneycombMatching) (c : ℤ) (S : Finset HexCoord)
    (hsupport : ∀ q, shiftedMatchingHeight M c q ≠ matchingHeight N q → q ∈ S)
    (hD : planeHeightDistanceOn S (shiftedMatchingHeight M c) (matchingHeight N) ≠ 0) :
    (∃ p h₀ h₁ h₂,
      shiftedMatchingHeight M c p > matchingHeight N p ∧
      planeHeightDistanceOn S
          (shiftedMatchingHeight
            (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂)
            (c - planeCubeHeightIndicator p (0,0))) (matchingHeight N) + 1 =
        planeHeightDistanceOn S (shiftedMatchingHeight M c) (matchingHeight N) ∧
      {q | shiftedMatchingHeight
          (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂)
            (c - planeCubeHeightIndicator p (0,0)) q ≠ matchingHeight N q}.Finite) ∨
    (∃ p h₀ h₁ h₂,
      shiftedMatchingHeight M c p < matchingHeight N p ∧
      planeHeightDistanceOn S
          (shiftedMatchingHeight
            (planeMatchingAddCubeFlip M p h₀ h₁ h₂)
            (c + planeCubeHeightIndicator p (0,0))) (matchingHeight N) + 1 =
        planeHeightDistanceOn S (shiftedMatchingHeight M c) (matchingHeight N) ∧
      {q | shiftedMatchingHeight
          (planeMatchingAddCubeFlip M p h₀ h₁ h₂)
            (c + planeCubeHeightIndicator p (0,0)) q ≠ matchingHeight N q}.Finite) := by
  classical
  have hfinite : {q : HexCoord |
      shiftedMatchingHeight M c q ≠ matchingHeight N q}.Finite :=
    S.finite_toSet.subset hsupport
  have hsome : ∃ q ∈ S,
      shiftedMatchingHeight M c q ≠ matchingHeight N q := by
    by_contra h
    have hall : ∀ q ∈ S,
        shiftedMatchingHeight M c q = matchingHeight N q := by
      intro q hq
      by_contra hne
      exact h ⟨q, hq, hne⟩
    have hsum : planeHeightDistanceOn S
        (shiftedMatchingHeight M c) (matchingHeight N) = 0 := by
      unfold planeHeightDistanceOn
      apply Finset.sum_eq_zero
      intro q hq
      simp [hall q hq]
    exact hD hsum
  obtain ⟨q, hqS, hqdiff⟩ := hsome
  rcases lt_or_gt_of_ne hqdiff.symm with hlt | hgt
  · have hne : (matchingHeightDownSet (shiftedMatchingHeight M c) \
        matchingHeightDownSet (matchingHeight N)).Nonempty :=
      planeHeightDownSet_sdiff_nonempty_of_lt _ _ q hlt
    obtain ⟨p, h₀, h₁, h₂, hpos⟩ :=
      exists_downFlip_site_with_height M N c hfinite hne
    have hpS : p ∈ S := hsupport p (ne_of_gt hpos)
    let M' := planeMatchingRemoveCubeFlip M p h₀ h₁ h₂
    let c' := c - planeCubeHeightIndicator p (0,0)
    have hupdate : shiftedMatchingHeight M' c' p =
        shiftedMatchingHeight M c p - 1 := by
      rw [show M' = planeMatchingRemoveCubeFlip M p h₀ h₁ h₂ by rfl,
        show c' = c - planeCubeHeightIndicator p (0,0) by rfl,
        planeMatchingRemoveCubeFlip_shiftedHeight]
      simp [planeCubeHeightIndicator]
    have hother : ∀ r, r ≠ p → shiftedMatchingHeight M' c' r =
        shiftedMatchingHeight M c r := by
      intro r hr
      rw [show M' = planeMatchingRemoveCubeFlip M p h₀ h₁ h₂ by rfl,
        show c' = c - planeCubeHeightIndicator p (0,0) by rfl,
        planeMatchingRemoveCubeFlip_shiftedHeight]
      simp [planeCubeHeightIndicator, hr]
    refine Or.inl ⟨p, h₀, h₁, h₂, hpos, ?_, ?_⟩
    · exact planeHeightDistanceOn_remove_one S
        (shiftedMatchingHeight M c) (shiftedMatchingHeight M' c')
        (matchingHeight N) p hpS hpos hupdate hother
    · exact planeHeightDiff_finite_after_remove hfinite p hpos hupdate hother
  · have hne : (matchingHeightDownSet (matchingHeight N) \
        matchingHeightDownSet (shiftedMatchingHeight M c)).Nonempty :=
      planeHeightDownSet_reverse_sdiff_nonempty_of_lt _ _ q hgt
    obtain ⟨p, h₀, h₁, h₂, hneg⟩ :=
      exists_upFlip_site_with_height M N c hfinite hne
    have hpS : p ∈ S := hsupport p (ne_of_lt hneg)
    let M' := planeMatchingAddCubeFlip M p h₀ h₁ h₂
    let c' := c + planeCubeHeightIndicator p (0,0)
    have hupdate : shiftedMatchingHeight M' c' p =
        shiftedMatchingHeight M c p + 1 := by
      rw [show M' = planeMatchingAddCubeFlip M p h₀ h₁ h₂ by rfl,
        show c' = c + planeCubeHeightIndicator p (0,0) by rfl,
        planeMatchingAddCubeFlip_shiftedHeight]
      simp [planeCubeHeightIndicator]
    have hother : ∀ r, r ≠ p → shiftedMatchingHeight M' c' r =
        shiftedMatchingHeight M c r := by
      intro r hr
      rw [show M' = planeMatchingAddCubeFlip M p h₀ h₁ h₂ by rfl,
        show c' = c + planeCubeHeightIndicator p (0,0) by rfl,
        planeMatchingAddCubeFlip_shiftedHeight]
      simp [planeCubeHeightIndicator, hr]
    refine Or.inr ⟨p, h₀, h₁, h₂, hneg, ?_, ?_⟩
    · exact planeHeightDistanceOn_add_one S
        (shiftedMatchingHeight M c) (shiftedMatchingHeight M' c')
        (matchingHeight N) p hpS hneg hupdate hother
    · exact planeHeightDiff_finite_after_add hfinite p hneg hupdate hother

end TiltedIsing.Impl.Lozenge

end

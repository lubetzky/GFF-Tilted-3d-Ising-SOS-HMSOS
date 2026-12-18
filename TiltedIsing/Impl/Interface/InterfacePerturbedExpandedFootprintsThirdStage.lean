-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsConnectedness

/-! # First-exit geometry for the third interface step

The torus no-bubble paths reduce the third-stage attachment to a star-adjacent exit pair.
This module develops the local face-route geometry for that pair (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

/-- Coordinate steps of length one are precisely cube face adjacency. -/
private theorem interfaceCubeFaceAdjacent_x (x x' y z : ℤ)
    (h : x' = x + 1 ∨ x = x' + 1) :
    interfaceCubeFaceAdjacent (x, y, z) (x', y, z) := by
  rcases h with h | h
  · exact ⟨0, Or.inl (by simp [TiltedIsing.unitVec, Prod.add_def, h])⟩
  · exact ⟨0, Or.inr (by simp [TiltedIsing.unitVec, Prod.add_def, h])⟩

private theorem interfaceCubeFaceAdjacent_y (x y y' z : ℤ)
    (h : y' = y + 1 ∨ y = y' + 1) :
    interfaceCubeFaceAdjacent (x, y, z) (x, y', z) := by
  rcases h with h | h
  · exact ⟨1, Or.inl (by simp [TiltedIsing.unitVec, Prod.add_def, h])⟩
  · exact ⟨1, Or.inr (by simp [TiltedIsing.unitVec, Prod.add_def, h])⟩

private theorem interfaceCubeFaceAdjacent_z (x y z z' : ℤ)
    (h : z' = z + 1 ∨ z = z' + 1) :
    interfaceCubeFaceAdjacent (x, y, z) (x, y, z') := by
  rcases h with h | h
  · exact ⟨2, Or.inl (by simp [TiltedIsing.unitVec, Prod.add_def, h])⟩
  · exact ⟨2, Or.inr (by simp [TiltedIsing.unitVec, Prod.add_def, h])⟩

/-- A face-or-edge neighboring pair can be joined by at most two face steps. -/
theorem interfaceStarAdj_facePath {c d : Cube} (h : TiltedIsing.StarAdj c d) :
    interfaceCubeFaceAdjacent c d ∨
      ∃ m, interfaceCubeFaceAdjacent c m ∧ interfaceCubeFaceAdjacent m d := by
  rcases c with ⟨cx, cy, cz⟩
  rcases d with ⟨dx, dy, dz⟩
  change (cx, cy, cz) ≠ (dx, dy, dz) ∧
    (cx - dx) ^ 2 + (cy - dy) ^ 2 + (cz - dz) ^ 2 ≤ 2 at h
  have hx2 : (cx - dx) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (cy - dy), sq_nonneg (cz - dz)]
  have hy2 : (cy - dy) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (cx - dx), sq_nonneg (cz - dz)]
  have hz2 : (cz - dz) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (cx - dx), sq_nonneg (cy - dy)]
  have hxBound : -1 ≤ cx - dx ∧ cx - dx ≤ 1 := by
    have hlt : cx - dx < 2 := by nlinarith [hx2]
    have hgt : -2 < cx - dx := by nlinarith [hx2]
    omega
  have hyBound : -1 ≤ cy - dy ∧ cy - dy ≤ 1 := by
    have hlt : cy - dy < 2 := by nlinarith [hy2]
    have hgt : -2 < cy - dy := by nlinarith [hy2]
    omega
  have hzBound : -1 ≤ cz - dz ∧ cz - dz ≤ 1 := by
    have hlt : cz - dz < 2 := by nlinarith [hz2]
    have hgt : -2 < cz - dz := by nlinarith [hz2]
    omega
  have hxd (hne : cx ≠ dx) : dx = cx + 1 ∨ cx = dx + 1 := by omega
  have hyd (hne : cy ≠ dy) : dy = cy + 1 ∨ cy = dy + 1 := by omega
  have hzd (hne : cz ≠ dz) : dz = cz + 1 ∨ cz = dz + 1 := by omega
  by_cases hx : cx = dx <;> by_cases hy : cy = dy <;> by_cases hz : cz = dz
  · exact False.elim (h.1 (Prod.ext hx (Prod.ext hy hz)))
  · exact Or.inl (by simpa [hx, hy] using interfaceCubeFaceAdjacent_z cx cy cz dz (hzd hz))
  · exact Or.inl (by simpa [hx, hz] using interfaceCubeFaceAdjacent_y cx cy dy cz (hyd hy))
  · exact Or.inr ⟨(cx, dy, cz),
      (by simpa [hx] using interfaceCubeFaceAdjacent_y cx cy dy cz (hyd hy)),
      (by simpa [hx, hz] using interfaceCubeFaceAdjacent_z cx dy cz dz (hzd hz))⟩
  · exact Or.inl (by simpa [hy, hz] using interfaceCubeFaceAdjacent_x cx dx cy cz (hxd hx))
  · exact Or.inr ⟨(dx, cy, cz),
      (by simpa [hy] using interfaceCubeFaceAdjacent_x cx dx cy cz (hxd hx)),
      (by simpa [hy, hz] using interfaceCubeFaceAdjacent_z dx cy cz dz (hzd hz))⟩
  · exact Or.inr ⟨(dx, cy, cz),
      (by simpa [hy] using interfaceCubeFaceAdjacent_x cx dx cy cz (hxd hx)),
      (by simpa [hz] using interfaceCubeFaceAdjacent_y dx cy dy cz (hyd hy))⟩
  · have hxy : 1 ≤ (cx - dx) ^ 2 := by
      have hne : cx - dx ≠ 0 := sub_ne_zero.mpr hx
      nlinarith [sq_pos_of_ne_zero hne]
    have hyy : 1 ≤ (cy - dy) ^ 2 := by
      have hne : cy - dy ≠ 0 := sub_ne_zero.mpr hy
      nlinarith [sq_pos_of_ne_zero hne]
    have hzz : 1 ≤ (cz - dz) ^ 2 := by
      have hne : cz - dz ≠ 0 := sub_ne_zero.mpr hz
      nlinarith [sq_pos_of_ne_zero hne]
    exact False.elim (by nlinarith [h.2, hxy, hyy, hzz])

/-- A face step records its axis and which cube contributes the positive face. -/
private def interfaceCubeFaceStepData (c d : Cube) (i : Fin 3) (si : Bool) : Prop :=
  if si then d = c + TiltedIsing.unitVec i else c = d + TiltedIsing.unitVec i

private theorem interfaceCubeFaceAdjacent_stepData {c d : Cube}
    (h : interfaceCubeFaceAdjacent c d) :
    ∃ i : Fin 3, ∃ si : Bool, interfaceCubeFaceStepData c d i si := by
  obtain ⟨i, hd | hc⟩ := h
  · exact ⟨i, true, by simpa [interfaceCubeFaceStepData] using hd⟩
  · exact ⟨i, false, by simpa [interfaceCubeFaceStepData] using hc⟩

private theorem interfaceCubeFaceStep_bond {c d : Cube} {i : Fin 3} {si : Bool}
    (h : interfaceCubeFaceStepData c d i si) :
    cubeBoundaryBond c (i, si) = cubeBoundaryBond d (i, !si) := by
  cases si
  · change c = d + TiltedIsing.unitVec i at h
    subst c
    simp [cubeBoundaryBond, TiltedIsing.unitVec]
  · change d = c + TiltedIsing.unitVec i at h
    subst d
    simp [cubeBoundaryBond, TiltedIsing.unitVec]

private theorem interfaceCubeFaceStep_changedBond {c d : Cube} {i : Fin 3} {si : Bool}
    (S : Cube → Bool) (h : interfaceCubeFaceStepData c d i si) (hspin : S c ≠ S d) :
    IsReferencePlaquette S (cubeBoundaryBond c (i, si)) := by
  cases si
  · change c = d + TiltedIsing.unitVec i at h
    subst c
    simpa [IsReferencePlaquette, cubeBoundaryBond, TiltedIsing.unitVec] using hspin.symm
  · change d = c + TiltedIsing.unitVec i at h
    subst d
    simpa [IsReferencePlaquette, cubeBoundaryBond, TiltedIsing.unitVec] using hspin

private theorem interfaceTwoFaceStep_axesNe {c m d : Cube} {i j : Fin 3}
    {si sj : Bool} (hstar : TiltedIsing.StarAdj c d)
    (hcm : interfaceCubeFaceStepData c m i si)
    (hmd : interfaceCubeFaceStepData m d j sj) : i ≠ j := by
  rcases c with ⟨cx, cy, cz⟩
  rcases m with ⟨mx, my, mz⟩
  rcases d with ⟨dx, dy, dz⟩
  change (cx, cy, cz) ≠ (dx, dy, dz) ∧
    (cx - dx) ^ 2 + (cy - dy) ^ 2 + (cz - dz) ^ 2 ≤ 2 at hstar
  intro hij
  subst j
  cases si <;> cases sj
  · fin_cases i <;> simp [interfaceCubeFaceStepData, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals simp_all [Prod.mk.injEq]; nlinarith [hstar.2]
  · fin_cases i <;> simp [interfaceCubeFaceStepData, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals exact False.elim (hstar.1 (by ext <;> simp_all))
  · fin_cases i <;> simp [interfaceCubeFaceStepData, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals exact False.elim (hstar.1 (by ext <;> simp_all))
  · fin_cases i <;> simp [interfaceCubeFaceStepData, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals simp_all [Prod.mk.injEq]; nlinarith [hstar.2]

private theorem interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles
    (c : Cube) (face : Fin 3 × Bool) :
    projectedPlaquetteTriangles (cubeBoundaryBond c face) ⊆ cubeProjectionTriangles c := by
  intro v hv
  simp only [cubeProjectionTriangles, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨face, hv⟩

private theorem interfaceCubeFaceStep_columnDistance {c d : Cube} {i : Fin 3} {si : Bool}
    (h : interfaceCubeFaceStepData c d i si) :
    sqStarDist (squareOfCube c) (squareOfCube d) ≤ 1 := by
  cases si
  · change c = d + TiltedIsing.unitVec i at h
    subst c
    fin_cases i <;>
      simp [sqStarDist_eq_supDist, squareOfCube, TiltedIsing.unitVec, Prod.add_def] <;>
      norm_num
  · change d = c + TiltedIsing.unitVec i at h
    subst d
    fin_cases i <;>
      simp [sqStarDist_eq_supDist, squareOfCube, TiltedIsing.unitVec, Prod.add_def] <;>
      norm_num

private theorem interfaceSqStarDist_comm (a b : Square) :
    sqStarDist a b = sqStarDist b a := by
  rw [sqStarDist_eq_supDist, sqStarDist_eq_supDist]
  have h₁ : Int.natAbs (a.1 - b.1) = Int.natAbs (b.1 - a.1) := by
    rw [show b.1 - a.1 = -(a.1 - b.1) by omega, Int.natAbs_neg]
  have h₂ : Int.natAbs (a.2 - b.2) = Int.natAbs (b.2 - a.2) := by
    rw [show b.2 - a.2 = -(a.2 - b.2) by omega, Int.natAbs_neg]
  rw [h₁, h₂]

private theorem interfaceSqStarDist_twoSteps {a b c : Square}
    (hab : sqStarDist a b ≤ 1) (hbc : sqStarDist b c ≤ 1) :
    sqStarDist a c ≤ 2 := by
  rw [sqStarDist_eq_supDist] at hab hbc ⊢
  have ha₁ : (a.1 - b.1).natAbs ≤ 1 := le_trans (le_max_left _ _) hab
  have ha₂ : (a.2 - b.2).natAbs ≤ 1 := le_trans (le_max_right _ _) hab
  have hb₁ : (b.1 - c.1).natAbs ≤ 1 := le_trans (le_max_left _ _) hbc
  have hb₂ : (b.2 - c.2).natAbs ≤ 1 := le_trans (le_max_right _ _) hbc
  have hc₁ : (a.1 - c.1).natAbs ≤ 2 := by
    calc
      _ = ((a.1 - b.1) + (b.1 - c.1)).natAbs := by congr 1 <;> ring
      _ ≤ (a.1 - b.1).natAbs + (b.1 - c.1).natAbs := Int.natAbs_add_le _ _
      _ ≤ 2 := by omega
  have hc₂ : (a.2 - c.2).natAbs ≤ 2 := by
    calc
      _ = ((a.2 - b.2) + (b.2 - c.2)).natAbs := by congr 1 <;> ring
      _ ≤ (a.2 - b.2).natAbs + (b.2 - c.2).natAbs := Int.natAbs_add_le _ _
      _ ≤ 2 := by omega
  exact max_le hc₁ hc₂

/-- Across a face-or-edge exit, a disagreement plaquette of the sorted reference has projected
triangles that touch the projection of the changed component. The edge case uses one of the two
length-two face routes around the common cube edge (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceStarAdj_boundaryPlaquetteTouch {c d : Cube} {S : Cube → Bool}
    (hstar : TiltedIsing.StarAdj c d) (hspin : S c ≠ S d) :
    ∃ b, IsReferencePlaquette S b ∧
      axisPlanePoint 2 b.1 ∈ nbhd2 {squareOfCube c} ∧
      axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈ nbhd2 {squareOfCube c} ∧
      ∃ x ∈ cubeProjectionTriangles c, ∃ y ∈ projectedPlaquetteTriangles b,
        x = y ∨ honeycomb.Adj x y := by
  rcases interfaceStarAdj_facePath hstar with hface | ⟨m, hcm, hmd⟩
  · obtain ⟨i, si, hstep⟩ := interfaceCubeFaceAdjacent_stepData hface
    let b := cubeBoundaryBond c (i, si)
    have hb : IsReferencePlaquette S b := by
      simpa [b] using interfaceCubeFaceStep_changedBond S hstep hspin
    have hcontact : axisPlanePoint 2 b.1 = squareOfCube c ∨
        axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) = squareOfCube c := by
      cases si
      · change c = d + TiltedIsing.unitVec i at hstep
        subst c
        fin_cases i <;>
          simp [b, cubeBoundaryBond, axisPlanePoint, squareOfCube, TiltedIsing.unitVec]
      · change d = c + TiltedIsing.unitVec i at hstep
        subst d
        fin_cases i <;>
          simp [b, cubeBoundaryBond, axisPlanePoint, squareOfCube, TiltedIsing.unitVec]
    have hcolumns := axisBondColumns_mem_nbhd2 2 {squareOfCube c} b (by
      rcases hcontact with h | h
      · left
        simp [h]
      · right
        simp [h])
    let v := (plaquetteEdge b.1 b.2).1
    have hv : v ∈ projectedPlaquetteTriangles b := by simp [v, b, projectedPlaquetteTriangles]
    have hvCube : v ∈ cubeProjectionTriangles c := by
      apply interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles c (i, si)
      simpa [b] using hv
    exact ⟨b, hb, hcolumns.1, hcolumns.2, v, hvCube, v,
      by simpa [b] using hv, Or.inl rfl⟩
  · obtain ⟨i, si, hstep₁⟩ := interfaceCubeFaceAdjacent_stepData hcm
    obtain ⟨j, sj, hstep₂⟩ := interfaceCubeFaceAdjacent_stepData hmd
    have haxes := interfaceTwoFaceStep_axesNe hstar hstep₁ hstep₂
    let b₁ := cubeBoundaryBond c (i, si)
    let b₂ := cubeBoundaryBond m (j, sj)
    have hb₁m : cubeBoundaryBond m (i, !si) = b₁ :=
      (interfaceCubeFaceStep_bond hstep₁).symm
    by_cases hcmSpin : S c = S m
    · have hmdSpin : S m ≠ S d := by
        intro heq
        exact hspin (hcmSpin.trans heq)
      have hb₂ : IsReferencePlaquette S b₂ := by
        simpa [b₂] using interfaceCubeFaceStep_changedBond S hstep₂ hmdSpin
      have hcmDist := interfaceCubeFaceStep_columnDistance hstep₁
      have hmdDist := interfaceCubeFaceStep_columnDistance hstep₂
      have hcdDist := interfaceSqStarDist_twoSteps hcmDist hmdDist
      have hmcDist : sqStarDist (squareOfCube m) (squareOfCube c) ≤ 1 := by
        rw [interfaceSqStarDist_comm]
        exact hcmDist
      have hdcDist : sqStarDist (squareOfCube d) (squareOfCube c) ≤ 2 := by
        rw [interfaceSqStarDist_comm]
        exact hcdDist
      have hleft : axisPlanePoint 2 b₂.1 = squareOfCube m ∨
          axisPlanePoint 2 b₂.1 = squareOfCube d := by
        cases sj
        · change m = d + TiltedIsing.unitVec j at hstep₂
          subst m
          fin_cases j <;> simp [b₂, cubeBoundaryBond, axisPlanePoint, squareOfCube,
            TiltedIsing.unitVec, Prod.add_def]
        · change d = m + TiltedIsing.unitVec j at hstep₂
          subst d
          fin_cases j <;> simp [b₂, cubeBoundaryBond, axisPlanePoint, squareOfCube,
            TiltedIsing.unitVec, Prod.add_def]
      have hright : axisPlanePoint 2 (b₂.1 + TiltedIsing.unitVec b₂.2) =
          squareOfCube m ∨
          axisPlanePoint 2 (b₂.1 + TiltedIsing.unitVec b₂.2) = squareOfCube d := by
        cases sj
        · change m = d + TiltedIsing.unitVec j at hstep₂
          subst m
          fin_cases j <;> simp [b₂, cubeBoundaryBond, axisPlanePoint, squareOfCube,
            TiltedIsing.unitVec, Prod.add_def]
        · change d = m + TiltedIsing.unitVec j at hstep₂
          subst d
          fin_cases j <;> simp [b₂, cubeBoundaryBond, axisPlanePoint, squareOfCube,
            TiltedIsing.unitVec, Prod.add_def]
      have hleftN : axisPlanePoint 2 b₂.1 ∈ nbhd2 {squareOfCube c} := by
        rcases hleft with h | h
        · rw [h]
          exact mem_nbhd2_of_sqStarDist_le (a := squareOfCube c) (by simp)
            (le_trans hmcDist (by norm_num))
        · rw [h]
          exact mem_nbhd2_of_sqStarDist_le (a := squareOfCube c) (by simp) hdcDist
      have hrightN : axisPlanePoint 2 (b₂.1 + TiltedIsing.unitVec b₂.2) ∈
          nbhd2 {squareOfCube c} := by
        rcases hright with h | h
        · rw [h]
          exact mem_nbhd2_of_sqStarDist_le (a := squareOfCube c) (by simp)
            (le_trans hmcDist (by norm_num))
        · rw [h]
          exact mem_nbhd2_of_sqStarDist_le (a := squareOfCube c) (by simp) hdcDist
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        interfaceAdjacentCubeFaces_cross m i j haxes (!si) sj
      have hx' : x ∈ projectedPlaquetteTriangles b₁ := by
        rw [← hb₁m]
        exact hx
      have hxC : x ∈ cubeProjectionTriangles c := by
        apply interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles c (i, si)
        simpa [b₁] using hx'
      have hyB : y ∈ projectedPlaquetteTriangles b₂ := by simpa [b₂] using hy
      exact ⟨b₂, hb₂, hleftN, hrightN, x, hxC, y, hyB, Or.inr hxy⟩
    · have hb₁ : IsReferencePlaquette S b₁ := by
        simpa [b₁] using interfaceCubeFaceStep_changedBond S hstep₁ hcmSpin
      have hcontact : axisPlanePoint 2 b₁.1 = squareOfCube c ∨
          axisPlanePoint 2 (b₁.1 + TiltedIsing.unitVec b₁.2) = squareOfCube c := by
        cases si
        · change c = m + TiltedIsing.unitVec i at hstep₁
          subst c
          fin_cases i <;>
            simp [b₁, cubeBoundaryBond, axisPlanePoint, squareOfCube, TiltedIsing.unitVec]
        · change m = c + TiltedIsing.unitVec i at hstep₁
          subst m
          fin_cases i <;>
            simp [b₁, cubeBoundaryBond, axisPlanePoint, squareOfCube, TiltedIsing.unitVec]
      have hcolumns := axisBondColumns_mem_nbhd2 2 {squareOfCube c} b₁ (by
        rcases hcontact with h | h
        · left
          simp [h]
        · right
          simp [h])
      let v := (plaquetteEdge b₁.1 b₁.2).1
      have hv : v ∈ projectedPlaquetteTriangles b₁ := by
        simp [v, b₁, projectedPlaquetteTriangles]
      have hvC : v ∈ cubeProjectionTriangles c := by
        apply interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles c (i, si)
        simpa [b₁] using hv
      exact ⟨b₁, hb₁, hcolumns.1, hcolumns.2, v, hvC, v,
        by simpa [b₁] using hv, Or.inl rfl⟩

end TiltedIsing.Impl.Interface

end

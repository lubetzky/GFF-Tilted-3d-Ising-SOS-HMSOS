-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
import TiltedIsing.Impl.Interface.GraphSurfacePaths
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Sorted columns at the boundary of a copied auxiliary defect -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- An antitone Boolean column is fixed by its two spins at a dot. -/
theorem antitone_column_of_dot {f : ℤ → Bool} (hf : Antitone f)
    (m : ℤ) (hl : f (m - 1) = true) (hr : f m = false) (k : ℤ) :
    f k = decide (k < m) := by
  by_cases hk : k < m
  · have he := hf (show k ≤ m - 1 by omega)
    rw [hl] at he
    cases h : f k <;> simp_all
    exact (by decide : ¬ ((true : Bool) ≤ false)) he
  · have he := hf (show m ≤ k by omega)
    rw [hr] at he
    cases h : f k <;> simp_all
    exact ((by decide : ¬ ((true : Bool) ≤ false)) he).elim

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Copying an actual third-stage block preserves the entire sorted graph
column at every square of the two-square collar. The dot fixes both
vertical half-lines. This applies even where individual cubes outside the
changed set do not meet the lifted pattern (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_referenceColumns
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylPeriodic (matchingPeriodHom N) S' ∧ CylPeriodic (matchingPeriodHom N) I' ∧
      AntitoneIn 2 S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) S S' ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) I I' ∧
      (∀ c, IsWCube W c → I c ≠ S c →
        ∀ z ∈ nbhd2 {squareOfCube c}, ∀ k : ℤ,
          S' ((z.1, z.2, k) + ((a, a, a) - (b, b, b) : Cube)) = S (z.1, z.2, k)) := by
  intro a b W S I
  obtain ⟨S', I', hS', hI', hSorder, hcopy, hchanges, hSdiff, hIdiff⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy U s B P hP root hM hW N hN height
  refine ⟨S', I', hS', hI', hSorder, hcopy, hchanges, hSdiff, hIdiff, ?_⟩
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  have anchor (x : Cube) (hx : MeetsW W x) : S' (x + (A - D)) = S x := by
    have hx' : MeetsW W (x + A) := by
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, by rwa [hexTri_vertical _ _ (by simp [A, diagProj])]⟩
    have h := (hcopy (x + A) hx').1
    change S' (x + A - D) = S (x + A - A) at h
    rw [add_sub_cancel_right] at h
    simpa only [sub_eq_add_neg, add_assoc] using h
  intro c hc hcChange z hz k
  let H (v : Square) := charge (axisDefectSupport.axisFiber 2 S v)
  have hg : AxisHeightGraph 2 S H := axisHeightGraph_of_antitone 2 S
    B.val.history.lower.finalSos (hasFiberEndsTwo_iff.mpr B.val.history.lower.finalPeriodic.2)
  let q := axisColumnDot 2 z (H z)
  have hq := axisColumnDot_mem 2 S H hg (nbhd2 {squareOfCube c}) z hz
  have hface : ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W :=
    auxiliaryNormalizedBlock_thirdStageCollar_in_lift U s B P root hW hc hcChange q hq
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty q.1
  obtain ⟨j, hj⟩ := face_mem_hexTri q.1.1 q.1.2 v hv
  obtain ⟨j', hj'⟩ := face_mem_hexTri_succ q.1.1 q.1.2 v hv
  have hlow : MeetsW W (z.1, z.2, H z - 1) := ⟨j, hj ▸ hface v hv⟩
  have hhigh : MeetsW W (z.1, z.2, H z) := by
    refine ⟨j', ?_⟩
    have hcube : q.1.1 + TiltedIsing.unitVec q.1.2 = (z.1, z.2, H z) := by
      change axisColumnCube 2 z (H z - 1) + TiltedIsing.unitVec 2 = axisColumnCube 2 z (H z)
      rw [← axisColumnCube_succ]
      congr 1
      omega
    rw [← hcube, ← hj']
    exact hface v hv
  let f (m : ℤ) := S' ((z.1, z.2, m) + (A - D))
  have hf : Antitone f := antitone_int_of_succ_le (by
    intro m
    have he := hSorder ((z.1, z.2, m) + (A - D))
    have hs : stepCube ((z.1, z.2, m) + (A - D)) 2 = (z.1, z.2, m + 1) + (A - D) := by
      ext <;> simp [stepCube, cubeCoord, setCubeCoord, A, D]
      omega
    rwa [hs] at he)
  have hl : f (H z - 1) = true := (anchor _ hlow).trans (by
    rw [show S (z.1, z.2, H z - 1) = decide (H z - 1 < H z) from hg z _]
    simp)
  have hr : f (H z) = false := (anchor _ hhigh).trans (by
    rw [show S (z.1, z.2, H z) = decide (H z < H z) from hg z _]
    simp)
  exact (antitone_column_of_dot hf (H z) hl hr k).trans (hg z k).symm

/-- If a destination period moves a changed column into the collar of an
anchored third-stage change, it also moves the corresponding reference
dot. The period belongs to the common stabilizer and acts identically on
the two cylinders (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdColumnCollar_period_eq
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    {x y : Cube} (hx : IsWCube (P.liftComponent root) x) (hy : IsWCube (P.liftComponent root) y)
    (hxChange : B.val.history.interface x ≠ B.val.history.lower.finalSurface x)
    (hyChange : B.val.history.interface y ≠ B.val.history.lower.finalSurface y)
    (v : Square) (hv : v ∈ nbhd2 {squareOfCube x})
    (d : Λ) (hd : squareOfCube (y + matchingPeriodHom N d) = v) :
    d ∈ P.componentStabilizer root ∧
      matchingPeriodHom (S₀).planeMatching d = matchingPeriodHom N d := by
  obtain ⟨S', I', hS', _, _, _, _, _, _, hcols⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_referenceColumns U s B P hP root hM hW N hN 0
  let S := B.val.history.lower.finalSurface
  let h (v : Square) := charge (axisDefectSupport.axisFiber 2 S v)
  let w := squareOfCube y
  let G := matchingPeriodHom N d
  let a := (0 : ℤ) - matchingHeight (S₀).planeMatching root.val.1
  let b := (0 : ℤ) - matchingHeight N root.val.1
  let t : Cube := (a, a, a) - (b, b, b)
  have hg : AxisHeightGraph 2 S h := axisHeightGraph_of_antitone 2 S B.val.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr B.val.history.lower.finalPeriodic.2)
  have hself (z : Cube) : squareOfCube z ∈ nbhd2 {squareOfCube z} :=
    mem_nbhd2_of_sqStarDist_le (a := squareOfCube z) (by simp) (by simp [sqStarDist_eq_supDist])
  have hxCol (k : ℤ) : S' ((v.1, v.2, k) + t) = decide (k < h v) :=
    (hcols x hx hxChange v hv k).trans (hg v k)
  have hyCol (k : ℤ) : S' ((v.1, v.2, k + G.2.2) + t) = decide (k < h w) := by
    have hcube : (w.1, w.2, k) + t + G = (v.1, v.2, k + G.2.2) + t := by
      have h₁ : w.1 + G.1 = v.1 := congrArg Prod.fst hd
      have h₂ : w.2 + G.2.1 = v.2 := congrArg Prod.snd hd
      rw [add_right_comm _ t G]
      exact congrArg (· + t) (Prod.ext h₁ (Prod.ext h₂ rfl))
    rw [← hcube, hS']
    exact (hcols y hy hyChange w (hself y) k).trans (hg w k)
  have hlo := (hxCol (h w - 1 + G.2.2)).symm.trans (hyCol (h w - 1))
  have hhi := (hxCol (h w + G.2.2)).symm.trans (hyCol (h w))
  have hheight : h v = h w + G.2.2 := by
    have hl : h w - 1 + G.2.2 < h v := by simpa using hlo
    have hr : h v ≤ h w + G.2.2 := by simpa using hhi
    omega
  let q := axisColumnDot 2 w (h w)
  let r := axisColumnDot 2 v (h v)
  have hqr : interfaceTranslateBond G q.1 = r.1 := by
    have h₁ : w.1 + G.1 = v.1 := congrArg Prod.fst hd
    have h₂ : w.2 + G.2.1 = v.2 := congrArg Prod.snd hd
    change (((w.1, w.2, h w - 1) : Cube) + G, (2 : Fin 3)) = ((v.1, v.2, h v - 1), 2)
    exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ (by change h w - 1 + G.2.2 = h v - 1; omega))) rfl
  obtain ⟨u, hu⟩ := projectedPlaquetteTriangles_nonempty q.1
  have huW := auxiliaryNormalizedBlock_thirdStageCollar_in_lift U s B P root hW hy hyChange q
    (axisColumnDot_mem 2 S h hg _ _ (hself y)) u hu
  have hut : translateHex d.val u ∈ projectedPlaquetteTriangles r.1 := by
    change translateHex d.val u ∈ (projectedPlaquetteTriangles r.1 : Set HexVertex)
    rw [← hqr, projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom N d]
    exact ⟨u, hu, rfl⟩
  have hutW := auxiliaryNormalizedBlock_thirdStageCollar_in_lift U s B P root hW hx hxChange r
    (axisColumnDot_mem 2 S h hg _ _ hv) _ hut
  have hstab := mem_componentStabilizer_of_meet P root d.property huW hutW
  exact ⟨hstab, periodMapStabilizer P hP (S₀).planeMatching N hM hN root ⟨d, hstab⟩⟩

/-- Every changed cube in the collar of an anchored third-stage change is
itself in the same lift. The result includes distant transitions on the
same column and changes in nearby columns (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdCollar_change_in_lift
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    {x y : Cube} (hx : IsWCube (P.liftComponent root) x)
    (hxy : squareOfCube y ∈ nbhd2 {squareOfCube x})
    (hxChange : B.val.history.interface x ≠ B.val.history.lower.finalSurface x)
    (hyChange : B.val.history.interface y ≠ B.val.history.lower.finalSurface y) :
    IsWCube (P.liftComponent root) y := by
  let I := B.val.history.interface
  let S := B.val.history.lower.finalSurface
  let G := auxiliaryPeriodMap S₀
  have liftY : ∃ d : Λ, IsWCube (P.liftComponent root) (y + G d) := by
    by_cases h : I y = auxiliaryReference S₀ y
    · obtain ⟨d, hd⟩ := auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
        S (Or.inr (Or.inl rfl)) y (fun he => hyChange (h.trans he.symm)) 0
      change IsWCube (P.liftComponent root) (y + G d + 0) at hd
      exact ⟨d, by simpa only [add_zero] using hd⟩
    · obtain ⟨d, hd⟩ := auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
        I (Or.inr (Or.inr rfl)) y h 0
      change IsWCube (P.liftComponent root) (y + G d + 0) at hd
      exact ⟨d, by simpa only [add_zero] using hd⟩
  obtain ⟨d, hd⟩ := liftY
  have back : y + G d + G (-d) = y := by rw [map_neg, add_neg_cancel_right]
  have hdiff : I (y + G d) ≠ S (y + G d) := fun he => hyChange
    ((B.val.history.interfaceAdmissible.1 d y).symm.trans
      (he.trans (B.val.history.lower.finalPeriodic.1 d y)))
  obtain ⟨hstab, _⟩ := auxiliaryNormalizedBlock_thirdColumnCollar_period_eq U s B P hP root hM hW
    (S₀).planeMatching hM hx hd hxChange hdiff (squareOfCube y) hxy (-d) (by
      change squareOfCube (y + G d + G (-d)) = squareOfCube y
      rw [back])
  intro k
  have hm := (hstab (hexTri (y + G d) k)).mpr (hd k)
  have he : hexTri (y + G d + G (-d)) k = translateHex (-d).val (hexTri (y + G d) k) := by
    rw [hexTri_translate, diagProj_matchingPeriodHom]
  rw [← he, back] at hm
  exact hm

/-- The copy preserves every spin in the two-square collar of a changed
third-stage column. Agreement includes the unchanged gaps between all its
transitions and the exterior columns of the collar (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_collarColumns
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylPeriodic (matchingPeriodHom N) S' ∧ CylPeriodic (matchingPeriodHom N) I' ∧
      AntitoneIn 2 S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) S S' ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) I I' ∧
      (∀ c, IsWCube W c → I c ≠ S c →
        ∀ z ∈ nbhd2 {squareOfCube c}, ∀ k : ℤ,
          S' ((z.1, z.2, k) + ((a, a, a) - (b, b, b) : Cube)) = S (z.1, z.2, k)) ∧
      (∀ c, IsWCube W c → I c ≠ S c → ∀ x, squareOfCube x ∈ nbhd2 {squareOfCube c} →
        I' (x + ((a, a, a) - (b, b, b) : Cube)) = I x) := by
  intro a b W S I
  obtain ⟨S', I', hS', hI', horder, hcopy, hchanges, hSdiff, hIdiff, hcol⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_referenceColumns U s B P hP root hM hW N hN height
  refine ⟨S', I', hS', hI', horder, hcopy, hchanges, hSdiff, hIdiff, hcol, ?_⟩
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let G := matchingPeriodHom N
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have anchor (x : Cube) (hx : IsWCube W x) : I' (x + (A - D)) = I x := by
    have hx' : MeetsW W (x + A) := ⟨0, by rw [hexTri_vertical _ _ hA]; exact hx 0⟩
    have hh := (hcopy (x + A) hx').2
    change I' (x + A - D) = I (x + A - A) at hh
    rw [add_sub_cancel_right] at hh
    simpa only [sub_eq_add_neg, add_assoc] using hh
  intro c hc hci x hxc
  by_cases hxi : I x ≠ S x
  · exact anchor x (auxiliaryNormalizedBlock_thirdCollar_change_in_lift U s B P hP root hM hW
      hc hxc hci hxi)
  have hSx : S' (x + (A - D)) = S x :=
    hcol c hc hci (squareOfCube x) hxc x.2.2
  by_cases h : I' (x + (A - D)) = S' (x + (A - D))
  · exact h.trans (hSx.trans (not_ne_iff.mp hxi).symm)
  have h' : I' (x + A - D) ≠ S' (x + A - D) := by
    simpa only [sub_eq_add_neg, add_assoc] using h
  obtain ⟨d, hd, hdy⟩ := (hchanges (x + A)).mp h'
  let y := x + A - G d - A
  have hya : y + A = x + A - G d := sub_add_cancel _ _
  have hy : IsWCube W y := by
    intro k
    rw [← hexTri_vertical y A hA, hya]
    exact hd k
  have hdy' : y + G d = x := by dsimp [y]; abel
  have hper := (auxiliaryNormalizedBlock_thirdColumnCollar_period_eq U s B P hP root hM hW N hN
    hc hy hci hdy (squareOfCube x) hxc d (by rw [hdy'])).2
  have he : I (y + G d) = I y := by
    change I (y + matchingPeriodHom N d) = I y
    rw [← hper]
    exact B.val.history.interfaceAdmissible.1 d y
  have hperiod : I' (y + (A - D) + G d) = I' (y + (A - D)) := hI' d _
  rw [add_right_comm y (A - D), hdy'] at hperiod
  have hs : I x = I y := by rwa [hdy'] at he
  exact hperiod.trans ((anchor y hy).trans hs.symm)

end
end TiltedIsing.Impl.RG

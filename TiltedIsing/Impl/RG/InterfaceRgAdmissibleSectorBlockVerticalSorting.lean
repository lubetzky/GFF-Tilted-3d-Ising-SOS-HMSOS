-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockColumns
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # The sorting test on copied third-stage changes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- On every column carrying a third-stage change, the actual periodized
copy still sorts to the copied lower graph. The translated fiber has the
same ordered transitions and the charge changes by the common height
offset (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_sorts_on_changedColumns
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
      (∀ x y, squareOfCube x = squareOfCube y → I' y ≠ S' y → tetris 2 I' x = S' x) := by
  intro a b W S I
  obtain ⟨S', I', hS', hI', horder, hcopy, hchanges, hSdiff, hIdiff, hScol, hIcol⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_collarColumns U s B P hP root hM hW N hN height
  refine ⟨S', I', hS', hI', horder, hcopy, hchanges, hSdiff, hIdiff, ?_⟩
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let G := matchingPeriodHom N
  have hA : diagProj A = 0 := by simp [A, diagProj]
  intro x y hxy hy
  have hy' : I' (y + D - D) ≠ S' (y + D - D) := by rwa [add_sub_cancel_right]
  obtain ⟨d, hd, hchange⟩ := (hchanges (y + D)).mp hy'
  let c := y + D - G d - A
  let t := A - D + G d
  have hc' : c + A = y + D - G d := sub_add_cancel _ _
  have hc : IsWCube W c := by
    intro k
    rw [← hexTri_vertical c A hA, hc']
    exact hd k
  have hyc : c + t = y := by dsimp [c, t]; abel
  have center (z : Cube) (hz : squareOfCube z = squareOfCube y) :
      squareOfCube (z - t) = squareOfCube c := by
    change axisProjection 2 z = axisProjection 2 y at hz
    change axisProjection 2 (z - t) = axisProjection 2 c
    rw [map_sub, hz, ← hyc, map_add, add_sub_cancel_right]
  have compare (z : Cube) (hz : squareOfCube z = squareOfCube y) :
      I' z = I (z - t) ∧ S' z = S (z - t) := by
    let w := z - t
    have hw := center z hz
    have hnear : squareOfCube w ∈ nbhd2 {squareOfCube c} := by
      rw [hw]
      exact mem_nbhd2_of_sqStarDist_le (a := squareOfCube c) (by simp) (by simp [sqStarDist_eq_supDist])
    have hI := hIcol c hc hchange w hnear
    have hS : S' (w + (A - D)) = S w :=
      hScol c hc hchange (squareOfCube w) hnear w.2.2
    have he : w + (A - D) + G d = z := by dsimp [w, t]; abel
    have hi := hI' d (w + (A - D))
    have hs := hS' d (w + (A - D))
    rw [he] at hi hs
    exact ⟨hi.trans hI, hs.trans hS⟩
  have hfiber : fiber 2 I' x = fiber 2 (fun z => I (z + -t)) x := by
    funext k
    change I' (x.1, x.2.1, k) = I ((x.1, x.2.1, k) + -t)
    rw [← sub_eq_add_neg]
    exact (compare (x.1, x.2.1, k) hxy).1
  have hIends : HasFiberEnds 2 I := hasFiberEndsTwo_iff.mpr B.val.history.interfaceAdmissible.2.1
  change sorted (fiber 2 I' x) x.2.2 = S' x
  rw [hfiber]
  change tetris 2 (fun z => I (z + -t)) x = S' x
  rw [tetris_translate 2 I hIends, B.val.history.verticalTetris, ← sub_eq_add_neg]
  exact (compare x hxy).2.symm

end
end TiltedIsing.Impl.RG

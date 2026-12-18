-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingSectorContours
public import TiltedIsing.Impl.Ising.IsingContourKernelFillingGeometry
public import TiltedIsing.Impl.Ising.MatchingCylinderFillingRoots
import Mathlib.Tactic

/-! # Zero-end and finite-support contour carriers

The infinite matching cylinder in the proof of Proposition 6.25 [`prop:ising-contour-kernel`] has finite horizontal
quotient. A bounded-height slab is finite, so the zero-end filling used by
the support-based contour carrier is the finite-support filling used by
the geometric contour carrier. No bound depends on a height cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris MatchingCylinder
noncomputable section
open scoped Classical

/-- A bounded-height slab of a matching cylinder is finite (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSector_heightSlab_finite (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (H : ℝ) :
    {q | |contourSectorHeight n Θ₁ Θ₂ M q| ≤ H}.Finite := by
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let L := diagonalLattice n Θ₁ Θ₂
  letI : Fintype (HexCoord ⧸ L) := Fintype.ofFinite _
  let r : HexCoord ⧸ L → HexCoord := fun a => (QuotientAddGroup.mk_surjective a).choose
  let base : HexCoord ⧸ L → Cube := fun a => ((r a).1, (r a).2, 0)
  let N : HexCoord ⧸ L → ℕ := fun a => ⌈|H| + |diagonalHeightFunction n Θ₁ Θ₂ M (base a)|⌉₊
  let cover : Set (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    ⋃ a : HexCoord ⧸ L, (fun k : ℤ =>
      (QuotientAddGroup.mk (base a + k • (1, 1, 1)) : CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) ''
        (Set.Icc (-(N a : ℤ)) (N a : ℤ))
  have hc : cover.Finite := Set.finite_iUnion fun a =>
    (Set.finite_Icc _ _).image _
  apply hc.subset
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let a : HexCoord ⧸ L := QuotientAddGroup.mk (diagProj x)
  have hr : (QuotientAddGroup.mk (r a) : HexCoord ⧸ L) = a :=
    (QuotientAddGroup.mk_surjective a).choose_spec
  have ht : diagProj x - r a ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp hr.symm
  let t : L := ⟨diagProj x - r a, ht⟩
  let k : ℤ := x.2.2 - matchingHeight P t
  have hx : x = matchingPeriodHom P t + (base a + k • (1, 1, 1)) := by
    dsimp [matchingPeriodHom, base, k, t, diagProj]
    ext <;> simp [Prod.add_def, Prod.smul_def] <;> ring
  have heq : (QuotientAddGroup.mk x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) =
      QuotientAddGroup.mk (base a + k • (1, 1, 1)) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change x - (base a + k • (1, 1, 1)) ∈ matchingPeriodLattice P
    rw [hx, add_sub_cancel_right]
    exact ⟨t, rfl⟩
  have hh : diagonalHeightFunction n Θ₁ Θ₂ M (base a + k • (1, 1, 1)) =
      diagonalHeightFunction n Θ₁ Θ₂ M (base a) + (k : ℝ) := by
    have hone := (diagonal_height_function_node n Θ₁ Θ₂ M).2.2.1
    have hs : diagonalFaceDensity n Θ₁ Θ₂ M 0 + diagonalFaceDensity n Θ₁ Θ₂ M 1 +
        diagonalFaceDensity n Θ₁ Θ₂ M 2 = 1 := by
      simpa [diagonalHeightFunction] using hone
    simp only [diagonalHeightFunction, Prod.add_def, Prod.smul_def, smul_eq_mul,
      mul_one, Int.cast_add]
    nlinarith [congrArg (fun z : ℝ => z * (k : ℝ)) hs]
  change |contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk x)| ≤ H at hq
  rw [heq, contourSectorHeight_mk, hh] at hq
  have hk : |(k : ℝ)| ≤ |H| + |diagonalHeightFunction n Θ₁ Θ₂ M (base a)| := by
    have htri := abs_add_le
      (diagonalHeightFunction n Θ₁ Θ₂ M (base a) + (k : ℝ))
      (-diagonalHeightFunction n Θ₁ Θ₂ M (base a))
    rw [show diagonalHeightFunction n Θ₁ Θ₂ M (base a) + (k : ℝ) +
      -diagonalHeightFunction n Θ₁ Θ₂ M (base a) = (k : ℝ) by ring, abs_neg] at htri
    linarith [le_abs_self H]
  have hkN : |k| ≤ (N a : ℤ) := by
    have hN : |H| + |diagonalHeightFunction n Θ₁ Θ₂ M (base a)| ≤ (N a : ℝ) :=
      Nat.le_ceil _
    exact_mod_cast hk.trans hN
  apply Set.mem_iUnion.mpr
  exact ⟨a, k, abs_le.mp hkN, heq.symm⟩

/-- Zero-end fillings on the infinite cylinder have finite support. -/
theorem matchingSector_filling_finite (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) : {q | filling γ q = true}.Finite := by
  obtain ⟨H, hH⟩ := (filling_spec γ).1
  apply (matchingSector_heightSlab_finite n Θ₁ Θ₂ M H).subset
  intro q hq
  by_contra h
  have hf := hH q (lt_of_not_ge h)
  simp_all

/-- The chosen filling has precisely the original support, in the carrier. -/
theorem matchingSector_boundary_eq (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingCylinderBoundary (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (filling γ) = {p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M) | p ∈ γ.val} := by
  ext p
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective p.1
  rcases p with ⟨q, i⟩
  dsimp at hx
  subst q
  change (filling γ (QuotientAddGroup.mk x) ≠
    filling γ (QuotientAddGroup.mk x + QuotientAddGroup.mk (TiltedIsing.unitVec i))) ↔
    (QuotientAddGroup.mk x, i) ∈ γ.val
  convert (filling_spec γ).2 (x, i) using 1 <;>
    simp only [project, Prod.fst, Prod.snd, QuotientAddGroup.mk_add] <;> rfl

/-- The support-based contour realized as a filling-based contour; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
def matchingSectorGeometricContour (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingCylinderContour (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) where
  filling := filling γ
  filling_finite := matchingSector_filling_finite n Θ₁ Θ₂ M γ
  boundary_nonempty := by rw [matchingSector_boundary_eq]; exact γ.property.1
  boundary_finite := by rw [matchingSector_boundary_eq]; exact γ.val.finite_toSet
  boundary_connected := by
    rw [matchingSector_boundary_eq]
    exact γ.property.2.1

/-- Carrier transfer preserves contour mass exactly. -/
theorem matchingSectorGeometricContour_size (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingCylinderContourSize (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) = mass γ := by
  change (matchingCylinderBoundary _ (filling γ)).ncard = γ.val.card
  rw [matchingSector_boundary_eq]
  unfold contourSectorLattice at *
  exact Set.ncard_coe_finset γ.val

/-- Uniform filling-root geometry on the support carrier, discharged by the
matching-cylinder filling geometry (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSector_fillingRootGeometry (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    HasFillingRootGeometry (L := contourSectorLattice n Θ₁ Θ₂ M)
      (height := contourSectorHeight n Θ₁ Θ₂ M) 5 := by
  intro γ v hv
  obtain ⟨p, hp, d, hd, h₁, h₂, h₃⟩ := matchingCylinderContour_filledCube_near
    n Θ₁ Θ₂ M (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) v hv
  have hsize := matchingSectorGeometricContour_size n Θ₁ Θ₂ M γ
  rw [hsize] at h₁ h₂ h₃
  refine ⟨p, ?_, ?_⟩
  · exact (Set.ext_iff.mp (matchingSector_boundary_eq n Θ₁ Θ₂ M γ) p).mp hp
  · unfold nearbyPlaquettes
    apply Finset.mem_image.mpr
    refine ⟨((-d, p.2)), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, Finset.mem_univ _⟩
      · apply Finset.mem_Icc.mpr
        change -(↑(5 * mass γ) : ℤ) ≤ -d.1 ∧ -d.1 ≤ ↑(5 * mass γ)
        have hh := abs_le.mp h₁
        omega
      · apply Finset.mem_Icc.mpr
        change -(↑(5 * mass γ) : ℤ) ≤ -d.2.1 ∧ -d.2.1 ≤ ↑(5 * mass γ)
        have hh := abs_le.mp h₂
        omega
      · apply Finset.mem_Icc.mpr
        change -(↑(5 * mass γ) : ℤ) ≤ -d.2.2 ∧ -d.2.2 ≤ ↑(5 * mass γ)
        have hh := abs_le.mp h₃
        omega
    · apply Prod.ext
      · simp only [QuotientAddGroup.mk_neg]
        convert (congrArg (fun z => v - z) hd).trans (sub_sub_cancel v p.1) using 1 <;> rfl
      · rfl

end
end TiltedIsing.Impl.Ising
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalCanonicalCell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import Mathlib.Tactic

/-! # The number of anchors is polynomial in the torus scale

Planar inputs supported within a quarter of the systole of the root have all their primitive sites in
the integer box of radius `sys/4` around the root, whence `#Y <= 1 + (sys/2 + 3)^2`. The systole is
at most `T.scale` times the shape constant, since the first column of the period basis is a nonzero
period. A polynomial in `T.scale` is absorbed by half the exponential rate.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The systole of a torus of bounded shape is at most `T.scale` times the shape constant. -/
theorem vacuumTreeSystole_le_scale_mul {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) :
    vacuumTreeSystole T ≤ (T.scale : ℝ) * D.shapeConstant := by
  have hn : (0 : ℝ) < (T.scale : ℝ) := by positivity
  have hmem : ((T.basis.a, T.basis.c) : HexCoord) ∈ rgPeriodLattice T.basis :=
    AddSubgroup.subset_closure ⟨0, by simp⟩
  have hne : ((T.basis.a, T.basis.c) : HexCoord) ≠ 0 := by
    intro h
    have h1 : T.basis.a = 0 := congrArg Prod.fst h
    have h2 : T.basis.c = 0 := congrArg Prod.snd h
    have := T.basis.right₁₁
    simp [h1, h2] at this
  have hsys := (vacuumTreeSystole_spec T).2 ⟨(T.basis.a, T.basis.c), hmem⟩
    (fun h => hne (congrArg Subtype.val h))
  refine hsys.trans ?_
  have hshape := D.bounded_shape T hT
  have hF2 : 0 ≤ rgMatrixFrobenius (((T.scale : ℕ) : ℝ) * T.basis.i₁₁)
      (((T.scale : ℕ) : ℝ) * T.basis.i₁₂) (((T.scale : ℕ) : ℝ) * T.basis.i₂₁)
      (((T.scale : ℕ) : ℝ) * T.basis.i₂₂) := Real.sqrt_nonneg _
  have hF1 : momentumNorm (rgIntegerDisplacement (T.basis.a, T.basis.c)) ≤
      (T.scale : ℝ) * rgMatrixFrobenius ((T.basis.a : ℝ) / ((T.scale : ℕ) : ℝ))
        ((T.basis.b : ℝ) / ((T.scale : ℕ) : ℝ)) ((T.basis.c : ℝ) / ((T.scale : ℕ) : ℝ))
        ((T.basis.d : ℝ) / ((T.scale : ℕ) : ℝ)) := by
    unfold momentumNorm rgIntegerDisplacement rgMatrixFrobenius
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (T.scale : ℝ) ^ 2 * (((T.basis.a : ℝ) / (T.scale : ℝ)) ^ 2 +
        ((T.basis.b : ℝ) / (T.scale : ℝ)) ^ 2 + ((T.basis.c : ℝ) / (T.scale : ℝ)) ^ 2 +
        ((T.basis.d : ℝ) / (T.scale : ℝ)) ^ 2) =
        (T.basis.a : ℝ) ^ 2 + (T.basis.b : ℝ) ^ 2 + (T.basis.c : ℝ) ^ 2 + (T.basis.d : ℝ) ^ 2 := by
      field_simp
    simp only [Int.cast_id] at *
    rw [this]
    nlinarith [sq_nonneg (T.basis.b : ℝ), sq_nonneg (T.basis.d : ℝ)]
  refine hF1.trans ?_
  unfold rgTorusShapeNorm at hshape
  exact mul_le_mul_of_nonneg_left (by linarith) hn.le

/-- Inputs supported within a quarter of the systole of the root give at most
`1 + (sys/2 + 3)^2` anchors. -/
theorem uvPlaneRootAnchors_card_le (T : RGTorusShape) (root : HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput)
    (hroot : ∀ P ∈ inputs, ∀ x ∈ P.support,
      momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4) :
    ((uvPlaneRootAnchors root inputs).card : ℝ) ≤ 1 + (vacuumTreeSystole T / 2 + 3) ^ 2 := by
  let r := vacuumTreeSystole T / 4
  let N : ℕ := ⌈r⌉₊
  let box : Finset HexCoord :=
    (Finset.Icc (root.1 - N) (root.1 + N)) ×ˢ (Finset.Icc (root.2 - N) (root.2 + N))
  have hbox : (box.card : ℝ) ≤ (vacuumTreeSystole T / 2 + 3) ^ 2 := by
    have hc : box.card = (2 * N + 1) * (2 * N + 1) := by
      simp only [box, Finset.card_product, Int.card_Icc]
      congr 1 <;> omega
    have hr : (0 : ℝ) ≤ r := div_nonneg (vacuumTreeSystole_nonneg T) (by norm_num)
    have hN : (N : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr).le
    rw [hc]
    push_cast
    have : (2 * (N : ℝ) + 1) ≤ vacuumTreeSystole T / 2 + 3 := by
      have : r = vacuumTreeSystole T / 4 := rfl
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsub : uvPlaneAnchorSites inputs ⊆ box.image torusFirstStepModeCoordinates := by
    intro y hy
    obtain ⟨P, hP, hyP⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hyP
    refine Finset.mem_image.mpr ⟨v.1, ?_, rfl⟩
    have h := hroot P hP v hv
    have hv1 : |(v.1.1 : ℝ) - (root.1 : ℝ)| < r := by
      refine lt_of_le_of_lt ?_ h
      unfold momentumNorm rgIntegerDisplacement
      simp only [Prod.fst_sub, Int.cast_sub]
      exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hv2 : |(v.1.2 : ℝ) - (root.2 : ℝ)| < r := by
      refine lt_of_le_of_lt ?_ h
      unfold momentumNorm rgIntegerDisplacement
      simp only [Prod.snd_sub, Int.cast_sub]
      exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hN1 : |v.1.1 - root.1| ≤ N := by
      have : ((|v.1.1 - root.1| : ℤ) : ℝ) ≤ N := by
        push_cast
        exact (hv1.trans_le (Nat.le_ceil r)).le
      exact_mod_cast this
    have hN2 : |v.1.2 - root.2| ≤ N := by
      have : ((|v.1.2 - root.2| : ℤ) : ℝ) ≤ N := by
        push_cast
        exact (hv2.trans_le (Nat.le_ceil r)).le
      exact_mod_cast this
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    constructor <;> constructor <;> linarith [abs_le.mp hN1, abs_le.mp hN2]
  have hcard : (uvPlaneRootAnchors root inputs).card ≤ 1 + box.card :=
    calc (uvPlaneRootAnchors root inputs).card
        ≤ (uvPlaneAnchorSites inputs).card + 1 := Finset.card_insert_le _ _
      _ ≤ (box.image torusFirstStepModeCoordinates).card + 1 :=
        Nat.add_le_add_right (Finset.card_le_card hsub) 1
      _ ≤ box.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + box.card := Nat.add_comm _ _
  calc ((uvPlaneRootAnchors root inputs).card : ℝ) ≤ ((1 + box.card : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = 1 + (box.card : ℝ) := by push_cast; ring
    _ ≤ _ := by linarith

/-- A polynomial in the square of `y` is absorbed by half of the exponential rate. -/
theorem uvPlane_anchorCount_absorb {c rate y : ℝ} (hc : 0 ≤ c) (hrate : 0 < rate) (hy : 0 ≤ y) :
    (1 + (c * y ^ 2 + 3) ^ 2) * Real.exp (-rate * y) ≤
      (19 + 48 * c ^ 2 * (2 / rate) ^ 4) * Real.exp (-(rate / 2) * y) := by
  have hy4 : y ^ 4 * Real.exp (-(rate / 2) * y) ≤ 24 * (2 / rate) ^ 4 := by
    have h := Real.pow_div_factorial_le_exp ((rate / 2) * y) (by positivity) 4
    have h24 : (4 : ℕ).factorial = 24 := by decide
    rw [h24] at h
    have hexp : 0 < Real.exp (-(rate / 2) * y) := Real.exp_pos _
    have : Real.exp ((rate / 2) * y) * Real.exp (-(rate / 2) * y) = 1 := by
      rw [← Real.exp_add]; simp
    calc y ^ 4 * Real.exp (-(rate / 2) * y)
        = (2 / rate) ^ 4 * (((rate / 2) * y) ^ 4) * Real.exp (-(rate / 2) * y) := by
          field_simp
      _ ≤ (2 / rate) ^ 4 * (24 * Real.exp ((rate / 2) * y)) * Real.exp (-(rate / 2) * y) := by
          gcongr
          linarith
      _ = 24 * (2 / rate) ^ 4 := by rw [mul_assoc, mul_assoc, this]; ring
  have hexp1 : Real.exp (-(rate / 2) * y) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have hsplit : Real.exp (-rate * y) =
      Real.exp (-(rate / 2) * y) * Real.exp (-(rate / 2) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpoly : 1 + (c * y ^ 2 + 3) ^ 2 ≤ 19 + 2 * c ^ 2 * y ^ 4 := by
    nlinarith [sq_nonneg (c * y ^ 2 - 3)]
  have hE : 0 ≤ Real.exp (-(rate / 2) * y) := (Real.exp_pos _).le
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hE
  calc (1 + (c * y ^ 2 + 3) ^ 2) * Real.exp (-(rate / 2) * y)
      ≤ (19 + 2 * c ^ 2 * y ^ 4) * Real.exp (-(rate / 2) * y) :=
        mul_le_mul_of_nonneg_right hpoly hE
    _ = 19 * Real.exp (-(rate / 2) * y) + 2 * c ^ 2 * (y ^ 4 * Real.exp (-(rate / 2) * y)) := by ring
    _ ≤ 19 * 1 + 2 * c ^ 2 * (24 * (2 / rate) ^ 4) := by
        gcongr
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
import Mathlib.Tactic

/-! # The image-summed line kernel on torus vertices

A tree line of the lifted-line majorant between canonical sites
`b` (black) and `w` (white) carries `Σ_γ f (R(w − b) + γ)` with `f` the weighted fast kernel
and `γ` in the mode lattice. This sum depends only on the torus classes of `w` and `b`
(`torusFirstStep_imageSum_rep`), so it defines a kernel on torus vertices
(`torusFirstStepImageLineKernel`, symmetrized). Its rows are the planar sums of `f`
(`torusFirstStep_tsum_imageSum`: the torus classes and the period lattice tile the plane), hence
bounded uniformly in the torus (`torusFirstStepImageLineKernel_row`).

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The image sum `Σ_γ f (R(q̃ − x₀) + γ)` over the mode lattice, at the chosen representative
`q̃ = q.out` of the torus class `q`. -/
@[expose] noncomputable def torusFirstStepImageSum (T : RGTorusShape) (f : HexCoord → ℝ≥0∞)
    (x0 : HexCoord) (q : HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞ :=
  ∑' γ : torusFirstStepModePeriodLattice T, f (torusFirstStepModeCoordinates (q.out - x0) + γ.val)

/-- The image sum over the mode lattice is the sum over the period translates. -/
theorem torusFirstStep_imageSum_eq_tsum_period (T : RGTorusShape) (f : HexCoord → ℝ≥0∞)
    (w x0 : HexCoord) :
    ∑' γ : torusFirstStepModePeriodLattice T,
        f (torusFirstStepModeCoordinates (w - x0) + γ.val) =
      ∑' l : rgPeriodLattice T.basis, f (torusFirstStepModeCoordinates (w + l.val - x0)) := by
  rw [← (torusFirstStep_periodModeEquiv T).toEquiv.tsum_eq]
  refine tsum_congr fun l => ?_
  congr 1
  change torusFirstStepModeCoordinates (w - x0) + torusFirstStepModeCoordinates l.val = _
  rw [← map_add]
  congr 1
  abel

/-- **Representative invariance.** For every representative `w` of a torus class,
`Σ_γ f (R(w − x₀) + γ)` is the image sum of its class. -/
theorem torusFirstStep_imageSum_rep (T : RGTorusShape) (f : HexCoord → ℝ≥0∞)
    (x0 w : HexCoord) :
    ∑' γ : torusFirstStepModePeriodLattice T,
        f (torusFirstStepModeCoordinates (w - x0) + γ.val) =
      torusFirstStepImageSum T f x0 (w : HexCoord ⧸ rgPeriodLattice T.basis) := by
  unfold torusFirstStepImageSum
  rw [torusFirstStep_imageSum_eq_tsum_period, torusFirstStep_imageSum_eq_tsum_period]
  have hmem : -(w : HexCoord ⧸ rgPeriodLattice T.basis).out + w ∈ rgPeriodLattice T.basis :=
    QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' _)
  let d : rgPeriodLattice T.basis := ⟨_, hmem⟩
  calc ∑' l : rgPeriodLattice T.basis, f (torusFirstStepModeCoordinates (w + l.val - x0))
      = ∑' l : rgPeriodLattice T.basis, f (torusFirstStepModeCoordinates
          ((w : HexCoord ⧸ rgPeriodLattice T.basis).out + (Equiv.addLeft d l).val - x0)) := by
        refine tsum_congr fun l => ?_
        congr 2
        simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, d]
        abel
    _ = _ := (Equiv.addLeft d).tsum_eq (fun l : rgPeriodLattice T.basis =>
        f (torusFirstStepModeCoordinates ((w : HexCoord ⧸ rgPeriodLattice T.basis).out + l.val -
          x0)))

/-- **The torus classes and the period lattice tile the plane.** The image sums over all torus
classes add up to the planar sum of `f`. -/
theorem torusFirstStep_tsum_imageSum (T : RGTorusShape) (f : HexCoord → ℝ≥0∞) (x0 : HexCoord) :
    ∑' q, torusFirstStepImageSum T f x0 q = ∑' z, f z := by
  have h1 : ∑' z : HexCoord, f z =
      ∑' z : HexCoord, f (torusFirstStepModeCoordinates (z - x0)) := by
    let e : HexCoord ≃ HexCoord := (Equiv.subRight x0).trans torusFirstStepModeCoordinates.toEquiv
    exact (e.tsum_eq f).symm
  rw [h1, ← (Equiv.sigmaFiberEquiv
    (fun z : HexCoord => (z : HexCoord ⧸ rgPeriodLattice T.basis))).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun q => ?_
  let φ : rgPeriodLattice T.basis ≃
      {z : HexCoord // (z : HexCoord ⧸ rgPeriodLattice T.basis) = q} :=
    { toFun := fun l => ⟨q.out + l.val, by
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr l.property, add_zero,
          QuotientAddGroup.out_eq']⟩
      invFun := fun z => ⟨-q.out + z.val,
        QuotientAddGroup.eq.mp ((QuotientAddGroup.out_eq' q).trans z.property.symm)⟩
      left_inv := fun l => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
  unfold torusFirstStepImageSum
  rw [torusFirstStep_imageSum_eq_tsum_period, ← φ.tsum_eq]
  rfl

/-- **The image-summed line kernel on torus vertices** (symmetrized): for torus vertices
`x, z`, `Σ_γ f (R(z̃ − x̃) + γ) + Σ_γ f (R(x̃ − z̃) + γ)` at representatives. -/
@[expose] noncomputable def torusFirstStepImageLineKernel (T : RGTorusShape)
    (f : HexCoord → ℝ≥0∞) (x z : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  torusFirstStepImageSum T f x.1.out z.1 + torusFirstStepImageSum T f z.1.out x.1

theorem torusFirstStepImageLineKernel_comm (T : RGTorusShape) (f : HexCoord → ℝ≥0∞)
    (x z : QuotientHexVertex (rgPeriodLattice T.basis)) :
    torusFirstStepImageLineKernel T f x z = torusFirstStepImageLineKernel T f z x :=
  add_comm _ _

/-- **A line image sum is dominated by the kernel**, at any representatives `b` of `x` and
`w` of `z`. -/
theorem torusFirstStep_imageSum_le_lineKernel (T : RGTorusShape) (f : HexCoord → ℝ≥0∞)
    (b w : HexCoord) (c c' : Bool) :
    ∑' γ : torusFirstStepModePeriodLattice T, f (torusFirstStepModeCoordinates (w - b) + γ.val) ≤
      torusFirstStepImageLineKernel T f ((b : HexCoord ⧸ rgPeriodLattice T.basis), c)
        ((w : HexCoord ⧸ rgPeriodLattice T.basis), c') := by
  have hb : ∑' γ : torusFirstStepModePeriodLattice T,
      f (torusFirstStepModeCoordinates (w - b) + γ.val) =
      torusFirstStepImageSum T f (b : HexCoord ⧸ rgPeriodLattice T.basis).out
        (w : HexCoord ⧸ rgPeriodLattice T.basis) := by
    rw [← torusFirstStep_imageSum_rep]
    rw [torusFirstStep_imageSum_eq_tsum_period, torusFirstStep_imageSum_eq_tsum_period]
    have hmem : -(b : HexCoord ⧸ rgPeriodLattice T.basis).out + b ∈ rgPeriodLattice T.basis :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' _)
    let d : rgPeriodLattice T.basis := ⟨_, hmem⟩
    calc ∑' l : rgPeriodLattice T.basis, f (torusFirstStepModeCoordinates (w + l.val - b))
        = ∑' l : rgPeriodLattice T.basis, f (torusFirstStepModeCoordinates
            (w + (Equiv.addLeft (-d) l).val -
              (b : HexCoord ⧸ rgPeriodLattice T.basis).out)) := by
          refine tsum_congr fun l => ?_
          congr 2
          simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, AddSubgroup.coe_neg, d]
          abel
      _ = _ := (Equiv.addLeft (-d)).tsum_eq (fun l : rgPeriodLattice T.basis =>
          f (torusFirstStepModeCoordinates (w + l.val -
            (b : HexCoord ⧸ rgPeriodLattice T.basis).out)))
  rw [hb]
  exact le_self_add

/-- **Rows of the line kernel.** For every torus vertex `x`,
`Σ_z k(x, z) = 2 (Σ_u f u + Σ_u f (−u))`: the rows are planar sums, uniform in the torus. -/
theorem torusFirstStepImageLineKernel_row (T : RGTorusShape) (f : HexCoord → ℝ≥0∞)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    ∑' z, torusFirstStepImageLineKernel T f x z = 2 * (∑' u, f u + ∑' u, f (-u)) := by
  have hB (q : HexCoord ⧸ rgPeriodLattice T.basis) :
      torusFirstStepImageSum T f q.out x.1 = torusFirstStepImageSum T (fun u => f (-u)) x.1.out q := by
    unfold torusFirstStepImageSum
    rw [← (Equiv.neg (torusFirstStepModePeriodLattice T)).tsum_eq]
    refine tsum_congr fun γ => ?_
    congr 1
    simp only [Equiv.neg_apply, AddSubgroup.coe_neg, map_sub]
    abel
  have hconst (Y : ℝ≥0∞) : ∑' _c : Bool, Y = 2 * Y := by
    rw [tsum_fintype, Fintype.sum_bool, two_mul]
  unfold torusFirstStepImageLineKernel
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  dsimp only
  rw [hconst, ENNReal.tsum_add, tsum_congr hB,
    torusFirstStep_tsum_imageSum, torusFirstStep_tsum_imageSum]

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStepImageSum T f x₀ q = Σ_γ f (R(q.out − x₀) + γ)` (mode lattice of `T`).
* `torusFirstStep_imageSum_eq_tsum_period` — `Σ_γ f (R(w − x₀) + γ) = Σ_{l ∈ Λ} f (R(w + l − x₀))`.
* `torusFirstStep_imageSum_rep` — for every `w`, `Σ_γ f (R(w − x₀) + γ)` is the image sum of the
  class of `w`. No constants.
* `torusFirstStep_tsum_imageSum` — `Σ_q imageSum f x₀ q = Σ_{z ∈ ℤ²} f z` (fibre decomposition of
  the plane over the torus classes). No constants; uniform in `T`.
* `torusFirstStepImageLineKernel T f x z` — the symmetrized image sum between torus vertices;
  `torusFirstStepImageLineKernel_comm` (symmetry), `torusFirstStep_imageSum_le_lineKernel` (a line
  image sum at any representatives is at most the kernel), `torusFirstStepImageLineKernel_row`
  (`Σ_z k(x, z) = 2 (Σ_u f u + Σ_u f (−u))`, the factor `2` from the two colours).
-/

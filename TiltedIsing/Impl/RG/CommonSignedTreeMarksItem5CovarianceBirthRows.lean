-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import TiltedIsing.Impl.RG.ReferencePlanarSiteGraph

/-! # Primitive line and entry bounds for fresh covariance marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

/-- Field-unit conversion of a covariance mark commutes with the two
signed endpoint sums. The same old-unit line appears in the separate
incoming-ratio contribution. -/
theorem centeredPaired_sub (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (α β : Option (Fin 2)) (l m : JetLeg × Pt) :
    sineWickCovariance (Y.toPrimitive.paired j).value α β l m -
      sineWickCovariance (X.toPrimitive.paired j).value α β l m =
    (1 + (Y.history j).2) *
      (sineWickCovariance (Y.oldPair j).value α β l m -
        sineWickCovariance (X.oldPair j).value α β l m) +
      ((Y.history j).2 - (X.history j).2) * sineWickCovariance (X.oldPair j).value α β l m := by
  have h (Z : Item5PrescribedExpansion D) :
      sineWickCovariance (Z.toPrimitive.paired j).value α β l m =
        (1 + (Z.history j).2) * sineWickCovariance (Z.oldPair j).value α β l m := by
    simp only [sineWickCovariance, toPrimitive, rescalePairing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [h X, h Y]
  ring

/-- Integrate a fresh signed old-unit line in either parent orientation
and with both center offsets retained. This uses the relative line
bound and translation of the two endpoint pairings. -/
theorem relativePairing_pinnedLine_of_budget (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d : ℝ} (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (α β : Option (Fin 2))
    (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none)
    (l m : JetLeg) (u v : Pt) :
    let s := infraredScale D.shell j
    let g := fun L R => sineWickCovariance (Y.oldPair j).value α β L R -
      sineWickCovariance (X.oldPair j).value α β L R
    let cap := (d * c₁ / s) *
      item5CenteredLegCost (M * s) s α l * item5CenteredLegCost (M * s) s β m
    (Summable (fun x => ‖g (l, u + x) (m, v)‖ * jetKernelOneStepLineWeight κ s (u + x - v)) ∧
      (∑' x, ‖g (l, u + x) (m, v)‖ * jetKernelOneStepLineWeight κ s (u + x - v)) ≤ cap) ∧
    (Summable (fun x => ‖g (l, u) (m, v + x)‖ * jetKernelOneStepLineWeight κ s (u - (v + x))) ∧
      (∑' x, ‖g (l, u) (m, v + x)‖ * jetKernelOneStepLineWeight κ s (u - (v + x))) ≤ cap) := by
  intro s g cap
  have htranslate (t : Pt) (L R : JetLeg × Pt) :
      g (L.1, L.2 + t) (R.1, R.2 + t) = g L R := by
    simp only [g, sineWickCovariance_translate _ (Y.oldPair j).translate,
      sineWickCovariance_translate _ (X.oldPair j).translate]
  exact jetKernelOneStep_pair_row_sum g htranslate κ s cap l m u v
    ((hXY α β haxes).1 l m).1 ((hXY α β haxes).1 l m).2

/-- In the residual matrix of a complete signed label the forest
interpolation multiplies the selected relative entry by a factor
of norm at most one. The two ordinary Gram bounds can then be used
on the surviving cofactor. -/
theorem relativePairing_residualEntry_le_of_budget (X Y : Item5PrescribedExpansion D)
    (j : ℕ) {κ c₁ cΓ M d : ℝ} (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (a a' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (i k : Fin (q - S.toList.length))
    (haxes : D.loc = .sine ∧ 0 < j ∨
      a (contractionResidualBlack h i) = none ∧ a' (contractionResidualWhite h k) = none) :
    let s := infraredScale D.shell j
    let C (Z : Item5PrescribedExpansion D) : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      sineWickCovariance (Z.oldPair j).value (a i) (a' k) (l i) (m k)
    let b₀ := contractionResidualBlack h i
    let w₀ := contractionResidualWhite h k
    ‖(wickResidualMatrix S b w (C Y) t h - wickResidualMatrix S b w (C X) t h) i k‖ ≤
      (d * cΓ * s) * item5CenteredLegCost (M * s) s (a b₀) (l b₀).1 *
        item5CenteredLegCost (M * s) s (a' w₀) (m w₀).1 := by
  intro s C b₀ w₀
  have he := (hXY (a b₀) (a' w₀) haxes).2 (l b₀) (m w₀)
  have hforest := referencePlanar_forestInterpolation_norm_le
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S t)
    (b b₀) (w w₀)
  simp only [Matrix.sub_apply, wickResidualMatrix, ← mul_sub, norm_mul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right hforest (norm_nonneg _)).trans
    (by simpa only [one_mul, C] using he)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

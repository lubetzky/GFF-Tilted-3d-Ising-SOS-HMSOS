-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedOwnerMetric
import Mathlib.Tactic

/-! # Multiplying an emitter weight across a quotient displacement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvSection_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- Quotient torus distance is invariant under negation. -/
theorem infraredTorusDistance_neg (Γ : AddSubgroup (ℤ × ℤ))
    (q : (ℤ × ℤ) ⧸ Γ) :
    infraredTorusDistance Γ (-q) = infraredTorusDistance Γ q := by
  obtain ⟨x, hx, hxd⟩ := infraredTorusDistance_attained Γ q
  have hxneg : ((-x : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = -q := by
    simpa using congrArg (fun z : (ℤ × ℤ) ⧸ Γ => -z) hx
  have hle : infraredTorusDistance Γ (-q) ≤ infraredTorusDistance Γ q := by
    calc
      infraredTorusDistance Γ (-q) =
          infraredTorusDistance Γ ((-x : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) :=
        congrArg (infraredTorusDistance Γ) hxneg.symm
      _ ≤ momentumNorm ((-x).1, (-x).2) := infraredTorusDistance_le_lift Γ (-x)
      _ = momentumNorm (x.1, x.2) := by simp [momentumNorm]
      _ = infraredTorusDistance Γ q := hxd.symm
  obtain ⟨y, hy, hyd⟩ := infraredTorusDistance_attained Γ (-q)
  have hypos : ((-y : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = q := by
    simpa using congrArg (fun z : (ℤ × ℤ) ⧸ Γ => -z) hy
  have hge : infraredTorusDistance Γ q ≤ infraredTorusDistance Γ (-q) := by
    calc
      infraredTorusDistance Γ q =
          infraredTorusDistance Γ ((-y : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) :=
        congrArg (infraredTorusDistance Γ) hypos.symm
      _ ≤ momentumNorm ((-y).1, (-y).2) := infraredTorusDistance_le_lift Γ (-y)
      _ = momentumNorm (y.1, y.2) := by simp [momentumNorm]
      _ = infraredTorusDistance Γ (-q) := hyd.symm
  exact le_antisymm hle hge

/-- Rooted emitter weights factor through a displacement weight at the requested Euclidean rate. -/
theorem uvSectionOwner_weight_le_product_displacement
    (T : RGTorusShape) (root : HexCoord) {a sc c₀ : ℝ}
    (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (x y : X[T]) :
    Real.exp (a * Real.sqrt (sc * (uvSectionOwnerDist T root x + c₀))) ≤
      Real.exp (a * Real.sqrt (sc * (uvSectionOwnerDist T root y + c₀))) *
        Real.exp ((a * Real.sqrt sc) * Real.sqrt
          (infraredTorusDistance Γ[T]
            (torusFirstStepModeQuotientEquiv T (x - y)))) := by
  let ex := uvSectionOwnerDist T root x
  let ey := uvSectionOwnerDist T root y
  let d := infraredTorusDistance Γ[T]
      (torusFirstStepModeQuotientEquiv T (x - y))
  have hex : 0 ≤ ex := uvSectionOwnerDist_nonneg T root x
  have hey : 0 ≤ ey := uvSectionOwnerDist_nonneg T root y
  have hd : 0 ≤ d := infraredTorusDistance_nonneg _ _
  have hsum : ex + c₀ ≤ ey + c₀ + d := by
    simpa [ex, ey, d, add_assoc, add_comm, add_left_comm] using
      add_le_add_right (uvSectionOwnerDist_le_add_quotient T root x y) c₀
  have hroot' : Real.sqrt (ex + c₀) ≤ Real.sqrt (ey + c₀) + Real.sqrt d := by
    calc
      Real.sqrt (ex + c₀) ≤ Real.sqrt (ey + c₀ + d) := Real.sqrt_le_sqrt hsum
      _ ≤ Real.sqrt (ey + c₀) + Real.sqrt d :=
        uvSection_sqrt_add_le (add_nonneg hey hc₀) hd
  have hroot : Real.sqrt (sc * (ex + c₀)) ≤
      Real.sqrt (sc * (ey + c₀)) + Real.sqrt (sc * d) := by
    rw [Real.sqrt_mul hsc, Real.sqrt_mul hsc, Real.sqrt_mul hsc]
    calc
      Real.sqrt sc * Real.sqrt (ex + c₀) ≤
          Real.sqrt sc * (Real.sqrt (ey + c₀) + Real.sqrt d) :=
        mul_le_mul_of_nonneg_left hroot' (Real.sqrt_nonneg _)
      _ = Real.sqrt sc * Real.sqrt (ey + c₀) + Real.sqrt sc * Real.sqrt d := by ring
  have hExp : Real.exp (a * Real.sqrt (sc * (ex + c₀))) ≤
      Real.exp (a * Real.sqrt (sc * (ey + c₀)) + a * Real.sqrt (sc * d)) := by
    apply Real.exp_le_exp.mpr
    calc
      a * Real.sqrt (sc * (ex + c₀)) ≤
          a * (Real.sqrt (sc * (ey + c₀)) + Real.sqrt (sc * d)) :=
        mul_le_mul_of_nonneg_left hroot ha
      _ = a * Real.sqrt (sc * (ey + c₀)) + a * Real.sqrt (sc * d) := by ring
  have hrate : a * Real.sqrt (sc * d) = (a * Real.sqrt sc) * Real.sqrt d := by
    rw [Real.sqrt_mul hsc]
    ring
  calc
    Real.exp (a * Real.sqrt (sc * (ex + c₀))) ≤
        Real.exp (a * Real.sqrt (sc * (ey + c₀)) + a * Real.sqrt (sc * d)) := hExp
    _ = Real.exp (a * Real.sqrt (sc * (ey + c₀))) *
        Real.exp ((a * Real.sqrt sc) * Real.sqrt d) := by rw [Real.exp_add, hrate]

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLatticePairPhase
public import TiltedIsing.Impl.RG.RouteBReferenceSourceCenter
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterCharge
import Mathlib.Tactic

/-! # The ordered vacuum phase in the routed Fourier convention -/

public section

open scoped BigOperators RealInnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height

private theorem samplingPhase_eq_routed (q : ℝ × ℝ) (x : ℤ × ℤ) :
    o4WardSamplingPhase q (rgIntegerDisplacement x) =
      Complex.exp (referenceLatticeFourierPairing (referenceWickCenterMomentum q) ![x.1,x.2]) := by
  unfold o4WardSamplingPhase
  change Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)) =
    Complex.exp (((-2 * Real.pi * inner ℝ (referenceWickCenterMomentum q)
      (referenceLatticePoint ![x.1,x.2]) : ℝ) : ℂ) * Complex.I)
  rw [mul_comm Complex.I]
  congr 2
  rw [referenceWickCenterMomentum, real_inner_smul_left]
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show -2 * Real.pi = -(2 * Real.pi) by ring,
    ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hπ, one_mul]
  simp [momentumPairing, rgIntegerDisplacement, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, referenceLatticePoint, referencePairCoordinates, mul_comm]

/-- On the source-pinned vacuum placement, the tested height phase is the
product of the two opposite routed source characters, evaluated at the
actual owner centers plus offsets. -/
theorem routeB_heightPairPhase_eq_routedSourceCharacters
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin 2 → Fin r)
    (u : ℤ × ℤ) (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner i)
    (x : {x : Fin r → ℤ × ℤ // x (owner 0) = 0}) (p : HeightTestPlane) :
    let e := ((item5PinnedBranchEquiv A pivot owner u).symm (z,x)).2.val
    let η := referenceWickCenterMomentum (-packet8Refl p)
    let y (l : Fin 2) := x.val (owner l) + anchor (item5BranchSourceOffsets z l)
    heightTestPhase p ((e 1).1 - (e 0).1) =
      Complex.exp (referenceLatticeFourierPairing η ![(y 0).1,(y 0).2]) *
      Complex.exp (referenceLatticeFourierPairing (-η) ![(y 1).1,(y 1).2]) := by
  intro e η y
  rw [routeB_heightPairPhase_eq_rootedOffsets A pivot owner u z x p, samplingPhase_eq_routed]
  have hDiff :
      (x.val (owner 0) - x.val (owner 1)) +
        (anchor (item5BranchSourceOffsets z 0) - anchor (item5BranchSourceOffsets z 1)) =
      y 0 - y 1 := by
    dsimp only [y]
    abel
  rw [hDiff]
  change Complex.exp (referenceLatticeFourierPairing η ![(y 0 - y 1).1,(y 0 - y 1).2]) = _
  have hVec : (![ (y 0 - y 1).1, (y 0 - y 1).2 ] : Fin 2 → ℤ) =
      ![(y 0).1,(y 0).2] - ![(y 1).1,(y 1).2] := by
    funext l
    fin_cases l <;> rfl
  rw [hVec, map_sub, map_neg, AddMonoidHom.neg_apply, sub_eq_add_neg, Complex.exp_add]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

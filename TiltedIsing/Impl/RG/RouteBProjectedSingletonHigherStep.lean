-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.RouteBReferenceDiagonalMarginal

/-! # Preparing the nonbilinear orders of the smeared singleton -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Outside the bilinear sector the two singleton field tests are carried
through preparation with the common field divisor. No localization term
has support at these degrees. -/
theorem packet8RouteBProjected_singletonPrepared_succ_of_orderedFieldTest_of_ne_two
    {D : KernelChart} (X : Item5PrescribedExpansion D) (j : ℕ)
    (A : Pt → ℂ) (c : Fin 3) (R : ℝ) (S : Set ℂ) (n : ℕ) (hn : n ≠ 2) :
    let P := X.toPrimitive
    let Q := X.withoutLocalMass.toPrimitive
    RouteBTestedEq R S n
      (routeBSmear₁ A c (orderedField (P.paired j) (P.sourcePrepared j)))
      (routeBSmear₁ A c (orderedField (P.paired j) (Q.sourcePrepared j))) →
    RouteBTestedEq R S n (routeBSmear₁ A c (P.sourcePrepared (j + 1)))
      (routeBSmear₁ A c (Q.sourcePrepared (j + 1))) := by
  intro P Q h
  let v := ((1 + (P.history (j + 1)).2)⁻¹) ^ (n / 2)
  have hPair := (X.withoutLocalMass_ordinaryInputs j).1
  have hPrepare (U : Item5PrimitivePrefix D) (hCov : U.paired j = P.paired j)
      (hZ : ((1 + (U.history (j + 1)).2)⁻¹) ^ (n / 2) = v)
      (a : Fin n → JetLeg) (x : Fin n → Pt) :
      routeBSmear₁ A c (U.sourcePrepared (j + 1)) n a x =
        v * routeBSmear₁ A c (orderedField (P.paired j) (U.sourcePrepared j)) n a x := by
    simp only [routeBSmear₁, U.sourcePrepared_succ_singleton_of_degree_ne_two j _ hn, hCov, hZ]
    simp_rw [mul_left_comm (A _), tsum_mul_left]
  intro φ hφ
  obtain ⟨hP, hQ, hEq⟩ := h φ hφ
  simp only [hPrepare P rfl rfl, hPrepare Q hPair rfl, mul_assoc]
  refine ⟨fun a => (hP a).mul_left v, fun a => (hQ a).mul_left v, ?_⟩
  simp only [tsum_mul_left, ← Finset.mul_sum]
  exact congrArg (v * ·) hEq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

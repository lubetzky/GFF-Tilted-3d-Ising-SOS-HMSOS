-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairStep
public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests

/-! # Receiving the ordered pair test on the next shell -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- A tested equality of the outgoing fields for a labelled pair survives
preparation. The pair is carried with the same field divisor on both runs. -/
theorem packet8RouteBProjected_pairPrepared_succ_of_orderedFieldTest
    {D : KernelChart} (X : Item5PrescribedExpansion D) (j : ℕ)
    (A B : Pt → ℂ) (c : Fin 2 → Fin 3) (R : ℝ) (S : Set ℂ) (n : ℕ) :
    let P := X.toPrimitive
    let Q := X.withoutLocalMass.toPrimitive
    RouteBTestedEq R S n
      (routeBSmear₂ A B c (orderedField (P.paired j) (P.sourcePrepared j)))
      (routeBSmear₂ A B c (orderedField (P.paired j) (Q.sourcePrepared j))) →
    RouteBTestedEq R S n (routeBSmear₂ A B c (P.sourcePrepared (j + 1)))
      (routeBSmear₂ A B c (Q.sourcePrepared (j + 1))) := by
  intro P Q h
  let ζ := 1 + KernelChart.z (P.state (j + 1)).1
  have hPair := (X.withoutLocalMass_ordinaryInputs j).1
  have hZ : 1 + KernelChart.z (Q.state (j + 1)).1 = ζ := rfl
  have hPrepare (U : Item5PrimitivePrefix D) (hCov : U.paired j = P.paired j)
      (hζ : 1 + KernelChart.z (U.state (j + 1)).1 = ζ) :
      routeBSmear₂ A B c (U.sourcePrepared (j + 1)) =
        sourceRGRawNormalize ζ (routeBSmear₂ A B c (orderedField (P.paired j) (U.sourcePrepared j))) := by
    funext k a x
    unfold routeBSmear₂
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd,
      Item5PrimitivePrefix.sourcePrefix, List.cons_ne_nil, and_false, ite_false, add_zero,
      sourceRGRawNormalize, hCov, hζ]
    simp_rw [mul_left_comm (A _ * B _)]
    exact tsum_mul_left
  rw [hPrepare P rfl rfl, hPrepare Q hPair hZ]
  intro φ hφ
  obtain ⟨hP, hQ, hEq⟩ := h φ hφ
  simp only [sourceRGRawNormalize, mul_assoc]
  refine ⟨fun a => (hP a).mul_left _, fun a => (hQ a).mul_left _, ?_⟩
  simp only [tsum_mul_left, ← Finset.mul_sum]
  exact congrArg (fun w : ℂ => ζ⁻¹ ^ (n / 2) * w) hEq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPreparedRecursion
public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests

/-! # Carrying all ordered source slots through the common field normalization -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Independently smear the ordered source positions with their prescribed
profiles and colours. Coincident edges retain distinct profile factors. -/
@[expose] noncomputable def routeBSmearWord {m : ℕ} (A : Fin m → Pt → ℂ)
    (c : Fin m → Fin 3) (P : SourceWord → Raw) : Raw :=
  fun n a x => ∑' u : Fin m → Pt,
    (∏ i, A i (u i)) * P (List.ofFn (fun i => (u i, c i))) n a x

/-- For two or more labelled sources the next prepared input is just the
outgoing field in the common field units. Both the singleton trim and
the prescribed local singleton are absent at these arities. -/
theorem routeB_preparedWord_succ_of_orderedFieldTest
    {D : KernelChart} (X : Item5PrescribedExpansion D) (j m : ℕ)
    (A : Fin (m + 2) → Pt → ℂ) (c : Fin (m + 2) → Fin 3)
    (R : ℝ) (S : Set ℂ) (n : ℕ) :
    let P := X.toPrimitive
    let Q := X.withoutLocalMass.toPrimitive
    RouteBTestedEq R S n
      (routeBSmearWord A c (orderedField (P.paired j) (P.sourcePrepared j)))
      (routeBSmearWord A c (orderedField (P.paired j) (Q.sourcePrepared j))) →
    RouteBTestedEq R S n (routeBSmearWord A c (P.sourcePrepared (j + 1)))
      (routeBSmearWord A c (Q.sourcePrepared (j + 1))) := by
  intro P Q h
  let ζ := 1 + KernelChart.z (P.state (j + 1)).1
  have hPair := (X.withoutLocalMass_ordinaryInputs j).1
  have hPrepare (U : Item5PrimitivePrefix D) (hCov : U.paired j = P.paired j)
      (hζ : 1 + KernelChart.z (U.state (j + 1)).1 = ζ) :
      routeBSmearWord A c (U.sourcePrepared (j + 1)) =
        sourceRGRawNormalize ζ (routeBSmearWord A c
          (orderedField (P.paired j) (U.sourcePrepared j))) := by
    have hWord (w : SourceWord) (hw : 2 ≤ w.length) :
        U.sourcePrepared (j + 1) w = sourceRGRawNormalize ζ
          (orderedField (P.paired j) (U.sourcePrepared j) w) := by
      rcases w with _ | ⟨e, es⟩
      · simp at hw
      rcases es with _ | ⟨f, fs⟩
      · simp at hw
      funext k a x
      simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
        Item5PrimitivePrefix.sourcePrefix, List.cons_ne_nil, and_false, ite_false,
        sourceRGRawAdd, add_zero, hCov, hζ]
    funext k a x
    unfold routeBSmearWord
    simp only [sourceRGRawNormalize, ← tsum_mul_left]
    apply tsum_congr
    intro u
    rw [hWord _ (by simp)]
    simp only [sourceRGRawNormalize, mul_left_comm (∏ i, A i (u i))]
  rw [hPrepare P rfl rfl, hPrepare Q hPair rfl]
  intro φ hφ
  obtain ⟨hP, hQ, hEq⟩ := h φ hφ
  simp only [sourceRGRawNormalize, mul_assoc]
  refine ⟨fun a => (hP a).mul_left _, fun a => (hQ a).mul_left _, ?_⟩
  simp only [tsum_mul_left, ← Finset.mul_sum]
  exact congrArg (fun z : ℂ => ζ⁻¹ ^ (n / 2) * z) hEq

end TiltedIsing.Impl.RG.Packet3
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPreparedRecursion

/-! # Native pair rows through one projected source step -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The pair successor uses the same pairing on both sides, with only the
incoming source words changed. The singleton trim and local insertion
never enter the two-label receiving word. -/
theorem Item5PrescribedExpansion.sourcePrepared_pair_sub_withoutLocalMass_succ
    {D : KernelChart} (Y : Item5PrescribedExpansion D) (j : ℕ) (e f : CoefficientRgEdge) :
    let P := Y.toPrimitive
    let Q := Y.withoutLocalMass.toPrimitive
    sourceRGRawSub (P.sourcePrepared (j + 1) [e,f]) (Q.sourcePrepared (j + 1) [e,f]) =
      sourceRGRawNormalize (1 + KernelChart.z (P.state (j + 1)).1)
        (sourceRGRawSub (orderedField (P.paired j) (P.sourcePrepared j) [e,f])
          (orderedField (P.paired j) (Q.sourcePrepared j) [e,f])) := by
  intro P Q
  rw [Y.sourcePrepared_sub_withoutLocalMass_cons (Nat.succ_ne_zero j) e [f]]
  simp only [List.cons_ne_nil, ite_false]
  have hPair : Q.paired j = P.paired j := (Y.withoutLocalMass_ordinaryInputs j).1
  dsimp only [P, Q] at hPair ⊢
  funext n a x
  simp only [Item5PrimitivePrefix.sourcePrefix, Item5PrimitivePrefix.sourcePrepared,
    List.cons_ne_nil, ite_false, hPair, sourceRGRawAdd, add_zero]

/-- The two labelled occurrences either stay on one child or land on
distinct singleton children, including when the two edges coincide. -/
theorem subword_pair_eq_owner_cases {k : ℕ} (e f : CoefficientRgEdge)
    (owner : Fin ([e,f] : SourceWord).length → Fin k) (i : Fin k) :
    subword [e,f] owner i =
      if owner 0 = i then (if owner 1 = i then [e,f] else [e])
      else (if owner 1 = i then [f] else []) := by
  by_cases h0 : owner 0 = i <;> by_cases h1 : owner 1 = i <;>
    simp [subword, List.ofFn_succ, h0, h1]

end TiltedIsing.Impl.RG.Packet3

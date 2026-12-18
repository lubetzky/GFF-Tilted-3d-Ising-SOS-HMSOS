-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
import TiltedIsing.Impl.RG.RouteBReferenceDiagonalMarginal

/-! # Receiving normalization of ordered Route B source words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Every word with at least two sources receives the full signed
carry with one field normalization. -/
theorem Item5PrimitivePrefix.routeB_sourcePrepared_succ_of_two_le_length {D : KernelChart}
    (Q : Item5PrimitivePrefix D) (j : ℕ) (e : SourceWord) (he : 2 ≤ e.length) :
    Q.sourcePrepared (j+1) e = sourceRGRawNormalize (1 + (Q.history (j+1)).2)
      (orderedField (Q.paired j) (Q.sourcePrepared j) e) := by
  obtain _ | ⟨a, _ | ⟨b, t⟩⟩ := e
  · simp at he
  · simp at he
  · funext f β x
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
      Item5PrimitivePrefix.sourcePrefix, List.cons_ne_nil, ite_false, and_false,
      sourceRGRawAdd, add_zero, Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last]

/-- Away from the singleton bilinear, the prepared Fourier summation
inherits the full untrimmed sum with the prescribed receiving divisor. -/
theorem Item5PrimitivePrefix.routeB_sourcePrepared_succ_hasSum_of_not_singletonBilinear
    {D : KernelChart} (Q : Item5PrimitivePrefix D) (j : ℕ) (e : SourceWord)
    (he : e ≠ []) {f : ℕ} (h : f ≠ 2 ∨ 2 ≤ e.length)
    {I : Type*} (β : I → Fin f → JetLeg) (x : I → Fin f → ℤ × ℤ) (φ : I → ℂ)
    {z : ℂ}
    (hSum : HasSum (fun l => orderedField (Q.paired j) (Q.sourcePrepared j) e f (β l) (x l) *
      φ l) z) :
    HasSum (fun l => Q.sourcePrepared (j+1) e f (β l) (x l) * φ l)
      (((1 + (Q.history (j+1)).2)⁻¹) ^ (f / 2) * z) := by
  refine (hSum.mul_left (((1 + (Q.history (j+1)).2)⁻¹) ^ (f / 2))).congr_fun fun l => ?_
  have hPoint : Q.sourcePrepared (j+1) e f (β l) (x l) =
      ((1 + (Q.history (j+1)).2)⁻¹) ^ (f / 2) *
        orderedField (Q.paired j) (Q.sourcePrepared j) e f (β l) (x l) := by
    by_cases h₂ : 2 ≤ e.length
    · rw [Q.routeB_sourcePrepared_succ_of_two_le_length j e h₂]
      rfl
    · obtain _ | ⟨a, _ | ⟨b, t⟩⟩ := e
      · exact (he rfl).elim
      · exact Q.sourcePrepared_succ_singleton_of_degree_ne_two j a
          (h.resolve_right h₂) (β l) (x l)
      · simp at h₂
  rw [hPoint, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

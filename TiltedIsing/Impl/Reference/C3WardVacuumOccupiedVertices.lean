-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumIncomingSeries
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder

/-! # The occupied-vertex expansion of a restored UV order -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The exterior polynomial at one restored order is the sum over its
occupied degrees and chirality and field labels. In a given exterior
coordinate, only the matching degree survives. The restored measures
and the ordering of their fermion probes are preserved. -/
theorem packet7C3WardUVOrder_eq_sum_occupiedVertices
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (K : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let S := Finset (Fin (4*irDim c L))
    let I := {f : Fin (4*irDim c L+1) // 2 ≤ f.val}
    let b := basis (irDim c L)
    let p (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (u : S) :=
      ∫ᵛ x, b.coord u (ExteriorAlgebra.ιMulti ℂ f
        (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (K f hf β)]
    (∑ f : I, ∑ β : Fin f.val.val → Bool × Bool, ∑ u : S,
      p f.val.val f.property β u • b u) =
    ∑ u : S, if hu : 2 ≤ u.card then
      (∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (K u.card hu β)]) • b u
      else 0 := by
  classical
  intro S I b p
  apply b.ext_elem_iff.mpr
  intro u
  change b.coord u _ = b.coord u _
  let q (v : S) := if hv : 2 ≤ v.card then ∑ β, p v.card hv β v else 0
  have hRead (v : S → ℂ) : b.coord u (∑ t, v t • b t) = v u :=
    congrFun (b.repr_sum_self v) u
  have hRhs : (∑ v : S, if hv : 2 ≤ v.card then
      (∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T a v β Fin.elim0 x
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (K v.card hv β)]) • b v
      else 0) = ∑ v : S, q v • b v := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : 2 ≤ v.card
    · simp only [dite_eq_left hv, q, p, b, packet7C3WardRetainedTest, Finset.univ_eq_empty,
        Finset.prod_empty, one_mul]
    · simp only [q, dite_eq_right hv, zero_smul]
  rw [hRhs, hRead, map_sum]
  have hReadVertex (f : I) (β : Fin f.val.val → Bool × Bool) :
      b.coord u (∑ v : S, p f.val.val f.property β v • b v) = p f.val.val f.property β u :=
    hRead _
  have hLeft (f : I) : b.coord u (∑ β : Fin f.val.val → Bool × Bool, ∑ v : S,
      p f.val.val f.property β v • b v) = ∑ β, p f.val.val f.property β u := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ => hReadVertex f β
  simp_rw [hLeft]
  have hZero (f : I) (β : Fin f.val.val → Bool × Bool) (hfu : u.card ≠ f.val.val) :
      p f.val.val f.property β u = 0 := by
    have hPoint (x : (Fin f.val.val ⊕ Fin 0) → ℝ × ℝ) :
        b.coord u (ExteriorAlgebra.ιMulti ℂ f.val.val
          (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k)))) = 0 := by
      simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply] using firstQuartic_coord_ιMulti_eq_zero
        (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k))) LinearMap.id u hfu
    simp only [p, hPoint, VectorMeasure.integral_zero]
  by_cases hu : 2 ≤ u.card
  · let f : I := ⟨⟨u.card, Nat.lt_succ_of_le (u.card_le_univ.trans_eq (Fintype.card_fin _))⟩, hu⟩
    rw [Finset.sum_eq_single f]
    · simp only [q, dite_eq_left hu, f]
    · intro d _ hd
      apply Finset.sum_eq_zero
      intro β _
      exact hZero d β (fun he => hd (Subtype.ext (Fin.ext he.symm)))
    · intro hf
      exact (hf (Finset.mem_univ f)).elim
  · simp only [q, dite_eq_right hu]
    refine Finset.sum_eq_zero (fun f _ => Finset.sum_eq_zero fun β _ => ?_)
    exact hZero f β (fun he => hu (he.symm ▸ f.property))

end TiltedIsing.Impl.Reference

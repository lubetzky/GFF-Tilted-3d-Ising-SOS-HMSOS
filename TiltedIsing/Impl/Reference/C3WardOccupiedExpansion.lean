-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardOccupiedReadoutBound
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Absolute regrouping of restored C.3 vertices by occupied words -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The exterior polynomial restored from a single pinned ordinary word. -/
@[expose] noncomputable def packet7C3WardOccupiedPolynomial
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) {f : ℕ} (β : Fin f → Bool × Bool)
    (K : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : Alg (irDim c L) :=
  ∑ u : Finset (Fin (4*irDim c L)),
    (∫ᵛ x, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
      (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T K]) • basis _ u

private noncomputable def occupiedEvenProjection (m : ℕ) : Alg m →ₗ[ℂ] Alg m :=
  (basis m).constr ℂ fun u => if Even u.card then basis m u else 0

private theorem occupiedEvenProjection_coord (m : ℕ) (V : Alg m) (u : Finset (Fin (4*m))) :
    (basis m).coord u (occupiedEvenProjection m V) =
      if Even u.card then (basis m).coord u V else 0 := by
  classical
  rw [occupiedEvenProjection, Module.Basis.constr_apply_fintype]
  let b := basis m
  change b.coord u (∑ v, b.coord v V • (if Even v.card then b v else 0)) = _
  have h (v : Finset (Fin (4*m))) :
      b.coord u (b.coord v V • (if Even v.card then b v else 0)) =
        (if Even v.card then b.coord v V else 0) * b.coord u (b v) := by
    split_ifs <;> simp
  rw [map_sum]
  simp only [h]
  rw [Finset.sum_eq_single u]
  · have he : b.coord u (b u) = 1 := by
      change b.repr (b u) u = 1
      rw [b.repr_self, Finsupp.single_eq_same]
    rw [he, mul_one]
  · intro v _ hv
    have he : b.coord u (b v) = 0 := by
      change b.repr (b v) u = 0
      rw [b.repr_self, Finsupp.single_eq_of_ne hv.symm]
    rw [he, mul_zero]
  · exact fun hu => (hu (Finset.mem_univ u)).elim

private theorem occupiedEvenProjection_polynomial
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) {f : ℕ} (β : Fin f → Bool × Bool)
    (K : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    occupiedEvenProjection _ (packet7C3WardOccupiedPolynomial c L T a β K) =
      if Even f then packet7C3WardOccupiedPolynomial c L T a β K else 0 := by
  classical
  let b := basis (irDim c L)
  apply b.ext_elem_iff.mpr
  intro u
  change b.coord u (occupiedEvenProjection _ _) = b.coord u _
  rw [occupiedEvenProjection_coord]
  change (if Even u.card then b.coord u (packet7C3WardOccupiedPolynomial c L T a β K) else 0) =
    b.coord u (if Even f then packet7C3WardOccupiedPolynomial c L T a β K else 0)
  by_cases h : u.card = f
  · rw [h]
    split_ifs <;> simp only [map_zero]
  · have hz : b.coord u (packet7C3WardOccupiedPolynomial c L T a β K) = 0 := by
      have hPoint (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
          b.coord u (ExteriorAlgebra.ιMulti ℂ f
            (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k)))) = 0 := by
        simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply] using firstQuartic_coord_ιMulti_eq_zero
          (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k))) LinearMap.id u h
      unfold packet7C3WardOccupiedPolynomial
      change b.repr (∑ v, _ • b v) u = _
      rw [b.repr_sum_self]
      change (∫ᵛ x, b.coord u (ExteriorAlgebra.ιMulti ℂ f
        (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T K]) = 0
      simp only [hPoint, VectorMeasure.integral_zero]
    split_ifs <;> simp only [hz, map_zero]

/-- The occupied-word expansion has the same signed sum as the incoming
exterior polynomial. Parity permits retaining only even-degree words.
The degree and label sums stay finite, and the incoming variation bound
justifies placing the coupling-order sum inside them. -/
theorem packet7C3WardOccupied_readout_hasSum
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a z : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : Alg (irDim c L)) (hEven : ∀ u, ¬ Even u.card → (basis _).coord u V = 0)
    (hFinite : ∀ x : Packet7C3OccupiedVertex (4*irDim c L),
      IsFiniteMeasure (U x.1.val.val x.1.property x.2.1 x.2.2).variation)
    (hMass : (∑' x : Packet7C3OccupiedVertex (4*irDim c L),
      ENNReal.ofReal (‖z‖^(x.2.2+1)) * (U x.1.val.val x.1.property x.2.1 x.2.2).variation univ) < ⊤)
    (hOrders : ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
      HasSum (fun r => l (z^(r+1) • ∑ u : Finset (Fin (4*irDim c L)),
        if hu : 2 ≤ u.card then
          (∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U u.card hu β r)]) • basis _ u
        else 0)) (l V))
    (l : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    HasSum (fun x : Packet7C3OccupiedVertex (4*irDim c L) => l
      (if Even x.1.val.val then z^(x.2.2+1) •
        packet7C3WardOccupiedPolynomial c L T a x.2.1 (U x.1.val.val x.1.property x.2.1 x.2.2)
        else 0)) (l V) := by
  classical
  let m := irDim c L
  let I := {f : Fin (4*m+1) // 2 ≤ f.val}
  let Y := Σ f : I, Fin f.val.val → Bool × Bool
  let E : ℕ × Y ≃ Packet7C3OccupiedVertex (4*m) :=
    (Equiv.prodComm _ _).trans (Equiv.sigmaProdDistrib _ _)
  let p (y : Y) (r : ℕ) := packet7C3WardOccupiedPolynomial c L T a y.2 (U y.1.val.val y.1.property y.2 r)
  let W (y : Y) (r : ℕ) : Alg m := if Even y.1.val.val then z^(r+1) • p y r else 0
  let mass (x : Packet7C3OccupiedVertex (4*m)) :=
    ENNReal.ofReal (‖z‖^(x.2.2+1)) * (U x.1.val.val x.1.property x.2.1 x.2.2).variation univ
  have hRead : ∀ y : Y, ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ,
      ‖l (W y r)‖ₑ ≤ ENNReal.ofReal B * mass (E (r,y)) := by
    intro y
    obtain ⟨B,hB,H⟩ := packet7C3WardOccupiedVertex_readout_norm_le c L T hT a y.2 l
    refine ⟨B,hB,?_⟩
    intro r
    let K := U y.1.val.val y.1.property y.2 r
    let finiteVariation : IsFiniteMeasure K.variation := hFinite (E (r,y))
    have hp : ‖l (p y r)‖ ≤ B * K.variation.real univ := H K
    by_cases h : Even y.1.val.val
    · have he : W y r = z^(r+1) • p y r := ite_eq_left h
      rw [he, map_smul, smul_eq_mul, ← ofReal_norm, norm_mul, norm_pow]
      calc
        _ ≤ ENNReal.ofReal (‖z‖^(r+1) * (B * K.variation.real univ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (by positivity))
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hB, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
          change _ = ENNReal.ofReal B * (ENNReal.ofReal (‖z‖^(r+1)) * K.variation univ)
          ac_rfl
    · simp [W, h]
  choose B hB hRead using hRead
  let b := ∑ y : Y, B y
  have hAbs : Summable (fun x : ℕ × Y => ‖l (W x.2 x.1)‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have hle (x : ℕ × Y) : ‖l (W x.2 x.1)‖ₑ ≤ ENNReal.ofReal b * mass (E x) :=
      (hRead x.2 x.1).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (fun y _ => hB y) (Finset.mem_univ x.2))) le_rfl)
    refine ne_of_lt ((ENNReal.tsum_le_tsum hle).trans_lt ?_)
    rw [ENNReal.tsum_mul_left, E.tsum_eq mass]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass
  have hProject : occupiedEvenProjection m V = V := by
    apply (basis m).ext_elem_iff.mpr
    intro u
    change (basis m).coord u (occupiedEvenProjection m V) = (basis m).coord u V
    rw [occupiedEvenProjection_coord]
    split_ifs with he
    · rfl
    · exact (hEven u he).symm
  have hGrouped : HasSum (fun r : ℕ => ∑ y : Y, l (W y r)) (l V) := by
    have H := hOrders (l.comp (occupiedEvenProjection m))
    rw [LinearMap.comp_apply, hProject] at H
    refine H.congr_fun (fun r => ?_)
    have hOrder := packet7C3WardUVOrder_eq_sum_occupiedVertices c L T a (fun f hf β => U f hf β r)
    change (∑ f : I, ∑ β : Fin f.val.val → Bool × Bool,
      packet7C3WardOccupiedPolynomial c L T a β (U f.val.val f.property β r)) = _ at hOrder
    have hTerm (f : I) (β : Fin f.val.val → Bool × Bool) :
        l (occupiedEvenProjection m (z^(r+1) • p ⟨f,β⟩ r)) = l (W ⟨f,β⟩ r) := by
      have he : occupiedEvenProjection m (p ⟨f,β⟩ r) =
          if Even f.val.val then p ⟨f,β⟩ r else 0 :=
        occupiedEvenProjection_polynomial c L T a β (U f.val.val f.property β r)
      rw [map_smul, he]
      simp only [smul_ite, smul_zero, W]
    rw [LinearMap.comp_apply, ← hOrder, Fintype.sum_sigma]
    simp only [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun β _ => ?_))
    exact (hTerm f β).symm
  let F (x : ℕ × Y) := l (W x.2 x.1)
  have hSigned : Summable F := hAbs.of_norm
  have he : ∑' x, F x = l V := by
    refine (hSigned.tsum_prod' (fun _ => Summable.of_finite)).trans ?_
    simpa only [F, tsum_fintype] using hGrouped.tsum_eq
  have hSum : HasSum F (l V) := he ▸ hSigned.hasSum
  exact E.hasSum_iff.mp hSum

end TiltedIsing.Impl.Reference

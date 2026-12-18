-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
import Mathlib.Data.Finset.NatAntidiagonal

/-! # The single-mark expansion of the moving planar input tuple -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical

private theorem coeff_singleEdge_mul {E : Type*} (e : E) (f g : MvPowerSeries E ℂ) :
    MvPowerSeries.coeff (Finsupp.single e 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single e 1) g +
      MvPowerSeries.coeff (Finsupp.single e 1) f * MvPowerSeries.constantCoeff g := by
  classical
  have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, hanti]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem coeff_singleEdge_prod {E I : Type*} [DecidableEq I] (e : E)
    (s : Finset I) (f : I → MvPowerSeries E ℂ) :
    MvPowerSeries.coeff (Finsupp.single e 1) (∏ j ∈ s, f j) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, MvPowerSeries.constantCoeff (f j)) *
        MvPowerSeries.coeff (Finsupp.single e 1) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.coeff_one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, coeff_singleEdge_mul, ih, map_prod, Finset.mul_sum,
      Finset.sum_insert hj, Finset.erase_insert hj, mul_comm
        (MvPowerSeries.coeff (Finsupp.single e 1) (f j)), add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
    have hnot : j ∉ s.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hji, Finset.prod_insert hnot, mul_assoc]

private theorem movingSourceExpSeries_constant (e : FirstSourceEdge) :
    MvPowerSeries.constantCoeff (movingSourceExpSeries e) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (if (0 : FirstSourceEdge →₀ ℕ) = Finsupp.single e ((0 : FirstSourceEdge →₀ ℕ) e)
    then ((((0 : FirstSourceEdge →₀ ℕ) e).factorial : ℂ))⁻¹ else 0) = 1
  simp

private theorem movingSourceExpSeries_linear (e f : FirstSourceEdge) :
    MvPowerSeries.coeff (Finsupp.single e 1) (movingSourceExpSeries f) =
      if e = f then 1 else 0 := by
  classical
  change (if Finsupp.single e 1 = Finsupp.single f ((Finsupp.single e 1) f)
    then ((((Finsupp.single e 1) f).factorial : ℂ))⁻¹ else 0) = _
  by_cases h : e = f
  · subst f
    simp
  · simp [h, Ne.symm h]

/-- The degree-one coefficient of the actual planar tuple is the signed
sum over its marked slots. All other slots are evaluated at zero source
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem movingSourceTupleTaylor_singleEdge
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : FirstSourceEdge)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    movingSourceTupleTaylor Q w (Finsupp.single e 1) i =
      ∑ v : Fin (i.1 + 1),
        (∏ j ∈ Finset.univ.erase v, MvPowerSeries.constantCoeff (movingSourceVertexSeries Q w (i.2 j))) *
          MvPowerSeries.coeff (Finsupp.single e 1) (movingSourceVertexSeries Q w (i.2 v)) :=
  coeff_singleEdge_prod e Finset.univ (fun j => movingSourceVertexSeries Q w (i.2 j))

/-- The ordinary coefficient of a planar endpoint keeps the interaction
coefficient and kills a pure source. -/
theorem movingSourceVertexSeries_constant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (p : FirstSourceCombinedInput) :
    MvPowerSeries.constantCoeff (movingSourceVertexSeries Q w p) =
      match p with
      | .inl P => firstTreeCanonicalInputCoefficient Q w (fun _ => 1) P
      | .inr _ => 0 := by
  classical
  cases p <;> simp [movingSourceVertexSeries, map_prod, movingSourceExpSeries_constant]

/-- A mark multiplies the interaction coefficient precisely when the
physical edge belongs to its pattern. A pure source contributes only
at its own edge (§5.2 [`sec:grassmann-input`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem movingSourceVertexSeries_singleEdge
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : FirstSourceEdge) (p : FirstSourceCombinedInput) :
    MvPowerSeries.coeff (Finsupp.single e 1) (movingSourceVertexSeries Q w p) =
      match p with
      | .inl P => if e ∈ movingSourcePatternEdges P.1 then
          firstTreeCanonicalInputCoefficient Q w (fun _ => 1) P else 0
      | .inr f => if e = f then rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
          (torusFirstStepSourceEdge f) else 0 := by
  classical
  cases p with
  | inl P =>
    rw [movingSourceVertexSeries, MvPowerSeries.coeff_C_mul, coeff_singleEdge_prod]
    simp only [movingSourceExpSeries_constant, Finset.prod_const_one, one_mul,
      movingSourceExpSeries_linear, Finset.sum_ite_eq]
    split_ifs <;> simp
  | inr f =>
    rw [movingSourceVertexSeries, MvPowerSeries.coeff_C_mul, map_sub, movingSourceExpSeries_linear]
    simp only [MvPowerSeries.coeff_one, Finsupp.single_ne_zero.mpr one_ne_zero, ite_false, sub_zero]
    split_ifs <;> simp

/-- Resolving one planar source coefficient into marked slots preserves
its absolute mass. Each surviving slot has the same product of the
physical base coefficients, so the existing planar degree-one bounds
also control the sum before the slot index is forgotten
(the proof of Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem movingSourceTupleTaylor_singleEdge_sum_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : FirstSourceEdge)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    let term (v : Fin (i.1 + 1)) :=
      (∏ j ∈ Finset.univ.erase v, MvPowerSeries.constantCoeff (movingSourceVertexSeries Q w (i.2 j))) *
        MvPowerSeries.coeff (Finsupp.single e 1) (movingSourceVertexSeries Q w (i.2 v))
    (∑ v, ‖term v‖) = ‖movingSourceTupleTaylor Q w (Finsupp.single e 1) i‖ := by
  classical
  intro term
  let base : FirstSourceCombinedInput → ℂ
    | .inl P => firstTreeCanonicalInputCoefficient Q w (fun _ => 1) P
    | .inr f => rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge f)
  let ordinary (p : FirstSourceCombinedInput) : ℝ := if p.isLeft then 1 else 0
  let marked : FirstSourceCombinedInput → ℝ
    | .inl P => if e ∈ movingSourcePatternEdges P.1 then 1 else 0
    | .inr f => if e = f then 1 else 0
  have ho (p : FirstSourceCombinedInput) :
      MvPowerSeries.constantCoeff (movingSourceVertexSeries Q w p) =
        (ordinary p : ℂ) * base p := by
    rw [movingSourceVertexSeries_constant]
    cases p <;> simp [ordinary, base]
  have hm (p : FirstSourceCombinedInput) :
      MvPowerSeries.coeff (Finsupp.single e 1) (movingSourceVertexSeries Q w p) =
        (marked p : ℂ) * base p := by
    rw [movingSourceVertexSeries_singleEdge]
    cases p <;> simp only [marked, base] <;> split_ifs <;> simp
  let a (v : Fin (i.1 + 1)) := (∏ j ∈ Finset.univ.erase v, ordinary (i.2 j)) * marked (i.2 v)
  let B := ∏ j, base (i.2 j)
  have ha (v : Fin (i.1 + 1)) : 0 ≤ a v := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun j _ => by simp [ordinary]; split_ifs <;> norm_num)
    · cases i.2 v <;> simp only [marked] <;> split_ifs <;> norm_num
  have hterm (v : Fin (i.1 + 1)) : term v = (a v : ℂ) * B := by
    simp only [term, a, Complex.ofReal_mul, Complex.ofReal_prod, ho, hm, Finset.prod_mul_distrib]
    rw [show B = (∏ j ∈ Finset.univ.erase v, base (i.2 j)) * base (i.2 v)
      from (Finset.prod_erase_mul _ _ (Finset.mem_univ v)).symm]
    ring
  rw [movingSourceTupleTaylor_singleEdge]
  change _ = ‖∑ v, term v‖
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun v _ => ha v), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha v)]

/-- A planar degree-one row with an absolute tuple bound can use the
same order, ordered tuple and marked-slot index as the finite derivative.
Opening the marked slot preserves summability for every scalar test of
the unit-input cumulant. -/
theorem movingSourceTupleTaylor_singleEdge_hasSum_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : FirstSourceEdge)
    (probe : FirstTreeInputTupleIndex FirstSourceCombinedInput → ℂ)
    (hprobe : Summable (fun i => ‖movingSourceTupleTaylor Q w (Finsupp.single e 1) i * probe i‖)) :
    let I := FirstTreeInputTupleIndex FirstSourceCombinedInput
    let term (p : Σ i : I, Fin (i.1 + 1)) :=
      ((∏ j ∈ Finset.univ.erase p.2, MvPowerSeries.constantCoeff
        (movingSourceVertexSeries Q w (p.1.2 j))) *
        MvPowerSeries.coeff (Finsupp.single e 1)
          (movingSourceVertexSeries Q w (p.1.2 p.2))) * probe p.1
    Summable (fun p => ‖term p‖) ∧
      HasSum term (∑' i, movingSourceTupleTaylor Q w (Finsupp.single e 1) i * probe i) := by
  classical
  intro I term
  have hnorm (i : I) :
      (∑' v : Fin (i.1 + 1), ‖term ⟨i, v⟩‖) =
        ‖movingSourceTupleTaylor Q w (Finsupp.single e 1) i * probe i‖ := by
    simp only [term, tsum_fintype, norm_mul, ← Finset.sum_mul]
    congr 1
    simpa only [norm_mul] using movingSourceTupleTaylor_singleEdge_sum_norm Q w e i
  have hs : Summable (fun p => ‖term p‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨fun _ => Summable.of_finite, hprobe.congr (fun i => (hnorm i).symm)⟩
  refine ⟨hs, ?_⟩
  have he : (∑' p, term p) =
      ∑' i, movingSourceTupleTaylor Q w (Finsupp.single e 1) i * probe i := by
    rw [hs.of_norm.tsum_sigma]
    apply tsum_congr
    intro i
    rw [tsum_fintype, movingSourceTupleTaylor_singleEdge]
    simp only [term, Finset.sum_mul]
  exact he ▸ hs.of_norm.hasSum

end TiltedIsing.Impl.RG

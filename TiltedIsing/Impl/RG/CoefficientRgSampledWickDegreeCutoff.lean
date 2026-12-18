-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepAnalytic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

/-! # Finite degree cutoffs of the canonical sampled contraction -/

public section

namespace TiltedIsing.Impl.RG

open Finset
open scoped BigOperators Uniformity

/-- Total incoming field degree counts all occurrences before the
contractions. Bounding this degree also bounds the number of vertices
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def coefficientRgSampledWickInputDegree : JetPropagatorMarkOneStepIndex → ℕ
  | .inl z => z.1 + 2
  | .inr z => ∑ i, (z.2.degree i + 2)

private theorem sampledWick_colorDegreeCutoff_finite (r N : ℕ) (hr : 0 < r) :
    Set.Finite {d : JetKernelOneStepColorDatum r | (∑ i, (d.degree i + 2)) ≤ N} := by
  classical
  let Code := Σ d : Fin r → Fin (N + 1), Σ e : Fin r → Fin (N + 1),
    Σ S : JetKernelOneStepSelections (fun i => (d i).val + 2) (fun i => (e i).val),
      JetKernelOneStepColorFiber (fun i => (d i).val) (fun i => (e i).val) S
  let decode (z : Code) : JetKernelOneStepColorDatum r :=
    jetKernelOneStepDatumOfFiber hr _ _ z.2.2.1 z.2.2.2
  refine (Set.finite_range decode).subset ?_
  intro d hd
  have hdeg (i : Fin r) : d.degree i + 2 ≤ N :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d.degree j + 2)) (Finset.mem_univ i)).trans hd
  have hRetained (i : Fin r) : d.retained i ≤ d.degree i + 2 := by
    rw [← (d.selection i).property, ← Fintype.card_fin (d.degree i + 2)]
    exact Finset.card_le_univ _
  let f (i : Fin r) : Fin (N + 1) := ⟨d.degree i, by have := hdeg i; omega⟩
  let e (i : Fin r) : Fin (N + 1) := ⟨d.retained i, by have := (hRetained i).trans (hdeg i); omega⟩
  exact ⟨⟨f, e, d.selection, ⟨d.color, d.balanced, d.nonconstant, d.even⟩⟩, by cases d; rfl⟩

/-- A bound on the total input degree leaves only finitely many actual
self and branching indices, including every permitted color and
selection at those degrees. -/
theorem coefficientRgSampledWick_degreeCutoff_finite (N : ℕ) :
    Set.Finite {i : JetPropagatorMarkOneStepIndex | coefficientRgSampledWickInputDegree i ≤ N} := by
  classical
  let Self := Σ f : Fin (N + 1), Σ c : {c // c ∈ Finset.range (f.val + 1)},
    Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f.val + 2) (fun _ => f.val - c.val),
      JetKernelOneStepColorFiber (fun _ => f.val) (fun _ => f.val - c.val) S
  let Branch := Σ r : Fin (N + 1),
    {d : JetKernelOneStepColorDatum (r.val + 2) | (∑ i, (d.degree i + 2)) ≤ N}
  letI (r : Fin (N + 1)) : Finite
      {d : JetKernelOneStepColorDatum (r.val + 2) | (∑ i, (d.degree i + 2)) ≤ N} :=
    sampledWick_colorDegreeCutoff_finite _ _ (by omega)
  let decode : Self ⊕ Branch → JetPropagatorMarkOneStepIndex
    | .inl z => .inl ⟨z.1.val, z.2⟩
    | .inr z => .inr ⟨z.1.val, z.2.val⟩
  refine (Set.finite_range decode).subset ?_
  rintro (z | ⟨r, z⟩) hz
  · change z.1 + 2 ≤ N at hz
    exact ⟨.inl ⟨⟨z.1, by omega⟩, z.2⟩, rfl⟩
  · change (∑ i, (z.degree i + 2)) ≤ N at hz
    have hr : 2 * (r + 2) ≤ ∑ i, (z.degree i + 2) := by
      simpa [Nat.mul_comm] using (Finset.sum_le_sum
        (fun i (_ : i ∈ (Finset.univ : Finset (Fin (r + 2)))) =>
          Nat.le_add_left 2 (z.degree i)))
    exact ⟨.inr ⟨⟨r, by omega⟩, ⟨z, hz⟩⟩, rfl⟩

/-- Turning a common degree-moment bound into continuity uses finite
cutoffs on the actual canonical indices. The bound is on the total
absolute contraction after amplification by the incoming field degree,
so it can be summed separately at each chart point. -/
theorem coefficientRgSampledWick_tsum_continuous_of_degreeMoment
    {X : Type*} [TopologicalSpace X]
    (f : JetPropagatorMarkOneStepIndex → X → ℂ) {a M : ℝ}
    (ha : 1 < a) (hM : 0 ≤ M) (hc : ∀ i, Continuous (f i))
    (hMoment : ∀ x,
      Summable (fun i => a ^ coefficientRgSampledWickInputDegree i * ‖f i x‖) ∧
      (∑' i, a ^ coefficientRgSampledWickInputDegree i * ‖f i x‖) ≤ M) :
    Continuous (fun x => ∑' i, f i x) := by
  classical
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hnorm (x : X) : Summable fun i => ‖f i x‖ :=
    (hMoment x).1.of_nonneg_of_le (fun i => norm_nonneg _)
      (fun i => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ ha.le : 1 ≤ a ^ coefficientRgSampledWickInputDegree i) (norm_nonneg (f i x)))
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, he, hε⟩ := Metric.mem_uniformity_dist.mp hu
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha₀.le)
    (inv_lt_one_of_one_lt₀ ha)
  have he' : 0 < ε / (M + 1) := div_pos he (by positivity)
  obtain ⟨N, hN⟩ := ((tendsto_order.mp ht).2 _ he').exists
  let s := (coefficientRgSampledWick_degreeCutoff_finite N).toFinset
  refine ⟨fun x => ∑ i ∈ s, f i x, continuous_finsetSum _ (fun i _ => hc i), fun x => ?_⟩
  apply hε
  rw [dist_eq_norm, ← (hnorm x).of_norm.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  let T : Set JetPropagatorMarkOneStepIndex := (↑s : Set JetPropagatorMarkOneStepIndex)ᶜ
  have hTail := norm_tsum_le_tsum_norm ((hnorm x).subtype T)
  apply hTail.trans_lt
  have hPoint (i : T) :
      ‖f i x‖ ≤ a⁻¹ ^ N * (a ^ coefficientRgSampledWickInputDegree i * ‖f i x‖) := by
    have hdeg : N ≤ coefficientRgSampledWickInputDegree i := by
      have hi := i.property
      simp [T, s, not_le] at hi
      exact hi.le
    calc
      _ = a⁻¹ ^ N * (a ^ N * ‖f i x‖) := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha₀.ne', one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le hdeg) (norm_nonneg _))
        (pow_nonneg (inv_nonneg.mpr ha₀.le) _)
  have hMoment' := ((hMoment x).1.subtype T).mul_left (a⁻¹ ^ N)
  have hTail' : (∑' i : T, ‖f i x‖) ≤
      ∑' i : T, a⁻¹ ^ N * (a ^ coefficientRgSampledWickInputDegree i * ‖f i x‖) :=
    Summable.tsum_le_tsum hPoint ((hnorm x).subtype T) hMoment'
  rw [tsum_mul_left] at hTail'
  have hMass : (∑' i : T, a ^ coefficientRgSampledWickInputDegree i * ‖f i x‖) ≤ M :=
    ((hMoment x).1.tsum_subtype_le _ T (fun _ => by positivity)).trans (hMoment x).2
  have hPow : 0 ≤ a⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr ha₀.le) _
  calc
    _ ≤ a⁻¹ ^ N * M := hTail'.trans (mul_le_mul_of_nonneg_left hMass hPow)
    _ ≤ a⁻¹ ^ N * (M + 1) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) hPow
    _ < ε := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hN

end TiltedIsing.Impl.RG

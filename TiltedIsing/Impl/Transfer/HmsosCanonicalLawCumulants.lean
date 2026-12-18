-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawSourceGerm
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawPartitions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Identification of the cofinal law's edge cumulants -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology
open scoped Classical

noncomputable section

/-- Simultaneous occurrence of the marked edges of a labelled block.
Different labels may name the same edge. -/
@[expose] def hmsosEdgeBlockEvent {m : ℕ} (e : Fin m → CoefficientRgEdge) (B : Finset (Fin m)) :
    Set PlaneHoneycombMatching :=
  {M | ∀ i ∈ B, M.val (blackVertex (e i).1) = (e i).2}

private theorem edgeBlockEvent_measurable {m : ℕ}
    (e : Fin m → CoefficientRgEdge) (B : Finset (Fin m)) :
    MeasurableSet (hmsosEdgeBlockEvent e B) := by
  have he : hmsosEdgeBlockEvent e B = ⋂ i ∈ B,
      {M : PlaneHoneycombMatching | M.val (blackVertex (e i).1) = (e i).2} := by
    ext M
    simp [hmsosEdgeBlockEvent]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    ((continuous_apply _).comp continuous_subtype_val).measurable (measurableSet_singleton _)

private theorem edgeBlockMoment_eq_real {m : ℕ} (ν : StationaryErgodicLozengeLaw)
    (e : Fin m → CoefficientRgEdge) (B : Finset (Fin m)) :
    coefficientRgEdgeBlockMoment ν e B = ν.measure.real (hmsosEdgeBlockEvent e B) := by
  have he (M : PlaneHoneycombMatching) :
      (∏ i ∈ B, coefficientRgEdgeIndicator M (e i)) =
        (hmsosEdgeBlockEvent e B).indicator (fun _ => (1 : ℝ)) M := by
    by_cases h : M ∈ hmsosEdgeBlockEvent e B
    · have h1 (i : Fin m) (hi : i ∈ B) : coefficientRgEdgeIndicator M (e i) = 1 :=
        ite_eq_left (h i hi)
      rw [Set.indicator_of_mem h, Finset.prod_congr rfl h1, Finset.prod_const_one]
    · rw [Set.indicator_of_notMem h]
      simp only [hmsosEdgeBlockEvent, Set.mem_ofPred_eq, not_forall] at h
      obtain ⟨i, hi, hn⟩ := h
      exact Finset.prod_eq_zero hi (ite_eq_right hn)
  unfold coefficientRgEdgeBlockMoment
  simp_rw [he]
  exact integral_indicator_one (edgeBlockEvent_measurable e B)

private theorem iteratedDeriv_exp_one (m : ℕ) (z : ℂ) :
    iteratedDeriv m Complex.exp z = Complex.exp z := by
  simpa only [one_mul, one_pow] using congrFun (iteratedDeriv_cexp_const_mul m 1) z

/-- The full mixed derivative of the exponential of a linear form at zero. -/
theorem hmsosIteratedFDeriv_exp_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E →L[ℂ] ℂ) (m : ℕ) (v : Fin m → E) :
    iteratedFDeriv ℂ m (fun A => Complex.exp (f A)) 0 v =
      ∏ i, f (v i) := by
  change iteratedFDeriv ℂ m (Complex.exp ∘ f) 0 v = _
  rw [f.iteratedFDeriv_comp_right Complex.contDiff_exp 0 le_rfl]
  simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_exp_one]

private theorem linear_mark_apply (E : Finset CoefficientRgEdge) (B : Finset E) (e : E) :
    (∑ x ∈ B, (Pi.single e (1 : ℂ)) x) = if e ∈ B then 1 else 0 := by
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The mixed MGF derivative at zero is the probability of simultaneous
occurrence. The identity includes an empty block and repeated directions. -/
theorem hmsosPlaneSourceMgf_iteratedFDeriv
    (ν : Measure PlaneHoneycombMatching) [IsFiniteMeasure ν]
    (E : Finset CoefficientRgEdge) {m : ℕ}
    (e : Fin m → CoefficientRgEdge) (he : ∀ i, e i ∈ E) :
    iteratedFDeriv ℂ m (hmsosPlaneSourceMgf ν E) 0
        (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ)) =
      (ν.real (hmsosEdgeBlockEvent e Finset.univ) : ℂ) := by
  let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (⟨e i, he i⟩ : E) (1 : ℂ)
  let f (B : Finset E) : CoefficientRgFiniteSource E →L[ℂ] ℂ :=
    ∑ x ∈ B, ContinuousLinearMap.proj x
  let term (B : Finset E) (A : CoefficientRgFiniteSource E) : ℂ :=
    (ν.real (hmsosSourceAtom E B) : ℂ) * Complex.exp (f B A)
  have hf (B : Finset E) : ContDiffAt ℂ m (fun A => Complex.exp (f B A)) 0 :=
    ((f B).analyticAt 0).cexp'.contDiffAt
  have ht (B : Finset E) : ContDiffAt ℂ m (term B) 0 := contDiffAt_const.mul (hf B)
  have hfun : hmsosPlaneSourceMgf ν E = fun A => ∑ B, term B A := by
    funext A
    simp only [hmsosPlaneSourceMgf_apply, term, f, sum_apply,
      ContinuousLinearMap.proj_apply]
  rw [hfun]
  change iteratedFDeriv ℂ m (fun A => ∑ B, term B A) 0 v = _
  rw [iteratedFDeriv_fun_sum_apply fun B _ => ht B]
  have hterm (B : Finset E) :
      iteratedFDeriv ℂ m (term B) 0 v =
        if ∀ i, (⟨e i, he i⟩ : E) ∈ B then (ν.real (hmsosSourceAtom E B) : ℂ) else 0 := by
    change iteratedFDeriv ℂ m
      ((ν.real (hmsosSourceAtom E B) : ℂ) • (fun A => Complex.exp (f B A))) 0 v = _
    rw [iteratedFDeriv_const_smul_apply (hf B), smul_apply, hmsosIteratedFDeriv_exp_linear, smul_eq_mul]
    have hlinear (i : Fin m) : f B (v i) = if (⟨e i, he i⟩ : E) ∈ B then 1 else 0 := by
      simpa only [f, sum_apply, ContinuousLinearMap.proj_apply, v] using
        linear_mark_apply E B ⟨e i, he i⟩
    simp_rw [hlinear]
    by_cases h : ∀ i, (⟨e i, he i⟩ : E) ∈ B
    · simp [h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  simp only [sum_apply]
  simp_rw [hterm, ← Finset.sum_filter]
  rw [← Complex.ofReal_sum]
  congr 1
  let U := (Finset.univ : Finset (Finset E)).filter fun B => ∀ i, (⟨e i, he i⟩ : E) ∈ B
  have hpre :
      hmsosOccupiedSourceEdges E ⁻¹' (U : Set (Finset E)) =
        hmsosEdgeBlockEvent e Finset.univ := by
    ext M
    simp [U, hmsosOccupiedSourceEdges, hmsosEdgeBlockEvent]
  have hmass := sum_measureReal_preimage_singleton (μ := ν) U
    (f := hmsosOccupiedSourceEdges E)
    (fun B _ => (hmsosSourceAtom_isClopen E B).2.measurableSet)
  rw [hpre] at hmass
  exact hmass

private theorem blockEvent_ordered {m : ℕ}
    (p : OrderedFinpartition m) (j : Fin p.length) (e : Fin m → CoefficientRgEdge) :
    hmsosEdgeBlockEvent (e ∘ p.emb j) Finset.univ =
      hmsosEdgeBlockEvent e (Finset.univ.image (p.emb j)) := by
  ext M
  simp only [hmsosEdgeBlockEvent, Set.mem_ofPred_eq, Finset.mem_univ, true_implies,
    Finset.mem_image, true_and, Function.comp_apply]
  constructor
  · intro h i ⟨k, hk⟩
    rw [← hk]
    exact h k
  · intro h k
    exact h _ ⟨k, rfl⟩

/-- Cumulants of a probability law are the mixed derivatives of the
logarithm of the same physical-edge MGF near zero (Theorem 5.34 [`thm:bulk-source-functional`]).
The proof uses labelled partitions, preserving repeated marks. -/
theorem hmsosCanonicalCumulant_eq_derivative_log_mgf
    (ν : StationaryErgodicLozengeLaw) (E : Finset CoefficientRgEdge)
    {m : ℕ} (hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge) (he : ∀ i, e i ∈ E) :
    (coefficientRgEdgeCumulant ν m e : ℂ) =
      iteratedFDeriv ℂ m (Complex.log ∘ hmsosPlaneSourceMgf ν.measure E) 0
        (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ)) := by
  letI := ν.probability
  let M := hmsosPlaneSourceMgf ν.measure E
  have hM : M 0 = 1 := by
    have h := hmsosPlaneSourceMgf_iteratedFDeriv ν.measure E
      (m := 0) Fin.elim0 (fun i => Fin.elim0 i)
    simpa [M, iteratedFDeriv_zero_apply, hmsosEdgeBlockEvent] using h
  have hf : ContDiffAt ℂ m M 0 := (hmsosPlaneSourceMgf_analyticAt _ _ _).contDiffAt
  have hg : ContDiffAt ℂ m Complex.log (M 0) := by
    rw [hM]
    exact (analyticAt_clog Complex.one_mem_slitPlane).contDiffAt
  rw [hmsosPartition_iteratedFDeriv_comp hg hf]
  rw [coefficientRgEdgeCumulant, dite_eq_right (by omega), Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.ofReal_prod, edgeBlockMoment_eq_real]
  rw [hmsosSetPartition_sum_eq_ordered
    (fun n => (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ))
    (fun B => (ν.measure.real (hmsosEdgeBlockEvent e B) : ℂ))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : p.length = p.length - 1 + 1 := by have := p.length_pos (by omega); omega
  have hlog : iteratedDeriv p.length Complex.log (M 0) =
      (-1 : ℂ) ^ (p.length - 1) * ((p.length - 1).factorial : ℂ) := by
    rw [hM]
    nth_rw 1 [hp]
    simp [iteratedDeriv_succ_log Complex.one_mem_slitPlane]
  rw [hlog]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← blockEvent_ordered p j e]
  exact (hmsosPlaneSourceMgf_iteratedFDeriv ν.measure E (e ∘ p.emb j)
    (fun i => he (p.emb j i))).symm

end
end TiltedIsing.Impl.Transfer
end

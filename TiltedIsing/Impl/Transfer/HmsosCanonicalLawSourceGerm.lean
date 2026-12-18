-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCofinal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The analytic source germ of a cofinal matching law -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology
open scoped ENNReal Classical

noncomputable section

local instance hmsosSourceGermMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The occupied marks within a finite list of physical edges. -/
@[expose] def hmsosOccupiedSourceEdges (E : Finset CoefficientRgEdge) (M : PlaneHoneycombMatching) :
    Finset E :=
  Finset.univ.filter fun e => M.val (blackVertex e.val.1) = e.val.2

/-- An atom of the finite source observations, viewed as a cylinder in the
plane matching space. -/
@[expose] def hmsosSourceAtom (E : Finset CoefficientRgEdge) (B : Finset E) :
    Set PlaneHoneycombMatching :=
  {M | hmsosOccupiedSourceEdges E M = B}

/-- Each source atom is a clopen matching event. -/
theorem hmsosSourceAtom_isClopen (E : Finset CoefficientRgEdge) (B : Finset E) :
    IsClopen (hmsosSourceAtom E B) := by
  classical
  have he : hmsosSourceAtom E B = ⋂ e : E,
      if e ∈ B then
        (fun M : PlaneHoneycombMatching => M.val (blackVertex e.val.1)) ⁻¹' {e.val.2}
      else
        ((fun M : PlaneHoneycombMatching => M.val (blackVertex e.val.1)) ⁻¹' {e.val.2})ᶜ := by
    ext M
    simp only [hmsosSourceAtom, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h e
      have hmem := Finset.ext_iff.mp h e
      simp only [hmsosOccupiedSourceEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hb : e ∈ B <;> simp [hb, hmem]
    · intro h
      ext e
      specialize h e
      by_cases hb : e ∈ B <;> simp_all [hmsosOccupiedSourceEdges]
  rw [he]
  apply isClopen_iInter_of_finite
  intro e
  have hc := (isClopen_discrete ({e.val.2} : Set (Fin 3))).preimage
    ((continuous_apply (blackVertex e.val.1)).comp
      (continuous_subtype_val : Continuous (fun M : PlaneHoneycombMatching => M.val)))
  split_ifs
  · exact hc
  · exact hc.compl

private def sourceLinear (E : Finset CoefficientRgEdge) (B : Finset E) :
    CoefficientRgFiniteSource E →L[ℂ] ℂ :=
  ∑ e ∈ B, ContinuousLinearMap.proj e

@[simp] private theorem sourceLinear_apply (E : Finset CoefficientRgEdge) (B : Finset E)
    (A : CoefficientRgFiniteSource E) :
    sourceLinear E B A = ∑ e ∈ B, A e := by simp [sourceLinear]

/-- The plane law's generating function for the actual physical marks,
written as a finite sum over their possible occupation records. -/
def hmsosPlaneSourceMgf (ν : Measure PlaneHoneycombMatching)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) : ℂ :=
  ∑ B : Finset E, (ν.real (hmsosSourceAtom E B) : ℂ) *
    Complex.exp (sourceLinear E B A)

/-- Evaluation of the MGF as a finite exponential sum. -/
theorem hmsosPlaneSourceMgf_apply (ν : Measure PlaneHoneycombMatching)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    hmsosPlaneSourceMgf ν E A =
      ∑ B : Finset E, (ν.real (hmsosSourceAtom E B) : ℂ) *
        Complex.exp (∑ e ∈ B, A e) := by
  simp only [hmsosPlaneSourceMgf, sourceLinear_apply]

/-- The plane finite-source MGF is entire, including for repeated
occurrences of the same marked edge in subsequent differentiation. -/
theorem hmsosPlaneSourceMgf_analyticAt (ν : Measure PlaneHoneycombMatching)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (hmsosPlaneSourceMgf ν E) A := by
  classical
  let f (B : Finset E) (x : CoefficientRgFiniteSource E) :=
    (ν.real (hmsosSourceAtom E B) : ℂ) * Complex.exp (sourceLinear E B x)
  have hf (B : Finset E) : AnalyticAt ℂ (f B) A :=
    analyticAt_const.mul ((sourceLinear E B).analyticAt A).cexp'
  have he : hmsosPlaneSourceMgf ν E = ∑ B, f B := by
    funext x
    simp only [hmsosPlaneSourceMgf, f, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum Finset.univ (fun B _ => hf B)

private theorem planeLiftSourceAtom_real {T : RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T))
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (E : Finset CoefficientRgEdge) (B : Finset E) :
    ((hmsosCanonicalPlaneLift P hi : ProbabilityMeasure PlaneHoneycombMatching) :
      Measure PlaneHoneycombMatching).real (hmsosSourceAtom E B) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        if hmsosOccupiedSourceEdges E
          (Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M hi)) = B
        then (P M).toReal else 0 := by
  classical
  let f (M : RGTorusPerfectEdgeMatching T) : PlaneHoneycombMatching :=
    Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M hi)
  change ((P.map f).toMeasure (hmsosSourceAtom E B)).toReal = _
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hmsosSourceAtom_isClopen E B).2.measurableSet,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro M _
    by_cases he : hmsosOccupiedSourceEdges E (f M) = B <;>
      simp [f, hmsosSourceAtom, Set.indicator, he]
  · intro M _
    exact ne_top_of_le_ne_top (P.apply_ne_top M) (Set.indicator_le_self' (by simp) M)

private theorem planeLift_sourceMgf_eq_pmf {T : RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T))
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    hmsosPlaneSourceMgf (hmsosCanonicalPlaneLift P hi) E A =
      coefficientRgPMFSourceMgf P E A := by
  classical
  let f (M : RGTorusPerfectEdgeMatching T) : PlaneHoneycombMatching :=
    Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M hi)
  unfold hmsosPlaneSourceMgf
  simp_rw [planeLiftSourceAtom_real, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold coefficientRgPMFSourceMgf
  apply Finset.sum_congr (by ext M; simp)
  intro M _
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  congr 2
  calc
    sourceLinear E (hmsosOccupiedSourceEdges E (f M)) A =
        ∑ e : E, if (f M).val (blackVertex e.val.1) = e.val.2 then A e else 0 := by
      simp only [sourceLinear_apply, hmsosOccupiedSourceEdges, Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      have he := rgTorusPerfectMatchingToPeriodic_orientation M hi (blackVertex e.val.1)
      change (f M).val (blackVertex e.val.1) = _ at he
      rw [he, mul_ite, mul_zero, mul_one]

/-- The probability law obtained from cofinal plane lifts has the source
MGF of the bulk functional throughout the common comparison polydisc
(§5.5.1 [`sec:bulk-sources`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The passed estimate uses the same
edge marks, even when their quotient orbits coincide at finite size. -/
theorem hmsosPlaneSourceMgf_eq_exp_of_tendsto
    {ι : Type} {l : Filter ι} [NeBot l] {T : ι → RGTorusShape}
    (P : ∀ k, PMF (RGTorusPerfectEdgeMatching (T k)))
    (hi : ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) v))
    (ν : ProbabilityMeasure PlaneHoneycombMatching)
    (hlim : Tendsto (fun k => hmsosCanonicalPlaneLift (P k) (hi k)) l (𝓝 ν))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (Sbulk : ℂ) (error : ι → ℝ) (herr : Tendsto error l (𝓝 0))
    (hcompare : ∀ᶠ k in l, ‖coefficientRgPMFSourceMgf (P k) E A - Complex.exp Sbulk‖ ≤ error k) :
    hmsosPlaneSourceMgf ν E A = Complex.exp Sbulk := by
  have hmass (B : Finset E) :
      Tendsto (fun k => ((hmsosCanonicalPlaneLift (P k) (hi k) :
        ProbabilityMeasure PlaneHoneycombMatching) : Measure PlaneHoneycombMatching).real
          (hmsosSourceAtom E B)) l
        (𝓝 ((ν : Measure PlaneHoneycombMatching).real (hmsosSourceAtom E B))) := by
    exact hmsosPlaneLaw_tendsto_real_of_isClopen hlim (hmsosSourceAtom_isClopen E B)
  have hmgf : Tendsto (fun k => coefficientRgPMFSourceMgf (P k) E A) l
      (𝓝 (hmsosPlaneSourceMgf ν E A)) := by
    simp only [← planeLift_sourceMgf_eq_pmf (P _) (hi _), hmsosPlaneSourceMgf]
    exact tendsto_finsetSum _ fun B _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (hmass B)).mul_const _
  apply tendsto_nhds_unique hmgf
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hcompare herr)

end
end TiltedIsing.Impl.Transfer
end

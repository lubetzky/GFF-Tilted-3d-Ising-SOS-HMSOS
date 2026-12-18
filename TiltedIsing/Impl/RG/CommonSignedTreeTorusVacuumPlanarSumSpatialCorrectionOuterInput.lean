-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalMarks
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # The finite-source germ of the compensated signed outer window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ContDiff ENNReal

/-- The ordinary outer window with its compensator, and the original
marked outer window on all positive subwords. -/
@[expose] noncomputable def vacuumPlanarSpatial_outerWindowRaw
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (J : JetKernel p) : SourceWord → Raw
  | [] => sourceRGRawAdd
    (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel ordinary p)) J.value
  | e :: es => firstStepOrderedSourceEndpoint marked p (e,es)

/-- The actual marked source series with its constant set to the
ordinary compensated window. -/
@[expose] noncomputable def vacuumPlanarSpatial_outerWindowGerm
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (J : JetKernel p) (E : Finset CoefficientRgEdge) (t : CoefficientRgFiniteSource E) : Raw :=
  fun n α x => coefficientRgFirstStepSourceField marked p t n α x +
    (vacuumPlanarSpatial_outerWindowRaw ordinary marked J [] n α x -
      coefficientRgFirstStepSourceField marked p (0 : CoefficientRgFiniteSource E) n α x)

/-- Each physical edge in the source window has its own coordinate. An
edge outside the window gives the zero direction. -/
@[expose] noncomputable def vacuumPlanarSpatial_outerWindowDirection
    (E : Finset CoefficientRgEdge) (e : CoefficientRgEdge) : CoefficientRgFiniteSource E :=
  if h : e ∈ E then Pi.single ⟨e,h⟩ 1 else 0

/-- Analyticity of the actual source series transfers to the compensated
window germ without changing any positive labelled coefficient. -/
theorem vacuumPlanarSpatial_outerWindowGerm_analyticAt
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (J : JetKernel p) (E : Finset CoefficientRgEdge)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm marked a c ρ < ⊤)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    AnalyticAt ℂ (fun t => vacuumPlanarSpatial_outerWindowGerm ordinary marked J E t n α x) 0 := by
  obtain ⟨_, _, h⟩ :=
    coefficientRgFirstStepSourceField_analyticAt_of_markedNorm marked a c ρ hρ hw p E n α x
  exact h.analyticAt.add analyticAt_const

/-- All labelled Taylor coefficients on the finite ambient support,
including a repeated edge and the empty compensated coefficient,
are the original ordered window coefficients. -/
theorem vacuumPlanarSpatial_outerWindowGerm_taylor
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (J : JetKernel p) (E : Finset CoefficientRgEdge)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm marked a c ρ < ⊤)
    (w : SourceWord) :
    vacuumPlanarSpatialTaylorInput (vacuumPlanarSpatial_outerWindowGerm ordinary marked J E)
      (vacuumPlanarSpatial_outerWindowDirection E) 0 w =
      if ∀ e ∈ w, e ∈ E then vacuumPlanarSpatial_outerWindowRaw ordinary marked J w else 0 := by
  classical
  funext n α x
  let f (t : CoefficientRgFiniteSource E) := vacuumPlanarSpatial_outerWindowGerm ordinary marked J E t n α x
  let v := vacuumPlanarSpatial_outerWindowDirection E
  have hf : AnalyticAt ℂ f 0 :=
    vacuumPlanarSpatial_outerWindowGerm_analyticAt ordinary marked J E a c ρ hρ hw n α x
  have hd : List.ofFn (v ∘ w.get) = w.map v := List.ofFn_getElem_eq_map w v
  simp only [vacuumPlanarSpatialTaylorInput]
  change (w.length.factorial : ℂ)⁻¹ * sourceDirectionalDerivative (w.map v) f 0 = _
  rw [← hd, sourceDirectionalDerivative_ofFn hf]
  by_cases hE : ∀ e ∈ w, e ∈ E
  · rw [ite_eq_left hE]
    cases w with
    | nil =>
      simp only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        iteratedFDeriv_zero_apply, f, vacuumPlanarSpatial_outerWindowGerm]
      ring
    | cons e es =>
      let w : SourceWord := e :: es
      let F (t : CoefficientRgFiniteSource E) := coefficientRgFirstStepSourceField marked p t n α x
      let u (i : Fin w.length) : E := ⟨w.get i, hE _ (List.get_mem _ _)⟩
      have hv : (v ∘ w.get) = fun i => Pi.single (u i) 1 := by
        funext i
        exact dite_eq_left (hE _ (List.get_mem _ _))
      have hn : w.length ≠ 0 := by simp [w]
      obtain ⟨_, _, hF⟩ :=
        coefficientRgFirstStepSourceField_analyticAt_of_markedNorm marked a c ρ hρ hw p E n α x
      let k := vacuumPlanarSpatial_outerWindowRaw ordinary marked J [] n α x - F 0
      change (w.length.factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ w.length (fun t => F t + k) 0 (v ∘ w.get) =
        firstStepOrderedSourceEndpoint marked p (e,es) n α x
      have hFd : ContDiffAt ℂ (w.length : ℕ∞ω) F 0 := hF.analyticAt.contDiffAt
      change (w.length.factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ w.length (F + fun _ => k) 0 (v ∘ w.get) = _
      rw [hv, iteratedFDeriv_add_apply hFd (contDiffAt_const (c := k)),
        iteratedFDeriv_const_of_ne hn, Pi.zero_apply, add_zero]
      exact (firstStepOrderedSourceEndpoint_eq_readout_of_markedNorm
        marked p a c ρ hρ hw (e,es) E hE n α x).symm
  · rw [ite_eq_right hE]
    push Not at hE
    obtain ⟨u, hu, hne⟩ := hE
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
    have hz : (v ∘ w.get) i = 0 := by
      change v (w.get i) = 0
      rw [hi]
      exact dite_eq_right hne
    rw [(iteratedFDeriv ℂ w.length f 0).map_coord_zero i hz, mul_zero]
    rfl

private theorem vacuumPlanarSpatial_subword_subset
    {s : ℕ} (w : SourceWord) (owner : Fin w.length → Fin s) (i : Fin s) :
    subword w owner i ⊆ w := by
  intro u hu
  obtain ⟨v, hv, h⟩ := List.mem_filterMap.mp hu
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
  split_ifs at h with hi
  simp only [Option.some.injEq] at h
  exact h ▸ List.get_mem w j

/-- Restricting the source alphabet preserves the corrected coefficient
for any word in that alphabet. Each child is assigned a subword of the
same original word. -/
theorem vacuumPlanarSpatial_orderedField_congr_on_sourceWindow
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U K : SourceWord → Raw) (E : Finset CoefficientRgEdge) (w : SourceWord)
    (hw : ∀ e ∈ w, e ∈ E) (h : ∀ u, (∀ e ∈ u, e ∈ E) → U u = K u) :
    orderedField g U w = orderedField g K w := by
  have hAllocation {r : ℕ} (R : (Fin r → Raw) → ℂ) :
      allocate w U R = allocate w K R := by
    unfold allocate
    apply congrArg (fun y : ℂ => (w.length.factorial : ℂ)⁻¹ * y)
    apply Finset.sum_congr rfl
    intro owner _
    have hchildren : (fun i => U (subword w owner i)) = fun i => K (subword w owner i) := by
      funext i
      exact h _ (fun e he => hw e (vacuumPlanarSpatial_subword_subset w owner i he))
    exact congrArg (fun Q => (∏ i, ((subword w owner i).length.factorial : ℂ)) * R Q) hchildren
  funext n α x
  simp only [orderedField, h w hw, hAllocation]

end TiltedIsing.Impl.RG.Packet3


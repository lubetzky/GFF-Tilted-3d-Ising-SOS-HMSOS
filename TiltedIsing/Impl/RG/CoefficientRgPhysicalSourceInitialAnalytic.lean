-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTaylor
public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTreeLength
import Mathlib.Tactic

/-! # Analyticity of the first-step source field on its marked radius -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal NNReal

/-- A nonempty field support can be rooted at any of its field occurrences.
The marked norm then bounds the absolute source coefficient sum at that
support, at the full common radius (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem coefficientRgFirstStepSourcePart_summable_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (S : Finset FieldOccurrence) (hS : S.Nonempty) (F : Finset CoefficientRgEdge) :
    Summable fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else
        ‖w S m‖ * (ρ : ℝ) ^ m.toMultiset.toList.length := by
  classical
  obtain ⟨x, hx⟩ := hS
  have hmem (m : FirstBulkSourceMultiIndex) : x ∈ firstBulkSourceMarkedSupport S m :=
    (mem_firstBulkSourceMarkedSupport x S m).mpr (Or.inl hx)
  let M (m : FirstBulkSourceMultiIndex) :=
    ‖w S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
      Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))
  have hM (m : FirstBulkSourceMultiIndex) : 0 ≤ M m := by
    dsimp only [M]
    have hc : 0 ≤ (c : ℝ) := c.property.le
    positivity
  have hsum : (∑' m, ENNReal.ofReal (M m)) ≤ firstBulkSourceMarkedNorm w a c ρ := by
    unfold firstBulkSourceMarkedNorm
    refine le_trans ?_ (le_iSup _ x)
    refine le_trans ?_ (ENNReal.le_tsum S)
    apply le_of_eq
    exact tsum_congr fun m => (ite_eq_left (hmem m)).symm
  have hMsum : Summable M := by
    simpa only [ENNReal.toReal_ofReal (hM _)] using ENNReal.summable_toReal (hsum.trans_lt h).ne
  let cS := c.val ^ S.card
  have hcS : 0 < cS := pow_pos c.property _
  apply (hMsum.mul_left cS⁻¹).of_nonneg_of_le (fun _ => by split <;> positivity)
  intro m
  split
  · exact mul_nonneg (inv_nonneg.mpr hcS.le) (hM m)
  have hlen : firstBulkSourceDegree m = m.toMultiset.toList.length := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    rfl
  have htree : 0 ≤ anchoredTreeLength (firstBulkSourceMarkedSupport S m) :=
    (Real.sqrt_nonneg _).trans (sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength (hmem m) (hmem m))
  have hE := Real.one_le_exp (mul_nonneg a.property.le htree)
  rw [← hlen]
  calc
    _ ≤ (‖w S m‖ * (ρ : ℝ) ^ firstBulkSourceDegree m) *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)) :=
      le_mul_of_one_le_right (by positivity) hE
    _ = cS⁻¹ * M m := by
      change _ = cS⁻¹ * (‖w S m‖ * cS * _ * _)
      field_simp

/-- The degreewise initial field derivative exists at the actual
sourced first integration. The common marked radius supplies a Taylor
ball for each support coefficient. Ordered kernel signs and Fermi phases
are fixed scalars in the source variables (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (F : Finset CoefficientRgEdge)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    AnalyticAt ℂ (fun A : CoefficientRgFiniteSource F =>
      coefficientRgFirstStepSourceField w p A n α x) 0 := by
  letI : DecidableEq FieldOccurrence := LinearOrder.toDecidableEq
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · let labels := fun i => (α i).1
    let occ := initialEndpoint_originalTuple labels (fun i => -x i)
    let S := Finset.univ.image occ
    have hS : S.Nonempty := ⟨occ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    obtain ⟨P, hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
      (fun _ m => w S m) F (show (0 : ℝ) < ρ by exact_mod_cast hρ)
      (coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ h S hS F)
    have hU : AnalyticAt ℂ (fun A : CoefficientRgFiniteSource F =>
        coefficientRgFirstStepSourcePart w A S) 0 := hP.analyticAt
    have hsign : AnalyticAt ℂ (fun _ : CoefficientRgFiniteSource F =>
        initialEndpoint_orderingSign occ) 0 := analyticAt_const
    have hphase : AnalyticAt ℂ (fun _ : CoefficientRgFiniteSource F =>
        infraredFermiPhase p labels x) 0 := analyticAt_const
    simpa only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hn,
      coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, labels, occ, S]
      using (hsign.fun_mul hU).fun_mul hphase
  · simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_right hn]
    exact analyticAt_const

/-- The initial scale of the actual sourced recursion is differentiable
along every finite source direction, from the same marked norm. This
is the starting scale of the differentiation in the proof of Proposition 5.31 [`prop:source-flow-bound`]. -/
theorem coefficientRgPhysicalSource_differentiable_zeroScale_of_markedNorm
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {F : Finset CoefficientRgEdge} (u : CoefficientRgFiniteSource F)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    DifferentiableAt ℂ
      (fun t : ℂ => sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField w D.shell.p) 0 (t • u) n α x) 0 := by
  have hfield := (coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    w a c ρ hρ h D.shell.p F n α x).differentiableAt
  have hu : DifferentiableAt ℂ (fun t : ℂ => t • u) 0 :=
    differentiableAt_id.smul_const u
  have hf : DifferentiableAt ℂ (fun A : CoefficientRgFiniteSource F =>
      coefficientRgFirstStepSourceField w D.shell.p A n α x) ((0 : ℂ) • u) := by
    simpa only [zero_smul] using hfield
  exact hf.comp 0 hu

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDiscKernel
import Mathlib.Tactic

/-! # First-step source mass in the coordinates of the contraction -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

private theorem sourceAnchoredAreaWeight_at_shift (κ s : ℝ) {n : ℕ}
    (u : ℤ × ℤ) (x : Fin n → ℤ × ℤ) :
    sourceAnchoredAreaWeight κ s u (fun j => x j + u) =
      sourceAnchoredAreaWeight κ s 0 x := by
  have he : Fin.cons u (fun j => x j + u) =
      fun j => (Fin.cons (0 : ℤ × ℤ) x : Fin (n + 1) → ℤ × ℤ) j + u := by
    funext j
    exact Fin.cases (by simp) (fun k => by simp) j
  simp only [sourceAnchoredAreaWeight, he, jetPositionWeight, jetPositionDiameter_translate]

/-- The actual first-step source field, in coordinates relative to the black
end of the marked edge. Translating the arguments retains their absolute
Fermi phases (Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
@[expose] noncomputable def coefficientRgFirstStepCenteredSourceField
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) (t : ℂ) : SourceRGRawKernel :=
  fun n α x => coefficientRgFirstStepSourceField (F := {e}) w p
    (fun _ => t) n α (fun j => x j + (-(firstTreePlanarOccurrence (blackVertex e.1)).2))

/-- A summable real majorant on the full contraction configurations controls
both initial slots throughout the half-radius disc. Extension by zero in the
jet labels and translation to the marked origin preserve the degree bound
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepCenteredSourceField_discMass_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {η κ s : ℝ} (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hκ : 0 ≤ κ) (hs : 0 < s) (hb : κ * Real.sqrt s ≤ b.val)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) (n : ℕ) :
    ∃ P : (Fin n → JetLeg × (ℤ × ℤ)) → ℝ,
      (∀ z, 0 ≤ P z) ∧ Summable P ∧
      (∀ z t, t ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2) →
        let f (v : ℂ) := coefficientRgFirstStepCenteredSourceField w p e v n
          (fun i => (z i).1) (fun i => (z i).2)
        let W := sourceAnchoredAreaWeight κ s 0 (fun i => (z i).2)
        W * ‖deriv f t‖ ≤ P z ∧ W * ‖f t‖ ≤ P z * ‖t‖) ∧
      ENNReal.ofReal (∑' z, P z) ≤
        ENNReal.ofReal ((s ^ 2)⁻¹ / c.val ^ n) *
          (((2 : ℝ≥0∞) ^ n * (n.factorial : ℝ≥0∞)) *
            (ENNReal.ofReal (2 / (ρ : ℝ)) * firstBulkSourceMarkedNorm w a c ρ)) := by
  classical
  obtain ⟨Q, hQ₀, hQ, hmass⟩ :=
    coefficientRgFirstStepSourceField_singleEdgeDiscSlots_of_markedNorm w a b c ρ hρ h
      hη hmargin hκ hs hb p e n
  let X := ℤ × ℤ
  let u : X := -(firstTreePlanarOccurrence (blackVertex e.1)).2
  let valid (z : Fin n → JetLeg × X) := ∀ i, (z i).1.2 = JetMultiIndex.zero
  let P (z : Fin n → JetLeg × X) :=
    if valid z then Q (fun i => (z i).1.1) (fun i => (z i).2 + u) else 0
  let E : {z : Fin n → JetLeg × X // valid z} ≃ (Fin n → Fin 4) × (Fin n → X) :=
    { toFun := fun z => (fun i => (z.val i).1.1, fun i => (z.val i).2 + u)
      invFun := fun q => ⟨fun i => ((q.1 i, JetMultiIndex.zero), q.2 i - u), fun _ => rfl⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext i
        exact Prod.ext (Prod.ext rfl (z.property i).symm) (add_sub_cancel_right _ _)
      right_inv := by
        intro q
        exact Prod.ext rfl (funext fun i => sub_add_cancel _ _) }
  have hP₀ (z) : 0 ≤ P z := by
    dsimp only [P]
    split_ifs
    · exact hQ₀ _ _
    · exact le_rfl
  have hsum : (∑' z, ENNReal.ofReal (P z)) =
      ∑' α, ∑' x, ENNReal.ofReal (Q α x) := by
    let T (z : Fin n → JetLeg × X) :=
      ENNReal.ofReal (Q (fun i => (z i).1.1) (fun i => (z i).2 + u))
    calc
      _ = ∑' z, (Set.ofPred valid).indicator T z := by
        apply tsum_congr
        intro z
        by_cases hz : valid z
        · rw [Set.indicator_of_mem (show z ∈ Set.ofPred valid from hz)]
          simp only [P, T, ite_eq_left hz]
        · rw [Set.indicator_of_notMem (show z ∉ Set.ofPred valid from hz)]
          simp only [P, ite_eq_right hz, ENNReal.ofReal_zero]
      _ = ∑' z : {z : Fin n → JetLeg × X // valid z}, T z.val :=
        (tsum_subtype (Set.ofPred valid) T).symm
      _ = ∑' q : (Fin n → Fin 4) × (Fin n → X), ENNReal.ofReal (Q q.1 q.2) :=
        E.tsum_eq (fun q => ENNReal.ofReal (Q q.1 q.2))
      _ = _ := ENNReal.tsum_prod (f := fun α x => ENNReal.ofReal (Q α x))
  have hfin : (∑' z, ENNReal.ofReal (P z)) ≠ ⊤ := by
    rw [hsum]
    apply ne_of_lt (hmass.trans_lt _)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤)) (ENNReal.natCast_lt_top _))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h))
  have hP : Summable P := by
    simpa only [ENNReal.toReal_ofReal (hP₀ _)] using ENNReal.summable_toReal hfin
  refine ⟨P, hP₀, hP, ?_, ?_⟩
  · intro z t ht f W
    by_cases hz : valid z
    · have hα : (fun i => (z i).1) = fun i => ((z i).1.1, JetMultiIndex.zero) :=
        funext fun i => Prod.ext rfl (hz i)
      have hf : f = fun v : ℂ => coefficientRgFirstStepSourceField (F := {e}) w p
          (fun _ => v) n (fun i => ((z i).1.1, JetMultiIndex.zero)) (fun i => (z i).2 + u) := by
        funext v
        unfold f coefficientRgFirstStepCenteredSourceField
        rw [hα]
      rw [hf]
      have hslot := hQ (fun i => (z i).1.1) (fun i => (z i).2 + u) t ht
      have hW : sourceAnchoredAreaWeight κ s (-(firstTreePlanarOccurrence (blackVertex e.1)).2)
          (fun i => (z i).2 + u) = W :=
        sourceAnchoredAreaWeight_at_shift κ s u (fun i => (z i).2)
      simpa only [P, ite_eq_left hz, hW] using hslot
    · have hf : f = fun _ : ℂ => 0 := by
        funext v
        have hn : ¬ (2 ≤ n ∧ ∀ i, (z i).1.2 = JetMultiIndex.zero) :=
          fun H => hz H.2
        simp only [f, coefficientRgFirstStepCenteredSourceField,
          coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_right hn]
      simp [P, hz, hf]
  · rw [ENNReal.ofReal_tsum_of_nonneg hP₀ hP, hsum]
    exact hmass

end TiltedIsing.Impl.RG

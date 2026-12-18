-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDiscMoment
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesMomentSummability
import Mathlib.Tactic

/-! # Ordered first-step source moments -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ENNReal

/-- The disc derivative bounds of the first-step marked support norm
pass to the actual raw ordered coefficients. The (2^n n!) factor
counts the Fermi flavors and orderings before the normalization of the
ordered expansion (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourceField_singleEdgeOrderedMoment_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (r : ℕ) {η : ℝ} (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) (n : ℕ) :
    let m : FirstBulkSourceMultiIndex := Finsupp.single e 1
    ∃ M : Finset FieldOccurrence → ℝ,
      (∀ S, 0 ≤ M S) ∧
      (∀ (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
        (t : ℂ), t ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2) →
        let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
        ‖deriv (fun z : ℂ => coefficientRgFirstStepSourceField
          (F := {e}) w p (fun _ => z) n α x) t‖ ≤
          if Function.Injective v then M (Finset.univ.image v) else 0) ∧
      (∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
        let v := initialEndpoint_originalTuple α x
        let S := Finset.univ.image v
        let L := anchoredTreeLength (firstBulkSourceMarkedSupport S m)
        if Function.Injective v then ENNReal.ofReal
          (M S * c.val ^ S.card * (L ^ r * Real.exp (b.val * L))) else 0) ≤
        ((2 : ℝ≥0∞) ^ n * (n.factorial : ℝ≥0∞)) *
          (ENNReal.ofReal ((2 / (ρ : ℝ)) * ((r.factorial : ℝ) / η ^ r)) *
            firstBulkSourceMarkedNorm w a c ρ) := by
  intro m
  obtain ⟨M, hM, hderiv, hmoment⟩ :=
    coefficientRgFirstStepSourcePart_singleEdgeDiscMoment_of_markedNorm w a b c ρ hρ h r hη hmargin e
  refine ⟨M, hM, ?_, ?_⟩
  · intro α x t ht v
    by_cases hz : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
    · let S := Finset.univ.image v
      have hS : S.Nonempty := ⟨v ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hD := ((coefficientRgFirstStepSourcePart_singleEdgeDerivative_of_markedNorm
        w a c ρ hρ h S hS e).2 t ht).1.hasDerivAt
      have himage : @Finset.image (Fin n) FieldOccurrence LinearOrder.toDecidableEq v Finset.univ =
          S := by
        ext y
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      have he : deriv (fun z : ℂ => coefficientRgFirstStepSourceField
          (F := {e}) w p (fun _ => z) n α x) t =
          coefficientRgTorusFirstStepOrderedBulkKernel
            (fun U => deriv (fun z : ℂ =>
              coefficientRgFirstStepSourcePart w (F := {e}) (fun _ => z) U) t)
            p n (fun i => (α i).1) x := by
        simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hz,
          coefficientRgTorusFirstStepOrderedBulkKernel,
          initialEndpoint_orderedSupport]
        change deriv (fun z => initialEndpoint_orderingSign v *
          coefficientRgFirstStepSourcePart w (F := {e}) (fun _ => z)
            (@Finset.image (Fin n) FieldOccurrence LinearOrder.toDecidableEq v Finset.univ) *
          infraredFermiPhase p (fun i => (α i).1) x) t = _
        rw [himage]
        exact ((hD.const_mul (initialEndpoint_orderingSign v)).mul_const
          (infraredFermiPhase p (fun i => (α i).1) x)).deriv
      rw [he, coefficientRgTorusFirstStepOrderedBulkKernel_eq_reflected,
        initialEndpoint_fermiKernel_norm]
      split_ifs
      · exact hderiv S hS t ht
      · exact le_rfl
    · simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_right hz,
        deriv_const, norm_zero]
      split_ifs
      · exact hM _
      · exact le_rfl
  · let B (S : Finset FieldOccurrence) :=
      let L := anchoredTreeLength (firstBulkSourceMarkedSupport S m)
      ENNReal.ofReal (M S * c.val ^ S.card * (L ^ r * Real.exp (b.val * L)))
    let f (v : Fin n → FieldOccurrence) :=
      if Function.Injective v then B (Finset.univ.image v) else 0
    calc
      _ ≤ (2 : ℝ≥0∞) ^ n * ∑' v, f v := initialEndpoint_flavor_tsum_le n f
      _ = ((2 : ℝ≥0∞) ^ n * (n.factorial : ℝ≥0∞)) *
          ∑' S : Finset FieldOccurrence, if S.card = n then B S else 0 := by
        have heq : (∑' v, f v) =
            ∑' v : Fin n → FieldOccurrence,
              @ite ℝ≥0∞ (Function.Injective v)
                (@Fintype.decidableInjectiveFintype _ _ (fun x y => Classical.propDecidable (x = y))
                  (Fin.fintype n) v)
                (B (@Finset.image (Fin n) FieldOccurrence
                  (fun x y => Classical.propDecidable (x = y)) v Finset.univ)) 0 := by
          apply tsum_congr
          intro v
          have hv : Finset.univ.image v =
              @Finset.image (Fin n) FieldOccurrence (fun x y => Classical.propDecidable (x = y))
                v Finset.univ := by
            ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
          by_cases hi : Function.Injective v <;> simp only [f, hi, ite_true, ite_false, hv]
        rw [heq, initialEndpoint_injectiveTuple_tsum n B, mul_assoc]
      _ ≤ _ := by
        have hle : (∑' S : Finset FieldOccurrence, if S.card = n then B S else 0) ≤
            ∑' S, B S := by
          apply ENNReal.tsum_le_tsum
          intro S
          split_ifs
          · exact le_rfl
          · exact bot_le
        exact mul_le_mul' le_rfl (hle.trans hmoment)

end TiltedIsing.Impl.RG

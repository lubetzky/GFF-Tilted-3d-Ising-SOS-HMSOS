-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import Mathlib.Tactic

/-! # Evaluation of the signed ordinary C.3 restart in the coupling -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The positive coupling orders of the pinned UV endpoint give one finite,
pinned coefficient measure at each degree. The joint degree budget controls
the evaluated measures, including on collision diagonals (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3OrdinarySeed_of_orderMass
    (V : (f : ℕ) → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hzero : ∀ f < 2, ∀ α r, V f α r = 0)
    (hpin : ∀ f (hf : 2 ≤ f) α r, ∀ᵐ x ∂(V f α r).variation, x (.inl ⟨0, by omega⟩) = 0)
    (κ a : ℝ) (hκ : 0 ≤ κ) (ha : 0 < a) (u : ℂ) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hMass : (∑' f, ENNReal.ofReal (a^f) * ∑' r : ℕ,
      ‖u^(r+1)‖ₑ * ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V f α (r+1)).variation) ≤ B) :
    ∃ (hfinite : ∀ f α, (∑' r : ℕ, (u^(r+1) • V f α (r+1)).variation univ) ≠ ⊤),
      let ν f α := referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V f α (r+1)) (hfinite f α)
      (∀ f < 2, ∀ α, ν f α = 0) ∧
      (∀ f α, IsFiniteMeasure (ν f α).variation) ∧
      (∀ f (hf : 2 ≤ f) α, ∀ᵐ x ∂(ν f α).variation, x (.inl ⟨0, by omega⟩) = 0) ∧
      (∑' f, ENNReal.ofReal (a^f) *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤ B := by
  classical
  let W (f : ℕ) (α : Fin f → Bool × Bool) (r : ℕ) := u^(r+1) • V f α (r+1)
  let w (f : ℕ) := referencePlanar_steinerWeight (I := Fin f ⊕ Fin 0) κ
  let J (f r : ℕ) := ‖u^(r+1)‖ₑ * ∑ α, ∫⁻ x, w f x ∂(V f α (r+1)).variation
  have hDegree (f : ℕ) : (∑' r, J f r) ≠ ⊤ := by
    have h : ENNReal.ofReal (a^f) * (∑' r, J f r) ≠ ⊤ :=
      ne_top_of_le_ne_top hB ((ENNReal.le_tsum (f := fun k => ENNReal.ofReal (a^k) *
        ∑' r, J k r) f).trans hMass)
    exact (ENNReal.lt_top_of_mul_ne_top_right h
      (ENNReal.ofReal_pos.mpr (pow_pos ha f)).ne').ne
  have hWeight (f : ℕ) (α : Fin f → Bool × Bool) (r : ℕ) :
      (∫⁻ x, w f x ∂(W f α r).variation) =
        ‖u^(r+1)‖ₑ * ∫⁻ x, w f x ∂(V f α (r+1)).variation := by
    simp only [W, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, enorm_eq_nnnorm]
  have hFinite (f : ℕ) (α : Fin f → Bool × Bool) :
      (∑' r, (W f α r).variation univ) ≠ ⊤ := by
    by_cases hf : 2 ≤ f
    · letI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
      refine ne_top_of_le_ne_top (hDegree f) (ENNReal.tsum_le_tsum fun r => ?_)
      rw [← lintegral_one]
      have hsingle := Finset.single_le_sum
        (f := fun β => ∫⁻ x, w f x ∂(V f β (r+1)).variation)
        (fun _ _ => bot_le) (Finset.mem_univ α)
      exact (lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ)).trans
        ((hWeight f α r).le.trans (mul_le_mul' le_rfl hsingle))
    · simp [W, hzero f (by omega)]
  refine ⟨hFinite, ?_, ?_, ?_, ?_⟩
  · intro f hf α
    ext S hS
    simp [referenceUV_sumCoefficients, hzero f hf]
  · exact fun f α => referencePlanar_endpointSeries_finite (W f α) (hFinite f α)
  · intro f hf α
    exact referenceTorus_sumCoefficients_ae (fun r => V f α (r+1)) (fun r => u^(r+1))
      (hFinite f α) _ (fun r => hpin f hf α (r+1))
  · refine (ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl ?_).trans hMass
    calc
      _ ≤ ∑ α, ∑' r, ‖u^(r+1)‖ₑ * ∫⁻ x, w f x ∂(V f α (r+1)).variation := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (lintegral_mono' (referenceUV_sumCoefficients_variation_le
          (W f α) (hFinite f α)) le_rfl).trans_eq ?_
        rw [lintegral_sum_measure]
        exact tsum_congr (hWeight f α)
      _ = ∑' r, J f r := by
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        apply tsum_congr
        intro r
        simp only [J, Finset.mul_sum]

end TiltedIsing.Impl.Reference

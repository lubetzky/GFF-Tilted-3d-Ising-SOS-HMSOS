-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProductDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerTrace
import Mathlib.Tactic

/-! # Cutoff difference of the transported C.3 quartic product -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem quartic_input_point_le
    (F : (Fin 1 → Bool) → (Fin 2 → Bool × Bool) → ℝ≥0∞)
    (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
    F c a ≤ ∑ d, ∑ b, F d b :=
  (Finset.single_le_sum (f := F c) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun d => ∑ b, F d b) (fun _ _ => zero_le) (Finset.mem_univ c))

/-- The quartic cutoff product difference is bounded with
one difference of a marked quadratic input at a time. -/
theorem nativeUVC3TopQuarticProduct_difference_mass_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ : ℝ) (hκ : 0 ≤ κ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    let v := nativeUVTorusPotential L width hL hw
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    let μ (t : NativeUVC3TopDilation) (n k : ℕ) (c : Fin 1 → Bool) (β : Fin 2 → Bool × Bool) :=
      nativeUVC3TopCoefficient L width hL hw t h n k c β (.inr 0)
    let f (ν : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂ν.variation
    let t (z : NativeUVC3TopDilation) (n k : ℕ) :=
      ∑ c, ∑ β, f (μ z n k c β)
    let δ (k : ℕ) := ∑ c, ∑ β, f (μ top M k c β - μ top' M' k c β)
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(nativeUVC3TopQuarticProduct r L hL top h M width hw α j -
        nativeUVC3TopQuarticProduct r L hL top' h M' width hw α j).variation) ≤
      e * ∑ k ∈ Finset.range (r+1), (δ k*t top M (r-k)+t top' M' k*δ (r-k)) := by
  classical
  intro v e μ f t δ
  let K := Finset.range (r+1)
  let m (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation
  let P (z : NativeUVC3TopDilation) (n k : ℕ) (β : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :=
    referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 2) (q₁ := 0) (q₂ := 0) L v j
      (μ z n k (fun _ => true) (β ∘ Fin.castAdd 2))
      (μ z n (r-k) (fun _ => false) (β ∘ Fin.natAdd 2))
  let W (z : NativeUVC3TopDilation) (n : ℕ) (_ : Fin 0 → Bool)
      (β : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :=
    ∑ k ∈ K, P z n k β j
  let E := e*∑ k ∈ K, (δ k*t top M (r-k)+t top' M' k*δ (r-k))
  have hu (z : NativeUVC3TopDilation) (n k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
      IsFiniteMeasure (μ z n k c a).variation := by
    have : Nonempty (Fin (k+1)) := ⟨⟨0, by omega⟩⟩
    exact topCoefficient_finiteVariation L hL width hw hv z h n c a (.inr 0)
  have ha (z : NativeUVC3TopDilation) (n k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
      ∀ᵐ x ∂(μ z n k c a).variation, x (.inr 0) = 0 := by
    have : Nonempty (Fin (k+1)) := ⟨⟨0, by omega⟩⟩
    exact nativeUVC3TopCoefficient_pin_ae L width hL hw hv z h n c a (.inr 0)
  have h₁ (z : NativeUVC3TopDilation) (n k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
      f (μ z n k c a) ≤ t z n k :=
    quartic_input_point_le (fun d b => f (μ z n k d b)) c a
  have h₂ (k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) : f (μ top M k c a-μ top' M' k c a) ≤ δ k :=
    quartic_input_point_le (fun d b => f (μ top M k d b-μ top' M' k d b)) c a
  have hW (c : Fin 0 → Bool) (β : Fin 4 → Bool × Bool) (a : Fin 4 ⊕ Fin 0) :
      m (W top M c β a-W top' M' c β a) ≤ E := by
    unfold E m W
    rw [← Finset.sum_sub_distrib]
    refine (lintegral_mono' (VectorMeasure.variation_finsetSum_le K _) le_rfl).trans ?_
    rw [lintegral_finsetSum_measure, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    let c₁ : Fin 1 → Bool := fun _ => true
    let c₂ : Fin 1 → Bool := fun _ => false
    let a₁ : Fin 2 → Bool × Bool := β ∘ Fin.castAdd 2
    let a₂ : Fin 2 → Bool × Bool := β ∘ Fin.natAdd 2
    have := hu top M k c₁ a₁
    have := hu top' M' k c₁ a₁
    have := hu top M (r-k) c₂ a₂
    have := hu top' M' (r-k) c₂ a₂
    have H := referenceUV_torusSourceProduct_difference_steinerVariation_le
      (f₁ := 2) (f₂ := 2) (q₁ := 0) (q₂ := 0) L κ hκ v hv a
      (μ top M k c₁ a₁) (μ top' M' k c₁ a₁) (μ top M (r-k) c₂ a₂) (μ top' M' (r-k) c₂ a₂)
      (ha top M k c₁ a₁) (ha top' M' k c₁ a₁) (ha top M (r-k) c₂ a₂) (ha top' M' (r-k) c₂ a₂)
    exact H.trans ((mul_le_mul' (add_le_add (mul_le_mul' (h₂ k c₁ a₁) (h₁ top M (r-k) c₂ a₂))
      (mul_le_mul' (h₁ top' M' k c₁ a₁) (h₂ (r-k) c₂ a₂))) (le_rfl (a := e))).trans_eq (mul_comm _ _))
  change m (referenceUV_symmetrizeCoefficient (W top M) Fin.elim0 α j -
    referenceUV_symmetrizeCoefficient (W top' M') Fin.elim0 α j) ≤ E
  rw [← referenceUV_symmetrizeCoefficient_sub]
  refine (referenceUV_symmetrizeCoefficient_steinerVariation_le L κ _ Fin.elim0 α j).trans ?_
  calc
    _ ≤ ‖((Nat.factorial 4 : ℂ)*(Nat.factorial 0 : ℂ))⁻¹‖ₑ *
      ∑ _ : Equiv.Perm (Fin 4), ∑ _ : Equiv.Perm (Fin 0), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ =>
        hW (Fin.elim0 ∘ u.symm) (α ∘ s.symm) ((s.sumCongr u) j))
    _ = E := by
      have hf : Nat.factorial 4 = 24 := by decide
      have hc : ‖(24 : ℂ)‖ₑ = 24 := by
        rw [← ofReal_norm, show (24 : ℂ) = (↑(24 : ℕ) : ℂ) from rfl, Complex.norm_natCast]
        norm_num
      simp only [hf, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, mul_one]
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        hf, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, nsmul_eq_mul, one_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The quartic cutoff derivative costs a bounded opposite-source trace
and the variation of the difference of the signed one-source products.
Both upper cutoff parameters can vary. -/
theorem nativeUVC3TopQuartic_couplingDerivative_difference_norm_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 4 ⊕ Fin 0) (α : Fin 4 → Bool × Bool) :
    let b : Fin 0 → Bool := Fin.elim0
    let χ := Fin.addCases b (fun i : Fin 2 => decide (i = 0))
    let K t n := nativeUVC3TopCoefficient L width hL hw t h n (r+1) b α j
    let T t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α
      (referenceUV_keepSourcePair j)
    let W t n := nativeUVC3TopQuarticProduct r L hL t h n width hw α j
    ((r+1 : ℕ) : ℝ≥0∞) *
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(K top M-K top' M').variation) ≤
      (2 * ENNReal.ofReal C) *
        (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(T top M-T top' M').variation) +
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W top M-W top' M').variation) := by
  intro b χ K T W
  let v := nativeUVTorusPotential L width hL hw
  let c := ((r+1 : ℕ) : ℂ)
  obtain ⟨_, _, _, _, _, _, hb⟩ := nativeUVTorusPotential_uniformBounds width 0 hw le_rfl
  have hv := (hb L hL hside).continuous
  have hTrace (t : NativeUVC3TopDilation) (n : ℕ) (hn : h ≤ n+1) :
      c • K t n = referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • T t n) + W t n :=
    nativeUVC3TopQuartic_couplingDerivative r L width hL hw hside t h n hn j α
  have : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure (T top M).variation :=
    topCoefficient_finiteVariation L hL width hw hv top h M χ α _
  have : IsFiniteMeasure (T top' M').variation :=
    topCoefficient_finiteVariation L hL width hw hv top' h M' χ α _
  have : IsFiniteMeasure ((2 : ℂ) • T top M).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure ((2 : ℂ) • T top' M').variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (T top M-T top' M').variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure ((2 : ℂ) • (T top M-T top' M')).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  let trace := referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • (T top M-T top' M'))
  let prod := W top M - W top' M'
  have H : c • (K top M-K top' M') = trace + prod := by
    rw [smul_sub, hTrace top M hh, hTrace top' M' hh']
    unfold trace prod
    rw [smul_sub, referenceUV_torusSourcePairTrace_sub L v hv]
    abel
  have hsplit := (lintegral_mono' (μ := (trace + prod).variation)
    (ν := trace.variation + prod.variation) VectorMeasure.variation_add_le
    (le_rfl (a := referenceUV_torusSteinerWeight L κ))).trans_eq
    (lintegral_add_measure _ _ _)
  rw [← H, VectorMeasure.variation_smul, lintegral_smul_measure] at hsplit
  have hi := referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound
    b j κ hκ ((2 : ℂ) • (T top M-T top' M'))
  have hempty (p : Fin 0 → Prop) [DecidablePred p] :
      (Finset.univ.filter p).card = 0 := by simp
  dsimp only at hi
  rw [hempty, hempty, VectorMeasure.variation_smul, lintegral_smul_measure] at hi
  simp only [ENNReal.smul_def, smul_eq_mul] at hi hsplit
  have hc : ‖c‖₊ = ((r+1 : ℕ) : ℝ≥0) := Complex.nnnorm_natCast _
  have htwo : ‖(2 : ℂ)‖₊ = (2 : ℝ≥0) := Complex.nnnorm_natCast 2
  rw [hc, ENNReal.coe_natCast] at hsplit
  refine hsplit.trans (add_le_add ?_ le_rfl)
  simpa [trace, hc, htwo, ← mul_assoc, mul_comm (ENNReal.ofReal C) 2,
    VectorMeasure.variation_smul, lintegral_smul_measure] using hi

end TiltedIsing.Impl.Reference

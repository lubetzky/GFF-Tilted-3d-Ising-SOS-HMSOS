-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearModeReadout
import all TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearMassProjection
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import all TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearProbeLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import Mathlib.Tactic

/-! # Signed fermion projection of the finite-volume mass readout -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem bilinearSelected_finiteVariation {r q f : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) :
    IsFiniteMeasure ((referenceUV_bilinearSelectedCoefficient L v χ s j).anchoredLog
      L hL M h n j).variation := by
  let A := referenceUV_bilinearSelectedCoefficient L v χ s j
  have := referenceUV_withDensity_finiteVariation A.measure (A.logDensity L hL M h n)
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  change IsFiniteMeasure (((A.measure.withDensity (A.logDensity L hL M h n)
    (ContinuousLinearMap.mul ℝ ℂ)).map _).variation)
  infer_instance

private theorem bilinearOrdered_finiteVariation {r q f : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h n j).variation := by
  classical
  unfold referenceUV_torusOrderedBilinearCoefficient referenceUV_anchoredCoefficient
  have := referenceUV_finsetSum_finiteVariation (Finset.univ.filter fun s :
      {s // s ∈ referenceUV_bareSelections r q f} => referenceUV_bilinearRetainedWord χ s = α)
    (fun s => (referenceUV_bilinearSelectedCoefficient L v χ s j).anchoredLog L hL M h n j)
    (bilinearSelected_finiteVariation L hL v χ M h n j)
  infer_instance

private theorem bilinearOrdered_pair {r q f : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hT : Measurable T) (C : ℝ) (hC : ∀ x, ‖T x‖ ≤ C) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h n j]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
      ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bilinearRetainedWord χ s = α),
        ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ;
          (referenceUV_bilinearSelectedCoefficient L v χ s j).anchoredLog L hL M h n j] := by
  classical
  unfold referenceUV_torusOrderedBilinearCoefficient referenceUV_anchoredCoefficient
  rw [show ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ =
      (((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹ : ℝ) by
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast],
    referenceUV_pair_real_smul_vectorMeasure]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  apply VectorMeasure.integral_finsetSum_vectorMeasure
  intro s _
  have := bilinearSelected_finiteVariation L hL v χ M h n j s
  exact Integrable.of_bound hT.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private theorem bilinearProjected_pair {r : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities 1) (α : Fin 2 → Bool × Bool) (k : ℤ × ℤ) :
    let T := referenceUV_bilinearPhase (q := 1) L k 0 1
    let T' := referenceUV_bilinearPhase (q := 1) L k 1 0
    let β := α ∘ Equiv.swap 0 1
    let W := fun β => referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ β M h n (.inr 0)
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n (.inr 0)]) =
      (2 : ℂ)⁻¹ * ((∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; W α]) -
        ∫ᵛ x, T' x ∂[ContinuousLinearMap.mul ℝ ℂ; W β]) := by
  classical
  intro T T' β W
  let B := ContinuousLinearMap.mul ℝ ℂ
  let p : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let f (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) := x ∘ p.sumCongr (Equiv.refl (Fin 1))
  have hmap : Measurable f := Measurable.of_eval fun i => measurable_pi_apply _
  have hP : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℂ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hμ :
      referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n (.inr 0) =
        (2 : ℂ)⁻¹ • (W α - (W β).map f) := by
    unfold referenceUV_torusBilinearCoefficient referenceUV_symmetrizeBilinearCoefficient
    rw [sum_perm_finTwo]
    have ht (F : Equiv.Perm (Fin 1) → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :
        (∑ t, F t) = F 1 :=
      Fintype.sum_eq_single 1 (fun t ht => (ht (Subsingleton.elim t 1)).elim)
    rw [ht, ht]
    have hs : (Equiv.swap (0 : Fin 2) 1).symm = Equiv.swap 0 1 := Equiv.symm_swap _ _
    have hOne : (Equiv.Perm.sign (Equiv.refl (Fin 2)) : ℂ) = 1 := by
      change (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℂ) = 1
      simp
    simp only [Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one, mul_one,
      Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, Equiv.sumCongr_refl,
      Equiv.sumCongr_apply, hs, hOne, one_smul, hP, neg_smul, ← sub_eq_add_neg]
    change (2 : ℂ)⁻¹ • ((W α).map id - (W β).map f) = _
    rw [VectorMeasure.map_id]
  have hT : Continuous T := referenceUV_bilinearPhase_continuous _ _ _ _
  have hT' : Continuous T' := referenceUV_bilinearPhase_continuous _ _ _ _
  have hnorm (x) : ‖T x‖ ≤ 1 := (referenceUV_bilinearPhase_norm _ _ _ _ x).le
  have hnorm' (x) : ‖T' x‖ ≤ 1 := (referenceUV_bilinearPhase_norm _ _ _ _ x).le
  have hcomp : T ∘ f = T' := by
    funext x
    unfold T f T' referenceUV_bilinearPhase
    simp [p]
  have : IsFiniteMeasure (W α).variation := bilinearOrdered_finiteVariation L hL v χ α M h n _
  have : IsFiniteMeasure (W β).variation := bilinearOrdered_finiteVariation L hL v χ β M h n _
  have : IsFiniteMeasure ((W β).map f).variation := by infer_instance
  have hi : (W α).Integrable T :=
    Integrable.of_bound hT.aestronglyMeasurable 1 (Filter.Eventually.of_forall hnorm)
  have hi' : ((W β).map f).Integrable T :=
    Integrable.of_bound hT.aestronglyMeasurable 1 (Filter.Eventually.of_forall hnorm)
  have hif : (W β).Integrable (T ∘ f) := by
    rw [hcomp]
    exact Integrable.of_bound hT'.aestronglyMeasurable 1 (Filter.Eventually.of_forall hnorm')
  have hc : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
  rw [hμ, hc, referenceUV_pair_real_smul_vectorMeasure,
    VectorMeasure.integral_sub_vectorMeasure hi hi', VectorMeasure.integral_map hmap hT.aestronglyMeasurable hif]
  simp only [show ∀ x, T (f x) = T' x from fun x => congrFun hcomp x]

/-- The normalized finite-volume readout is twice the matched-mode
test of the projected mixed coefficient. The two terms of the
alternating projection are exactly the two orders of the retained word. -/
theorem referenceUV_bilinearPinnedWordPairings_eq_projected {r : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities 1) (ω ω' : Bool) (k : ℤ × ℤ) :
    (r.factorial : ℂ)⁻¹ * referenceUV_bilinearPinnedWordPairings (r := r) L hL M h n v χ 0 ω ω' k =
      2 * ∫ᵛ x, referenceUV_bilinearPhase L k 0 1 x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusBilinearCoefficient (r := r) L hL v χ ![(ω,true),(ω',false)] M h n (.inr 0)] := by
  classical
  let α : Fin 2 → Bool × Bool := ![(ω,true),(ω',false)]
  let β := α ∘ Equiv.swap 0 1
  let T := referenceUV_bilinearPhase (q := 1) L k 0 1
  let T' := referenceUV_bilinearPhase (q := 1) L k 1 0
  have hα (a : Fin 2 → Bool × Bool) :
      (a 0 = (ω,true) ∧ a 1 = (ω',false)) ↔ a = α := by
    constructor
    · rintro ⟨h0,h1⟩
      funext i
      fin_cases i <;> assumption
    · rintro rfl
      simp [α]
  have hβ (a : Fin 2 → Bool × Bool) :
      (a 1 = (ω,true) ∧ a 0 = (ω',false)) ↔ a = β := by
    constructor
    · rintro ⟨h1,h0⟩
      funext i
      fin_cases i
      · simpa [β, α] using h0
      · simpa [β, α] using h1
    · rintro rfl
      simp [β, α]
  rw [bilinearProjected_pair]
  have htwo (z : ℂ) : (2 : ℂ) * ((2 : ℂ)⁻¹ * z) = z := by
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [htwo]
  rw [bilinearOrdered_pair L hL v χ α M h n _ T
      (referenceUV_bilinearPhase_continuous _ _ _ _).measurable 1
      (fun x => (referenceUV_bilinearPhase_norm _ _ _ _ x).le),
    bilinearOrdered_pair L hL v χ β M h n _ T'
      (referenceUV_bilinearPhase_continuous _ _ _ _).measurable 1
      (fun x => (referenceUV_bilinearPhase_norm _ _ _ _ x).le)]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, Finset.sum_filter, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  unfold referenceUV_bilinearPinnedWordPairings
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold referenceUV_bilinearWordPhase
  simp only [hα,hβ]
  split_ifs with ha hb
  · have he := congrArg (fun a : Fin 2 → Bool × Bool => (a 0).2) (ha.symm.trans hb)
    simp [α, β] at he
  · simp only [sub_zero, T]
  · simp only [zero_sub, ← VectorMeasure.integral_neg, Pi.neg_apply, T']
  · simp

/-- A finite-volume cutoff difference is controlled by the variation of
the signed mixed coefficient, before the external phases or period
limit are taken. -/
theorem referenceUV_bilinearPinnedWordPairings_sub_enorm_le {r : ℕ}
    (L : ℝ) (hL : 0 < L) (M M' : ℕ) (h : ℤ) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities 1)
    (ω ω' : Bool) (k : ℤ × ℤ) :
    let P := fun b d => referenceUV_bilinearPinnedWordPairings (r := r) L hL b h d v χ 0 ω ω' k
    let W := fun b d =>
      referenceUV_torusBilinearCoefficient (r := r) L hL v χ ![(ω,true),(ω',false)] b h d (.inr 0)
    ‖(r.factorial : ℂ)⁻¹ * (P M n - P M' n')‖ₑ ≤ 2 * (W M n - W M' n').variation Set.univ := by
  intro P W
  dsimp only [P]
  rw [mul_sub, referenceUV_bilinearPinnedWordPairings_eq_projected,
    referenceUV_bilinearPinnedWordPairings_eq_projected, ← mul_sub]
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := referenceUV_bilinearPhase (q := 1) L k 0 1
  have hT : Continuous T := referenceUV_bilinearPhase_continuous _ _ _ _
  have hn (y) : ‖T y‖ ≤ 1 := (referenceUV_bilinearPhase_norm _ _ _ _ y).le
  have hW (b d) : IsFiniteMeasure (W b d).variation :=
    bilinearTorus_finiteVariation (r := r) L hL v χ ![(ω,true),(ω',false)] b h d (.inr 0)
  have hi (b d) : (W b d).Integrable T := by
    have := hW b d
    exact Integrable.of_bound hT.aestronglyMeasurable 1 (Filter.Eventually.of_forall hn)
  change ‖(2 : ℂ) * ((∫ᵛ x, T x ∂[B; W M n]) - ∫ᵛ x, T x ∂[B; W M' n'])‖ₑ ≤ _
  rw [← VectorMeasure.integral_sub_vectorMeasure (hi M n) (hi M' n'),
    enorm_mul, show ‖(2 : ℂ)‖ₑ = 2 by rw [← ofReal_norm, Complex.norm_two]; norm_num]
  apply mul_le_mul' le_rfl
  have hB : ‖B‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  calc
    _ ≤ ‖B‖ₑ * ∫⁻ x, ‖T x‖ₑ ∂(W M n - W M' n').variation :=
      VectorMeasure.enorm_integral_le_lintegral_enorm
    _ ≤ ∫⁻ x, ‖T x‖ₑ ∂(W M n - W M' n').variation := mul_le_of_le_one_left' hB
    _ = _ := by
      simp only [T, ← ofReal_norm, referenceUV_bilinearPhase_norm, ENNReal.ofReal_one,
        lintegral_const, one_mul]

end TiltedIsing.Impl.RG

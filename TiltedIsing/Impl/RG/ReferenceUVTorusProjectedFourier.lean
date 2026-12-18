-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedShellStep
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedProductTests
import Mathlib.Tactic

/-! # Individual Fourier pairings of the restored projected family -/

public section

open MeasureTheory Filter
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The restored coefficient is alternating in its labeled fermion slots. -/
theorem referenceUV_torusRestoredCoefficient_map_fermionPerm
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (p : Equiv.Perm (Fin f)) :
    let W := fun (β' : Fin f → Bool × Bool) k =>
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ β' M h n k
    (W β j).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin q))) =
      (p.sign : ℂ) • W (β ∘ p) j := by
  intro W
  let A := fun (χ' : Fin q → Bool) (β' : Fin f → Bool × Bool) j' =>
    referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ' β' M h n j'
  let t := Equiv.refl (Fin q)
  have he := referenceUV_symmetrizeCoefficient_map_permute A χ β j p t
  change W (β ∘ p) ((p.sumCongr t).symm j) =
    (p.sign : ℂ) • (W β j).map (fun y => y ∘ p.sumCongr t) at he
  rw [show W (β ∘ p) ((p.sumCongr t).symm j) = W (β ∘ p) j from
    referenceUV_torusRestoredCoefficient_anchor_eq L hL v hv χ (β ∘ p) M h n _ _] at he
  have hs : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with hsign | hsign <;> simp [hsign]
  symm
  simpa only [smul_smul, hs, one_smul] using
    congrArg (fun ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ => (p.sign : ℂ) • ν) he

/-- Individual Fourier pairings of any alternating family with finite
variation, read from its exterior coefficients on one finite carrier. -/
theorem referenceUV_alternatingFamily_pair_fourier
    {q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (φ : Fin q → ℝ × ℝ → ℂ)
    (hφ : ∀ i, Measurable (φ i)) (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d)))
    (W : (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ β, IsFiniteMeasure (W β).variation)
    (hperm : ∀ β (p : Equiv.Perm (Fin u.card)),
      (W β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin q))) = (p.sign : ℂ) • W (β ∘ p))
    (α : Fin u.card → Bool × Bool)
    (k : Fin u.card → ReferenceDensityRetainedMode L hL M) :
    let e := fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
    let P := referenceUV_fourierTestMap L hL M α k e
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    (∑ β, ∫ᵛ y, referenceUV_exteriorCoefficientTest u β Q φ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; W β]) =
    (u.card.factorial : ℂ) * ∫ᵛ y, (∏ i, φ i (y (.inr i))) *
      ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L (k i).val
        (if (α i).2 then y (.inl i) else -y (.inl i)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; W α] := by
  classical
  intro e P Q
  let ψ := fun (i : Fin u.card) (a : Bool × Bool) (x : ℝ × ℝ) =>
    if α i = a then Complex.exp (referenceDensityTorusRawFourierPhase L (k i).val
      (if a.2 then x else -x)) else 0
  have hQ : Q = fun a x => ∑ i, ψ i a x • e i := by
    funext a x
    rcases a with ⟨ω, black⟩
    exact referenceUV_fourierTestMap_positionFieldVector L hL M α k e ω black x
  have hψ (i : Fin u.card) (a : Bool × Bool) : Measurable (ψ i a) := by
    have hphase : Continuous (referenceDensityTorusRawFourierPhase L (k i).val) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    unfold ψ
    split_ifs
    · exact (Complex.continuous_exp.comp (hphase.comp continuous_id)).measurable
    · exact (Complex.continuous_exp.comp (hphase.comp continuous_neg)).measurable
    · exact measurable_const
  have hn (i : Fin u.card) (a : Bool × Bool) (x : ℝ × ℝ) : ‖ψ i a x‖ ≤ 1 := by
    unfold ψ
    by_cases hα : α i = a
    · rw [ite_eq_left hα, Complex.norm_exp]
      simp [referenceDensityTorusRawFourierPhase, Complex.mul_re]
    · rw [ite_eq_right hα, norm_zero]
      exact zero_le_one
  have hK (β : Fin u.card → Bool × Bool) (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :
      ‖(∏ i, φ i (y (.inr i))) * ∏ i, ψ i (β i) (y (.inl i))‖ ≤ 1 := by
    rw [norm_mul, norm_prod, norm_prod]
    simpa using mul_le_mul
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i (y (.inr i))))
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hn i (β i) (y (.inl i))))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (zero_le_one' ℝ)
  rw [hQ]
  refine (referenceUV_exteriorPairings_eq_factorial_mul_productPairings u rfl
    W hW hperm ψ φ hψ hφ 1 hK).trans ?_
  apply congrArg (fun z : ℂ => (u.card.factorial : ℂ) * z)
  rw [Finset.sum_eq_single α]
  · simp [ψ]
  · intro β _ hβα
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra! hh
      exact hβα (funext hh).symm
    have hzero (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :
        (∏ l, ψ l (β l) (y (.inl l))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    simp only [hzero, mul_zero, VectorMeasure.integral_zero]
  · simp

/-- The exterior readout on a list of labeled Fourier probes recovers
the single Fourier product pairing for that word. The factorial counts
the fermion permutations and the finite probe list may have repetitions. -/
theorem referenceUV_torusRestoredCoefficient_pair_fourier
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (hφ : ∀ i, Measurable (φ i)) (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool)
    (k : Fin u.card → ReferenceDensityRetainedMode L hL M) :
    let e := fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
    let P := referenceUV_fourierTestMap L hL M α k e
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    (∑ β, ∫ᵛ y, referenceUV_exteriorCoefficientTest u β Q φ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n j]) =
    (u.card.factorial : ℂ) * ∫ᵛ y, (∏ i, φ i (y (.inr i))) *
      ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L (k i).val
        (if (α i).2 then y (.inl i) else -y (.inl i)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j] := by
  exact referenceUV_alternatingFamily_pair_fourier L hL M φ hφ hb u
    (fun β => referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n j)
    (fun β => referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ β M h n j)
    (fun β p => referenceUV_torusRestoredCoefficient_map_fermionPerm L hL M h n v hv χ β j p)
    α k

/-- Any finite list of antiperiodic Fourier modes is available on
one common carrier above any prescribed ambient bound. -/
theorem referenceUV_commonCarrier_contains_probes
    {I : Type*} [Finite I] (L : ℝ) (hL : 0 < L) (M₀ : ℕ)
    (p : I → ℤ × ℤ) :
    ∃ M ≥ M₀, ∃ k : I → ReferenceDensityRetainedMode L hL M, ∀ i, (k i).val = p i := by
  have hgrow : Tendsto (fun M : ℕ => (2 : ℝ)^M) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hmode (i : I) : ∀ᶠ M : ℕ in atTop, p i ∈ referenceDensityRetainedModeSet L M := by
    filter_upwards [hgrow.eventually_ge_atTop (momentumNorm (referenceDensityPhysicalModeMomentum L (p i)))]
      with M hM
    change referenceDensityCutoffMultiplier L M (p i) ≠ 0
    let s := referenceDensityPhysicalCutoffScale M
    have hs : 0 < s := by
      change 0 < (2 : ℝ)^M
      positivity
    rw [referenceDensityCutoffMultiplier, honeycombShellCutoff_one]
    · exact one_ne_zero
    · let z := referenceDensityPhysicalModeMomentum L (p i)
      change momentumNorm (s⁻¹ * z.1, s⁻¹ * z.2) ≤ 1
      rw [momentumNorm_scale z s⁻¹ (inv_pos.mpr hs), inv_mul_le_iff₀ hs, mul_one]
      exact hM
  have hal : ∀ᶠ M : ℕ in atTop, ∀ i, p i ∈ referenceDensityRetainedModeSet L M :=
    Filter.eventually_all.mpr hmode
  obtain ⟨M, hM₀, hM⟩ := ((eventually_ge_atTop M₀).and hal).exists
  exact ⟨M, hM₀, fun i => ⟨p i, hM i⟩, fun _ => rfl⟩

end TiltedIsing.Impl.RG

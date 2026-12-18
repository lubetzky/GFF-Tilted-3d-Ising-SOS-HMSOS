-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

/-! # The dimensional carry in the torus UV norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

private theorem irrelevantCarry_weights_le
    (A : ℝ) (hA : 0 < A) (ζ : ℝ≥0∞) (f q : ℕ)
    (hf : 2 ≤ f) (heven : Even f)
    (h20 : (f,q) ≠ (2,0)) (h40 : (f,q) ≠ (4,0)) (h21 : (f,q) ≠ (2,1)) :
    4 * (ζ/2)^q * ENNReal.ofReal ((A/Real.sqrt 2)^f) ≤
      (1/2 : ℝ≥0∞) * ζ^q * ENNReal.ofReal (A^f) := by
  obtain ⟨k,hk⟩ := heven
  have hsum : 3 ≤ k+q := by
    by_contra! hlt
    have hk' : k ≤ 2 := by omega
    have hq' : q ≤ 2 := by omega
    interval_cases k <;> interval_cases q <;> simp_all
  have hp : (Real.sqrt 2)^f = (2 : ℝ)^k := by
    rw [hk, ← two_mul, pow_mul, Real.sq_sqrt (by norm_num)]
  have hpow : ENNReal.ofReal ((2 : ℝ)^k) = (2 : ℝ≥0∞)^k := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [div_pow, hp, ENNReal.ofReal_div_of_pos (by positivity), hpow]
  have hi : (1/2 : ℝ≥0∞) ≤ 1 := by
    rw [one_div]
    exact ENNReal.inv_le_one.mpr (by norm_num)
  have he : 4 * (1/2 : ℝ≥0∞)^(k+q) ≤ 1/2 := by
    have hbase : (4 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)^3 = 1 / 2 := by
      have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
        (show (4 : ℝ≥0) * (1 / 2 : ℝ≥0)^3 = 1/2 by norm_num)
      simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_div', ENNReal.coe_ofNat,
        ENNReal.coe_one] using hx
    exact (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hi hsum)).trans_eq hbase
  calc
    _ = (4 * (1/2 : ℝ≥0∞)^(k+q)) * ζ^q * ENNReal.ofReal (A^f) := by
      simp only [div_eq_mul_inv, one_mul, mul_pow, ENNReal.inv_pow, pow_add]
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' he le_rfl) le_rfl

/-- Only the mass, quartic, and one-source quadratic sectors are
removed from the irrelevant fermion norm. Parity and positive
fermion degree are already imposed by the input mass. -/
@[expose] def referenceUV_uvIrrelevantPair (q f : ℕ) : Prop :=
  (f,q) ≠ (2,0) ∧ (f,q) ≠ (4,0) ∧ (f,q) ≠ (2,1)

instance (q : ℕ) : DecidablePred (referenceUV_uvIrrelevantPair q) :=
  fun f => inferInstanceAs (Decidable ((f,q) ≠ (2,0) ∧ (f,q) ≠ (4,0) ∧ (f,q) ≠ (2,1)))

/-- The actual coefficient has the same weighted variation in every pinned frame. -/
theorem referenceUV_torusCoefficient_steinerMass_reanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (κ : ℝ) (a b : Fin f ⊕ Fin q) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
      (referenceUV_torusCoefficient (r := r) L hL v χ α M h n a).variation) =
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ α M h n b).variation := by
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨a⟩
  let K (a : Fin f ⊕ Fin q) := referenceUV_torusCoefficient (r := r) L hL v χ α M h n a
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  have hle (a b : Fin f ⊕ Fin q) : (∫⁻ x, w x ∂(K b).variation) ≤ ∫⁻ x, w x ∂(K a).variation := by
    have hK : K b = referenceUV_wrappedCoefficientReanchor L b (K a) :=
      referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h n a b
    rw [hK]
    refine (lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L b (K a)) le_rfl).trans_eq ?_
    rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ)
      (referenceUV_wrapReanchor_measurable L b)]
    exact lintegral_congr (referenceUV_torusSteinerWeight_wrap L κ b)
  exact le_antisymm (hle b a) (hle a b)

set_option backward.isDefEq.respectTransparency false in
/-- The carry of the actual irrelevant coefficients costs one half
after the exact changes in the source fugacity, fermion fugacity,
and scaling of the pinned norm. -/
theorem referenceUV_torusIrrelevantCarry_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ A : ℝ) (hA : 0 < A)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (hIrr : ∀ r q (u : U r q), 2 ≤ u.val.card ∧ Even u.val.card ∧
      referenceUV_uvIrrelevantPair q u.val.card) :
    let a := A/Real.sqrt 2
    (4 * (∑' r, ∑' q, γ^r * (ζ/2)^q *
      referenceUV_torusSelectedSteinerMass L δ a (U r q)
        (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u)))) ≤
      (1/2 : ℝ≥0∞) * ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
        (if referenceUV_uvIrrelevantPair q f then
          referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0) := by
  classical
  intro a
  simp_rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ?_
  let w (f : ℕ) := if referenceUV_uvIrrelevantPair q f then
    referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0
  let g (u : U r q) :=
    ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u)).variation
  change 4*(γ^r*(ζ/2)^q * ∑ u : U r q, ENNReal.ofReal (a^u.val.card) * g u) ≤
    ∑' f, (1/2 : ℝ≥0∞) * (γ^r * ζ^q * w f)
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ u : U r q, (1/2 : ℝ≥0∞) * (γ^r * ζ^q * w u.val.card) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hi := hIrr r q u
      have hw : w u.val.card = ENNReal.ofReal (A^u.val.card) * g u := by
        have he : 2 ≤ u.val.card ∧ Even u.val.card := ⟨hi.1,hi.2.1⟩
        unfold w referenceUV_torusSteinerInputMass
        simp only [ite_eq_left hi.2.2, dite_eq_left he]
        apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (A^u.val.card) * z)
        unfold g
        refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun α _ => ?_
        by_cases hp : 0 < r+q
        · letI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
          exact referenceUV_torusCoefficient_steinerMass_reanchor (r := r) L hL v hv χ α M h n δ _ _
        · have hr : r = 0 := by omega
          have hq : q = 0 := by omega
          subst r q
          simp only [referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources,
            VectorMeasure.variation_zero, lintegral_zero_measure]
      rw [hw]
      have hc := irrelevantCarry_weights_le A hA ζ u.val.card q hi.1 hi.2.1
        hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
      calc
        _ = (4 * (ζ/2)^q * ENNReal.ofReal (a^u.val.card)) * (γ^r*g u) := by ac_rfl
        _ ≤ ((1/2 : ℝ≥0∞) * ζ^q * ENNReal.ofReal (A^u.val.card)) * (γ^r*g u) :=
          mul_le_mul' hc le_rfl
        _ = _ := by ac_rfl
    _ ≤ _ := by
      let F (f : ℕ) := (1/2 : ℝ≥0∞) * (γ^r*ζ^q*w f)
      change (∑ u : U r q, F u.val.card) ≤ ∑' f, F f
      calc
        _ = ∑ f ∈ (U r q).image Finset.card, F f := by
          rw [Finset.sum_image (hU r q)]
          exact Finset.sum_attach (U r q) (fun x => F x.card)
        _ ≤ _ := ENNReal.sum_le_tsum _

/-- A cutoff difference has the same weighted variation in every pinned frame. -/
theorem referenceUV_torusCoefficientDifference_steinerMass_reanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n n' : ℕ) (κ : ℝ) (a b : Fin f ⊕ Fin q) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
      (referenceUV_torusCoefficient (r := r) L hL v χ α M h n a -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n' a).variation) =
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ α M h n b -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n' b).variation := by
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨a⟩
  let K (a : Fin f ⊕ Fin q) := referenceUV_torusCoefficient (r := r) L hL v χ α M h n a -
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n' a
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  have hle (a b : Fin f ⊕ Fin q) : (∫⁻ x, w x ∂(K b).variation) ≤ ∫⁻ x, w x ∂(K a).variation := by
    have hK : K b = referenceUV_wrappedCoefficientReanchor L b (K a) :=
      by
        unfold K
        rw [map_sub, ← referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h n a b,
          ← referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h n' a b]
    rw [hK]
    refine (lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L b (K a)) le_rfl).trans_eq ?_
    rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ)
      (referenceUV_wrapReanchor_measurable L b)]
    exact lintegral_congr (referenceUV_torusSteinerWeight_wrap L κ b)
  exact le_antisymm (hle b a) (hle a b)

set_option backward.isDefEq.respectTransparency false in
/-- The carry of the difference of the actual irrelevant coefficients costs one half
after the exact changes in the source fugacity, fermion fugacity,
and scaling of the pinned norm. -/
theorem referenceUV_torusIrrelevantCarry_difference_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ A : ℝ) (hA : 0 < A)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (hIrr : ∀ r q (u : U r q), 2 ≤ u.val.card ∧ Even u.val.card ∧
      referenceUV_uvIrrelevantPair q u.val.card) :
    let a := A/Real.sqrt 2
    (4 * (∑' r, ∑' q, γ^r * (ζ/2)^q *
      referenceUV_torusSelectedSteinerMass L δ a (U r q)
        (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j r q u)))) ≤
      (1/2 : ℝ≥0∞) * ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
        (if referenceUV_uvIrrelevantPair q f then
          referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0) := by
  classical
  intro a
  simp_rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ?_
  let w (f : ℕ) := if referenceUV_uvIrrelevantPair q f then
    referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0
  let g (u : U r q) :=
    ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j r q u)).variation
  change 4*(γ^r*(ζ/2)^q * ∑ u : U r q, ENNReal.ofReal (a^u.val.card) * g u) ≤
    ∑' f, (1/2 : ℝ≥0∞) * (γ^r * ζ^q * w f)
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ u : U r q, (1/2 : ℝ≥0∞) * (γ^r * ζ^q * w u.val.card) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hi := hIrr r q u
      have hw : w u.val.card = ENNReal.ofReal (A^u.val.card) * g u := by
        have he : 2 ≤ u.val.card ∧ Even u.val.card := ⟨hi.1,hi.2.1⟩
        unfold w referenceUV_torusSteinerInputDifferenceMass
        simp only [ite_eq_left hi.2.2, dite_eq_left he]
        apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (A^u.val.card) * z)
        unfold g
        refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun α _ => ?_
        by_cases hp : 0 < r+q
        · letI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
          exact referenceUV_torusCoefficientDifference_steinerMass_reanchor (r := r) L hL v hv χ α M h n n' δ _ _
        · have hr : r = 0 := by omega
          have hq : q = 0 := by omega
          subst r q
          simp only [referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources,
            sub_self, VectorMeasure.variation_zero, lintegral_zero_measure]
      rw [hw]
      have hc := irrelevantCarry_weights_le A hA ζ u.val.card q hi.1 hi.2.1
        hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
      calc
        _ = (4 * (ζ/2)^q * ENNReal.ofReal (a^u.val.card)) * (γ^r*g u) := by ac_rfl
        _ ≤ ((1/2 : ℝ≥0∞) * ζ^q * ENNReal.ofReal (A^u.val.card)) * (γ^r*g u) :=
          mul_le_mul' hc le_rfl
        _ = _ := by ac_rfl
    _ ≤ _ := by
      let F (f : ℕ) := (1/2 : ℝ≥0∞) * (γ^r*ζ^q*w f)
      change (∑ u : U r q, F u.val.card) ≤ ∑' f, F f
      calc
        _ = ∑ f ∈ (U r q).image Finset.card, F f := by
          rw [Finset.sum_image (hU r q)]
          exact Finset.sum_attach (U r q) (fun x => F x.card)
        _ ≤ _ := ENNReal.sum_le_tsum _

end TiltedIsing.Impl.RG

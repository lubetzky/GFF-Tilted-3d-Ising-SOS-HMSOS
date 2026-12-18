-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementDifferenceNorm
import Mathlib.Tactic

/-! # One-step bounds for the actual torus UV coefficient family -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

private theorem halfFugacity_le (ζ : ℝ≥0∞) : ζ/2 ≤ ζ := by
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (by norm_num))

set_option backward.isDefEq.respectTransparency false in
/-- The one-step bound for the irrelevant norm, for the actual pinned fermion coefficients, in common
scale-`h` units. The factor four on the output restores its scale
normalization, and its two fugacities take their scale-`h-1` values. -/
theorem referenceUV_torusIrrelevantShell_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (hIrr : ∀ r q (u : U r q), 2 ≤ u.val.card ∧ Even u.val.card ∧
      referenceUV_uvIrrelevantPair q u.val.card) :
    let a := A/Real.sqrt 2
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h n δ A r q f
    let NI := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0)
    eta*N ≤ 1 →
    4 * (∑' r, ∑' q, γ^r * (ζ/2)^q * referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u))) ≤
      (5/8 : ℝ≥0∞)*NI + 2*eta*N^2 := by
  classical
  intro a eta N NI hN
  let C := ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hReach (r q f : ℕ) (hf : ¬referenceUV_uvIrrelevantPair q f) (u : U r q) :
      f-u.val.card < 2 := by
    obtain ⟨hm,he,hi⟩ := hIrr r q u
    unfold referenceUV_uvIrrelevantPair at hf hi
    have hd : (f,q) = (2,0) ∨ (f,q) = (4,0) ∨ (f,q) = (2,1) := by
      by_cases h20 : (f,q) = (2,0)
      · exact Or.inl h20
      by_cases h40 : (f,q) = (4,0)
      · exact Or.inr (Or.inl h40)
      by_cases h21 : (f,q) = (2,1)
      · exact Or.inr (Or.inr h21)
      exact (hf ⟨h20,h40,h21⟩).elim
    rcases hd with h | h | h
    · have h' := congrArg Prod.fst h
      omega
    · have hf' := congrArg Prod.fst h
      have hq' := congrArg Prod.snd h
      have hne : u.val.card ≠ 2 := fun heq => hi.1 (Prod.ext heq hq')
      omega
    · have h' := congrArg Prod.fst h
      omega
  let O (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u))
  let K (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u))
  let I (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u))
  let W (F : ℕ → ℕ → ℝ≥0∞) := ∑' r, ∑' q, γ^r * (ζ/2)^q * F r q
  have hO (r q : ℕ) : O r q ≤ K r q + I r q := by
    unfold O K I
    have he :
      (fun (u : U r q) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) =>
        referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u)) =
        (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u) +
          (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
            referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u))) := by
      funext u χ α
      abel
    rw [he]
    exact referenceUV_torusSelectedSteinerMass_add_le L δ a (U r q) _ _
  have hK : 4*W K ≤ (1/2 : ℝ≥0∞)*NI :=
    referenceUV_torusIrrelevantCarry_summedNorm_le L hL M h n v hv δ A hA γ ζ d U hU j hIrr
  have hI : W I ≤ C*NI + eta*N^2/2 := by
    calc
      W I ≤ ∑' r, ∑' q, γ^r * ζ^q * I r q := by
        refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ?_
        exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (halfFugacity_le ζ) q)) le_rfl
      _ ≤ _ := referenceUV_torusShellIncrement_summedNorm_le L hL hL₁ M h hh n hM v hv δ μ a A
        hδ hμ ha hA hreserve hsmall hμbound γ ζ d U hU j referenceUV_uvIrrelevantPair hReach hN
  have hstep : W O ≤ W K + W I := by
    calc
      W O ≤ ∑' r, ∑' q, γ^r * (ζ/2)^q * (K r q + I r q) :=
        ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hO r q)
      _ = W K + W I := by simp only [W, mul_add, ENNReal.tsum_add]
  have h4 : (4 : ℝ≥0∞) * (1/32) = 1/8 := by
    have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (show (4 : ℝ≥0) * (1/32) = 1/8 by norm_num)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_div',
      ENNReal.coe_div (by positivity : (32 : ℝ≥0) ≠ 0), ENNReal.coe_div (by positivity : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one]
      using hx
  have h2 : (4 : ℝ≥0∞) * (1/2) = 2 := by
    have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (show (4 : ℝ≥0) * (1/2) = 2 by norm_num)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_div', ENNReal.coe_ofNat, ENNReal.coe_one]
      using hx
  have h58 : (1/2 : ℝ≥0∞) + 1/8 = 5/8 := by
    have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (show (1/2 : ℝ≥0) + 1/8 = 5/8 by norm_num)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_div',
      ENNReal.coe_div (by positivity : (2 : ℝ≥0) ≠ 0), ENNReal.coe_div (by positivity : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one]
      using hx
  change 4 * W O ≤ _
  calc
    _ ≤ 4*W K + 4*W I := by rw [← mul_add]; exact mul_le_mul' le_rfl hstep
    _ ≤ (1/2 : ℝ≥0∞)*NI + 4*((1/32 : ℝ≥0∞)*NI + eta*N^2/2) :=
      add_le_add hK (mul_le_mul' le_rfl (hI.trans (add_le_add_left (mul_le_mul' hlinear le_rfl) _)))
    _ = _ := by
      have h1 : (4 : ℝ≥0∞) * (eta*N^2/2) = 2*eta*N^2 := by
        calc
          _ = (4*(1/2 : ℝ≥0∞))*eta*N^2 := by simp only [div_eq_mul_inv, one_mul]; ac_rfl
          _ = _ := by rw [h2]
      rw [mul_add, ← mul_assoc (4 : ℝ≥0∞), h4, h1, ← add_assoc, ← add_mul, h58]

set_option backward.isDefEq.respectTransparency false in
/-- The one-step difference bound for the actual pinned fermion coefficients, in common
scale-`h` units. The factor four on the output restores its scale
normalization, and its two fugacities take their scale-`h-1` values. -/
theorem referenceUV_torusIrrelevantShell_difference_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n n' : ℕ) (hM : h+(n : ℤ) ≤ M) (hM' : h+(n' : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ B : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (hIrr : ∀ r q (u : U r q), 2 ≤ u.val.card ∧ Even u.val.card ∧
      referenceUV_uvIrrelevantPair q u.val.card) :
    let a := A/Real.sqrt 2
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N (cut : ℕ) := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h cut δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f
    let NI := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0)
    eta*B ≤ 1 → N n ≤ B → N n' ≤ B →
    4 * (∑' r, ∑' q, γ^r * (ζ/2)^q * referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j r q u))) ≤
      (5/8 : ℝ≥0∞)*NI + 4*eta*B*D := by
  classical
  intro a eta N D NI hB hn hn'
  let C := ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hReach (r q f : ℕ) (hf : ¬referenceUV_uvIrrelevantPair q f) (u : U r q) :
      f-u.val.card < 2 := by
    obtain ⟨hm,he,hi⟩ := hIrr r q u
    unfold referenceUV_uvIrrelevantPair at hf hi
    have hd : (f,q) = (2,0) ∨ (f,q) = (4,0) ∨ (f,q) = (2,1) := by
      by_cases h20 : (f,q) = (2,0)
      · exact Or.inl h20
      by_cases h40 : (f,q) = (4,0)
      · exact Or.inr (Or.inl h40)
      by_cases h21 : (f,q) = (2,1)
      · exact Or.inr (Or.inr h21)
      exact (hf ⟨h20,h40,h21⟩).elim
    rcases hd with h | h | h
    · have h' := congrArg Prod.fst h
      omega
    · have hf' := congrArg Prod.fst h
      have hq' := congrArg Prod.snd h
      have hne : u.val.card ≠ 2 := fun heq => hi.1 (Prod.ext heq hq')
      omega
    · have h' := congrArg Prod.fst h
      omega
  let lower (cut : ℕ) (r q : ℕ) (u : U r q) (χ : Fin q → Bool)
      (α : Fin u.val.card → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+cut) (j r q u)
  let upper (cut : ℕ) (r q : ℕ) (u : U r q) (χ : Fin q → Bool)
      (α : Fin u.val.card → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v χ α M h cut (j r q u)
  let out (r q : ℕ) (u : U r q) χ α := lower n r q u χ α - lower n' r q u χ α
  let carry (r q : ℕ) (u : U r q) χ α := upper n r q u χ α - upper n' r q u χ α
  let inc (r q : ℕ) (u : U r q) χ α :=
    (lower n r q u χ α - upper n r q u χ α) -
      (lower n' r q u χ α - upper n' r q u χ α)
  let O (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q) (out r q)
  let K (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q) (carry r q)
  let I (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q) (inc r q)
  let W (F : ℕ → ℕ → ℝ≥0∞) := ∑' r, ∑' q, γ^r * (ζ/2)^q * F r q
  have hO (r q : ℕ) : O r q ≤ K r q + I r q := by
    unfold O K I
    have he : out r q = fun u χ α => carry r q u χ α + inc r q u χ α := by
      funext u χ α
      dsimp only [out, carry, inc]
      abel
    rw [he]
    exact referenceUV_torusSelectedSteinerMass_add_le L δ a (U r q) _ _
  have hK : 4*W K ≤ (1/2 : ℝ≥0∞)*NI :=
    referenceUV_torusIrrelevantCarry_difference_summedNorm_le L hL M h n n' v hv δ A hA γ ζ d U hU j hIrr
  have hI : W I ≤ C*NI + eta*B*D := by
    calc
      W I ≤ ∑' r, ∑' q, γ^r * ζ^q * I r q := by
        refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ?_
        exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (halfFugacity_le ζ) q)) le_rfl
      _ ≤ _ := referenceUV_torusShellIncrement_difference_summedNorm_le L hL hL₁ M h hh n n' hM hM' v hv δ μ a A
        hδ hμ ha hA hreserve hsmall hμbound γ ζ B d U hU j referenceUV_uvIrrelevantPair hReach hB hn hn'
  have hstep : W O ≤ W K + W I := by
    calc
      W O ≤ ∑' r, ∑' q, γ^r * (ζ/2)^q * (K r q + I r q) :=
        ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hO r q)
      _ = W K + W I := by simp only [W, mul_add, ENNReal.tsum_add]
  have h4 : (4 : ℝ≥0∞) * (1/32) = 1/8 := by
    have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (show (4 : ℝ≥0) * (1/32) = 1/8 by norm_num)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_div',
      ENNReal.coe_div (by positivity : (32 : ℝ≥0) ≠ 0), ENNReal.coe_div (by positivity : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one]
      using hx
  have h58 : (1/2 : ℝ≥0∞) + 1/8 = 5/8 := by
    have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (show (1/2 : ℝ≥0) + 1/8 = 5/8 by norm_num)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_div',
      ENNReal.coe_div (by positivity : (2 : ℝ≥0) ≠ 0), ENNReal.coe_div (by positivity : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one]
      using hx
  change 4 * W O ≤ _
  calc
    _ ≤ 4*W K + 4*W I := by rw [← mul_add]; exact mul_le_mul' le_rfl hstep
    _ ≤ (1/2 : ℝ≥0∞)*NI + 4*((1/32 : ℝ≥0∞)*NI + eta*B*D) :=
      add_le_add hK (mul_le_mul' le_rfl (hI.trans (add_le_add_left (mul_le_mul' hlinear le_rfl) _)))
    _ = _ := by
      rw [mul_add, ← mul_assoc (4 : ℝ≥0∞), h4, ← add_assoc, ← add_mul, h58]
      simp only [mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar increment bound for every positive scalar source order, in common
scale-`h` units with the scale-`h` scalar fugacity. -/
theorem referenceUV_torusScalarShell_summedVariation_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (q₀ : ℕ) (j₀ : Fin q₀) :
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h n δ A r q f
    eta*N ≤ 1 →
    (∑' r, γ^r * ζ^q₀ * ∑ χ : Fin q₀ → Bool,
      ∑ α : Fin 0 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j₀) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j₀)).variation) ≤
      (1/32 : ℝ≥0∞)*N + eta*N^2/2 := by
  classical
  intro eta N hN
  let d (_ _ : ℕ) := 0
  let u₀ : Finset (Fin (2*0)) := ∅
  let U (_ q : ℕ) : Finset (Finset (Fin (2*d 0 q))) := if q = q₀ then {u₀} else ∅
  have hq (r q : ℕ) (u : U r q) : q = q₀ := by
    by_contra hn
    have he : U r q = ∅ := by simp [U, hn]
    have hz : u.val ∈ (∅ : Finset _) := by rw [← he]; exact u.property
    exact Finset.notMem_empty _ hz
  have hmember (r q : ℕ) (u : U r q) : u.val = u₀ := by
    have he : U r q = {u₀} := by simp [U, hq r q u]
    have hz : u.val ∈ ({u₀} : Finset _) := by rw [← he]; exact u.property
    exact Finset.mem_singleton.mp hz
  have hU (r q : ℕ) : Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))) := by
    intro a ha b hb _
    exact (hmember r q ⟨a,ha⟩).trans (hmember r q ⟨b,hb⟩).symm
  let j (r q : ℕ) (u : U r q) : Fin u.val.card ⊕ Fin q :=
    .inr (Fin.cast (hq r q u).symm j₀)
  let a := A/Real.sqrt 2
  have ha : 0 ≤ a := by unfold a; positivity
  let I (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u))
  have hi := referenceUV_torusShellIncrement_summedNorm_le L hL hL₁ M h hh n hM v hv δ μ a A
    hδ hμ ha hA hreserve hsmall hμbound γ ζ d U hU j (fun _ _ => True)
    (fun _ _ _ hf => False.elim (hf trivial)) hN
  simp only [ite_true] at hi
  have hzero (r q : ℕ) (hn : q ≠ q₀) : I r q = 0 := by
    haveI : IsEmpty (U r q) := ⟨fun u => hn (hq r q u)⟩
    unfold I referenceUV_torusSelectedSteinerMass
    exact Fintype.sum_empty _
  have hdiag (r : ℕ) : I r q₀ =
      ∑ χ : Fin q₀ → Bool, ∑ α : Fin 0 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j₀) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j₀)).variation := by
    let u : U r q₀ := ⟨u₀, by simp [U]⟩
    letI : Unique (U r q₀) := ⟨⟨u⟩, fun k => Subtype.ext (hmember r q₀ k)⟩
    unfold I referenceUV_torusSelectedSteinerMass
    rw [Fintype.sum_unique]
    change ENNReal.ofReal (a^(0 : ℕ)) * _ = _
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    have hj : j r q₀ u = Sum.inr j₀ := by simp [j]
    change (∑ χ : Fin q₀ → Bool, ∑ α : Fin 0 → Bool × Bool, ∫⁻ x,
      referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q₀ u) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q₀ u)).variation) = _
    rw [hj]
  have hI : (∑' r, ∑' q, γ^r * ζ^q * I r q) ≤
      ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2)*N + eta*N^2/2 := hi
  have hs (r : ℕ) : (∑' q, γ^r * ζ^q * I r q) = γ^r * ζ^q₀ * I r q₀ :=
    tsum_eq_single q₀ (fun q hn => by rw [hzero r q hn, mul_zero])
  simp_rw [hs, hdiag] at hI
  exact hI.trans (add_le_add_left (mul_le_mul' hlinear le_rfl) _)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar increment comparison that accompanies the one-step difference bound, in common
scale-`h` units with the scale-`h` scalar fugacity. -/
theorem referenceUV_torusScalarShell_difference_summedVariation_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n n' : ℕ) (hM : h+(n : ℤ) ≤ M) (hM' : h+(n' : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ B : ℝ≥0∞) (q₀ : ℕ) (j₀ : Fin q₀) :
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N (cut : ℕ) := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h cut δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f
    eta*B ≤ 1 → N n ≤ B → N n' ≤ B →
    (∑' r, γ^r * ζ^q₀ * ∑ χ : Fin q₀ → Bool,
      ∑ α : Fin 0 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        ((referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j₀) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j₀)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (.inr j₀) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (.inr j₀))).variation) ≤
      ((1/32 : ℝ≥0∞) + eta*B)*D := by
  classical
  intro eta N D hB hn hn'
  let d (_ _ : ℕ) := 0
  let u₀ : Finset (Fin (2*0)) := ∅
  let U (_ q : ℕ) : Finset (Finset (Fin (2*d 0 q))) := if q = q₀ then {u₀} else ∅
  have hq (r q : ℕ) (u : U r q) : q = q₀ := by
    by_contra hn
    have he : U r q = ∅ := by simp [U, hn]
    have hz : u.val ∈ (∅ : Finset _) := by rw [← he]; exact u.property
    exact Finset.notMem_empty _ hz
  have hmember (r q : ℕ) (u : U r q) : u.val = u₀ := by
    have he : U r q = {u₀} := by simp [U, hq r q u]
    have hz : u.val ∈ ({u₀} : Finset _) := by rw [← he]; exact u.property
    exact Finset.mem_singleton.mp hz
  have hU (r q : ℕ) : Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))) := by
    intro a ha b hb _
    exact (hmember r q ⟨a,ha⟩).trans (hmember r q ⟨b,hb⟩).symm
  let j (r q : ℕ) (u : U r q) : Fin u.val.card ⊕ Fin q :=
    .inr (Fin.cast (hq r q u).symm j₀)
  let a := A/Real.sqrt 2
  have ha : 0 ≤ a := by unfold a; positivity
  let I (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q u) -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q u)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j r q u) -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j r q u)))
  have hi := referenceUV_torusShellIncrement_difference_summedNorm_le L hL hL₁ M h hh n n' hM hM' v hv δ μ a A
    hδ hμ ha hA hreserve hsmall hμbound γ ζ B d U hU j (fun _ _ => True)
    (fun _ _ _ hf => False.elim (hf trivial)) hB hn hn'
  simp only [ite_true] at hi
  have hzero (r q : ℕ) (hn : q ≠ q₀) : I r q = 0 := by
    haveI : IsEmpty (U r q) := ⟨fun u => hn (hq r q u)⟩
    unfold I referenceUV_torusSelectedSteinerMass
    exact Fintype.sum_empty _
  have hdiag (r : ℕ) : I r q₀ =
      ∑ χ : Fin q₀ → Bool, ∑ α : Fin 0 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        ((referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j₀) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j₀)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (.inr j₀) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (.inr j₀))).variation := by
    let u : U r q₀ := ⟨u₀, by simp [U]⟩
    letI : Unique (U r q₀) := ⟨⟨u⟩, fun k => Subtype.ext (hmember r q₀ k)⟩
    unfold I referenceUV_torusSelectedSteinerMass
    rw [Fintype.sum_unique]
    change ENNReal.ofReal (a^(0 : ℕ)) * _ = _
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    have hj : j r q₀ u = Sum.inr j₀ := by simp [j]
    change (∑ χ : Fin q₀ → Bool, ∑ α : Fin 0 → Bool × Bool, ∫⁻ x,
      referenceUV_torusSteinerWeight L δ x ∂
        ((referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (j r q₀ u) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (j r q₀ u)) - (referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n') (j r q₀ u) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n' (j r q₀ u))).variation) = _
    rw [hj]
  have hI : (∑' r, ∑' q, γ^r * ζ^q * I r q) ≤
      ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2)*D + eta*B*D := hi
  have hs (r : ℕ) : (∑' q, γ^r * ζ^q * I r q) = γ^r * ζ^q₀ * I r q₀ :=
    tsum_eq_single q₀ (fun q hn => by rw [hzero r q hn, mul_zero])
  simp_rw [hs, hdiag] at hI
  rw [add_mul]
  exact hI.trans (add_le_add_left (mul_le_mul' hlinear le_rfl) _)

end TiltedIsing.Impl.RG

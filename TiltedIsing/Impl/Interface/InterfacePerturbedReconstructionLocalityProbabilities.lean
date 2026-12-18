-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionExceptional
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Finite switching estimates and annealed averaging -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped Classical ENNReal
noncomputable section

/-- A weight-preserving involution cancels the signed observable off the
exceptional event. This applies to the difference of two indicators and to
one half the product of two observable differences. -/
theorem interfacePerturbedSignedSum_le_of_switch {Ω : Type*} [Fintype Ω]
    (swap : Ω ≃ Ω) (exceptional : Ω → Prop) (p f : Ω → ℝ) (K : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hweight : ∀ ω, p (swap ω) = p ω)
    (hevent : ∀ ω, exceptional (swap ω) ↔ exceptional ω)
    (hsign : ∀ ω, ¬ exceptional ω → f (swap ω) = -f ω)
    (hbound : ∀ ω, exceptional ω → |f ω| ≤ K) :
    |∑ ω, p ω * f ω| ≤ K * ∑ ω, if exceptional ω then p ω else 0 := by
  let good := fun ω => if exceptional ω then 0 else p ω * f ω
  let bad := fun ω => if exceptional ω then p ω * f ω else 0
  have hgood : ∑ ω, good ω = 0 := by
    have hneg (ω) : good (swap ω) = -good ω := by
      by_cases h : exceptional ω
      · simp [good, h, (hevent ω).mpr h]
      · simp [good, h, show ¬ exceptional (swap ω) from fun h' => h ((hevent ω).mp h'),
          hsign ω h, hweight ω]
    have hsum := swap.sum_comp good
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith
  have hsplit : (∑ ω, p ω * f ω) = ∑ ω, bad ω := by
    calc
      _ = ∑ ω, (good ω + bad ω) := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : exceptional ω <;> simp [good, bad, h]
      _ = _ := by rw [Finset.sum_add_distrib, hgood, zero_add]
  rw [hsplit, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  by_cases h : exceptional ω
  · simp only [bad, ite_eq_left h, abs_mul, abs_of_nonneg (hp ω)]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hbound ω h) (hp ω)
  · simp [bad, h]

/-- The finite two-copy identity for covariance under independent copies of a
probability law. -/
theorem interfacePerturbedFiniteCovariance_identity {Ω : Type*} [Fintype Ω]
    (p F G : Ω → ℝ) (hp : ∑ ω, p ω = 1) :
    (∑ ω, p ω * (F ω * G ω)) - (∑ ω, p ω * F ω) * (∑ ω, p ω * G ω) =
      ∑ x, ∑ y, (p x * p y) * ((F x - F y) * (G x - G y) / 2) := by
  have hsplit (x y : Ω) :
      (p x * p y) * ((F x - F y) * (G x - G y) / 2) =
        (1 / 2) * ((p x * (F x * G x)) * p y +
          p x * (p y * (F y * G y)) -
          (p x * F x) * (p y * G y) - (p x * G x) * (p y * F y)) := by ring
  have hin (x : Ω) :
      (∑ y, (p x * p y) * ((F x - F y) * (G x - G y) / 2)) =
        (1 / 2) * (p x * (F x * G x) + p x * (∑ y, p y * (F y * G y)) -
          (p x * F x) * (∑ y, p y * G y) - (p x * G x) * (∑ y, p y * F y)) := by
    simp only [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hp, mul_one]
  simp only [hin, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp, one_mul]
  ring

/-- A finite marked switching gives the covariance bound once the graph switch
exchanges the first observable and fixes the second one on good pairs. -/
theorem interfacePerturbedFiniteCovariance_le_of_switch {Ω : Type*} [Fintype Ω]
    (p F G : Ω → ℝ) (pF pG : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hZ : ∑ ω, p ω = 1)
    (hF : ∀ ω, |F ω| ≤ pF) (hG : ∀ ω, |G ω| ≤ pG)
    (swap : Ω × Ω ≃ Ω × Ω) (bad : Ω × Ω → Prop)
    (hw : ∀ ω, p (swap ω).1 * p (swap ω).2 = p ω.1 * p ω.2)
    (hb : ∀ ω, bad (swap ω) ↔ bad ω)
    (hflip : ∀ ω, ¬ bad ω →
      F (swap ω).1 = F ω.2 ∧ F (swap ω).2 = F ω.1 ∧
      G (swap ω).1 = G ω.1 ∧ G (swap ω).2 = G ω.2) :
    |(∑ ω, p ω * (F ω * G ω)) - (∑ ω, p ω * F ω) * (∑ ω, p ω * G ω)| ≤
      (2 * pF * pG) * ∑ ω : Ω × Ω, if bad ω then p ω.1 * p ω.2 else 0 := by
  let f (ω : Ω × Ω) := (p ω.1 * p ω.2) * ((F ω.1 - F ω.2) * (G ω.1 - G ω.2) / 2)
  have hsum := Fintype.sum_prod_type f
  rw [interfacePerturbedFiniteCovariance_identity p F G hZ]
  change |∑ x, ∑ y, f (x, y)| ≤ _
  rw [← hsum]
  apply interfacePerturbedSignedSum_le_of_switch swap bad _ _
    (2 * pF * pG) (fun ω => mul_nonneg (hp ω.1) (hp ω.2)) hw hb
  · intro ω hgood
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hflip ω hgood
    simp only [h₁, h₂, h₃, h₄]
    ring
  · intro ω _
    have hF' : |F ω.1 - F ω.2| ≤ 2 * pF :=
      (abs_sub _ _).trans (by linarith [hF ω.1, hF ω.2])
    have hG' : |G ω.1 - G ω.2| ≤ 2 * pG :=
      (abs_sub _ _).trans (by linarith [hG ω.1, hG ω.2])
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hF' hG' (abs_nonneg _) ((abs_nonneg _).trans hF')) (by norm_num)).trans_eq (by ring)

/-- For every event on the complete observed group lists, the difference of its
two probabilities is bounded by the bad-pair mass. The same switch is used
for all events (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedFiniteEventDifference_le_of_switch
    {Ω₁ Ω₂ O : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p : Ω₁ → ℝ) (q : Ω₂ → ℝ) (obs₁ : Ω₁ → O) (obs₂ : Ω₂ → O)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hZp : ∑ ω, p ω = 1) (hZq : ∑ ω, q ω = 1)
    (swap : Ω₁ × Ω₂ ≃ Ω₁ × Ω₂) (bad : Ω₁ × Ω₂ → Prop)
    (hw : ∀ ω, p (swap ω).1 * q (swap ω).2 = p ω.1 * q ω.2)
    (hb : ∀ ω, bad (swap ω) ↔ bad ω)
    (hflip : ∀ ω, ¬ bad ω →
      obs₁ (swap ω).1 = obs₂ ω.2 ∧ obs₂ (swap ω).2 = obs₁ ω.1)
    (E : O → Prop) :
    |(∑ x, if E (obs₁ x) then p x else 0) - (∑ y, if E (obs₂ y) then q y else 0)| ≤
      ∑ ω : Ω₁ × Ω₂, if bad ω then p ω.1 * q ω.2 else 0 := by
  let ind := fun o => if E o then (1 : ℝ) else 0
  have he :
      (∑ ω : Ω₁ × Ω₂, (p ω.1 * q ω.2) * (ind (obs₁ ω.1) - ind (obs₂ ω.2))) =
        (∑ x, if E (obs₁ x) then p x else 0) - (∑ y, if E (obs₂ y) then q y else 0) := by
    have hterm (x : Ω₁) (y : Ω₂) :
        (p x * q y) * (ind (obs₁ x) - ind (obs₂ y)) =
          (if E (obs₁ x) then p x else 0) * q y -
            p x * (if E (obs₂ y) then q y else 0) := by
      by_cases h₁ : E (obs₁ x) <;> by_cases h₂ : E (obs₂ y) <;> simp [ind, h₁, h₂]
    simp only [Fintype.sum_prod_type, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hZp, hZq, one_mul, mul_one]
  rw [← he, ← one_mul (∑ ω : Ω₁ × Ω₂, if bad ω then p ω.1 * q ω.2 else 0)]
  apply interfacePerturbedSignedSum_le_of_switch swap bad _ _ 1
    (fun ω => mul_nonneg (hp ω.1) (hq ω.2)) hw hb
  · intro ω hgood
    obtain ⟨h₁, h₂⟩ := hflip ω hgood
    simp only [h₁, h₂]
    ring
  · intro ω _
    by_cases h₁ : E (obs₁ ω.1) <;> by_cases h₂ : E (obs₂ ω.2) <;> norm_num [ind, h₁, h₂]

/-- A bounded-radius connection can be controlled by the presence of one observed
group. The group tail may already include the union over the two copies. -/
theorem interfacePerturbedSmallRadius_le_of_oneGroup
    {Ω Site : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A : Finset Site) (exceptional : Set Ω) (observed : Site → Set Ω)
    (C a : ℝ) (R r r₀ : ℕ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : r ≤ r₀)
    (hcover : exceptional ⊆ ⋃ x ∈ (A : Set Site), observed x)
    (hone : ∀ x ∈ A, μ (observed x) ≤
      ENNReal.ofReal (C * (Real.exp (-a) + Real.exp (-(R : ℝ))))) :
    μ exceptional ≤ ENNReal.ofReal
      (C * A.card * (Real.exp (-a / (r₀ + 1) * r) +
        Real.exp (-(R : ℝ) / (r₀ + 1) * r))) := by
  have hratio : (r : ℝ) / (r₀ + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hr' : (r : ℝ) ≤ r₀ := by exact_mod_cast hr
    linarith
  have hdecay (d : ℝ) (hd : 0 ≤ d) :
      Real.exp (-d) ≤ Real.exp (-d / (r₀ + 1) * r) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hratio hd
    calc
      -d ≤ -(d * ((r : ℝ) / (r₀ + 1))) := neg_le_neg (by simpa only [mul_one] using hh)
      _ = _ := by ring
  let b := C * (Real.exp (-a / (r₀ + 1) * r) + Real.exp (-(R : ℝ) / (r₀ + 1) * r))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ ∑ x ∈ A, μ (observed x) :=
      (MeasureTheory.measure_mono hcover).trans (MeasureTheory.measure_biUnion_finset_le _ _)
    _ ≤ ∑ _x ∈ A, ENNReal.ofReal b := by
      apply Finset.sum_le_sum
      intro x hx
      exact (hone x hx).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add (hdecay a ha) (hdecay R (Nat.cast_nonneg _))) hC))
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hb)]
      simp only [Finset.sum_const, nsmul_eq_mul, b]
      ring_nf

/-- The small-radius version before averaging. One observed thin group pays
the exponential at distance one. One observed fat group suffices for the
reference witness at the fixed radius. -/
theorem interfacePerturbedSmallRadius_quenched_le_of_oneGroup
    {Ω Site : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A : Finset Site) (exceptional : Set Ω) (observed : Site → Set Ω)
    (bad : Site → Prop) (C a : ℝ) (r r₀ : ℕ) (hr : r ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hcover : exceptional ⊆ ⋃ x ∈ (A : Set Site), observed x)
    (hone : ∀ x ∈ A, μ (observed x) ≤ ENNReal.ofReal
      (C * Real.exp (-a) + if bad x then 1 else 0)) :
    μ exceptional ≤ ENNReal.ofReal
      (C * A.card * Real.exp (-a / (r₀ + 1) * r) +
        ∑ x ∈ A, if bad x then 1 else 0) := by
  have hratio : (r : ℝ) / (r₀ + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hr' : (r : ℝ) ≤ r₀ := by exact_mod_cast hr
    linarith
  have hdecay : Real.exp (-a) ≤ Real.exp (-a / (r₀ + 1) * r) := by
    apply Real.exp_le_exp.mpr
    calc
      -a ≤ -(a * ((r : ℝ) / (r₀ + 1))) :=
        neg_le_neg (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio ha)
      _ = _ := by ring
  let b (x : Site) :=
    C * Real.exp (-a / (r₀ + 1) * r) + if bad x then (1 : ℝ) else 0
  have hb x : 0 ≤ b x :=
    add_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (by split_ifs <;> norm_num)
  calc
    _ ≤ ∑ x ∈ A, μ (observed x) :=
      (MeasureTheory.measure_mono hcover).trans (MeasureTheory.measure_biUnion_finset_le _ _)
    _ ≤ ∑ x ∈ A, ENNReal.ofReal (b x) :=
      Finset.sum_le_sum fun x hx => (hone x hx).trans
        (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left hdecay hC) le_rfl))
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hb x)]
      simp only [b, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 2
      ring

/-- Annealing a pointwise locality error requires only the probability of each
reference witness event. This finite-image statement applies to both the TV and
the scaled conditional covariance errors. -/
theorem interfacePerturbedAnnealed_le_of_witnessTail
    {Image Site : Type*} [Fintype Image] (A : Finset Site)
    (p err : Image → ℝ) (bad : Image → Site → Prop) (b C t : ℝ)
    (hp : ∀ φ, 0 ≤ p φ) (hZ : ∑ φ, p φ = 1) (hC : 0 ≤ C)
    (hpoint : ∀ φ, err φ ≤ b + C * ∑ x ∈ A, if bad φ x then 1 else 0)
    (htail : ∀ x ∈ A, (∑ φ, if bad φ x then p φ else 0) ≤ t) :
    ∑ φ, p φ * err φ ≤ b + C * A.card * t := by
  calc
    _ ≤ ∑ φ, p φ * (b + C * ∑ x ∈ A, if bad φ x then 1 else 0) :=
      Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (hpoint φ) (hp φ)
    _ = b + C * ∑ x ∈ A, ∑ φ, if bad φ x then p φ else 0 := by
      have hterm (φ : Image) (x : Site) :
          p φ * (if bad φ x then 1 else 0) = if bad φ x then p φ else 0 := by
        by_cases h : bad φ x <;> simp [h]
      have hsingle (φ : Image) :
          p φ * (b + C * ∑ x ∈ A, if bad φ x then 1 else 0) =
            p φ * b + C * ∑ x ∈ A, if bad φ x then p φ else 0 := by
        rw [mul_add, mul_left_comm (p φ) C, Finset.mul_sum]
        simp only [hterm]
      have hcomm : (∑ φ, ∑ x ∈ A, if bad φ x then p φ else 0) =
          ∑ x ∈ A, ∑ φ, if bad φ x then p φ else 0 := Finset.sum_comm
      rw [show (∑ φ, p φ * (b + C * ∑ x ∈ A, if bad φ x then 1 else 0)) =
          ∑ φ, (p φ * b + C * ∑ x ∈ A, if bad φ x then p φ else 0) from
        Finset.sum_congr rfl (fun φ _ => hsingle φ)]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hZ, one_mul, ← Finset.mul_sum, hcomm]
    _ ≤ _ := by
      rw [mul_assoc]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ ∑ _x ∈ A, t := Finset.sum_le_sum htail
        _ = _ := by simp [nsmul_eq_mul]

end
end TiltedIsing.Impl.Interface

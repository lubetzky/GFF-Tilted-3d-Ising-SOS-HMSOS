-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Models.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Summability and probability for the frozen SOS laws

This module proves the finite-dimensional exponential summability estimates needed to normalize the
SOS Gibbs laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing

private noncomputable def expAbs (β : ℝ) (z : ℤ) : ℝ := Real.exp (-β * |(z : ℝ)|)

private theorem summable_expAbs_int {β : ℝ} (hβ : 0 < β) :
    Summable (expAbs β) := by
  have hnat : Summable (fun k : ℕ => Real.exp ((k : ℝ) * (-β))) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hβ)
  apply (summable_int_iff_summable_nat_and_neg).2
  constructor
  · refine hnat.congr ?_
    intro k
    simp [expAbs, abs_of_nonneg (show 0 ≤ (k : ℝ) by positivity), mul_comm]
  · refine hnat.congr ?_
    intro k
    simp [expAbs, abs_of_nonneg (show 0 ≤ (k : ℝ) by positivity), mul_comm]

private theorem summable_expAbs_fin (β : ℝ) (hβ : 0 < β) :
    ∀ m : ℕ, Summable (fun f : Fin m → ℤ => ∏ i, expAbs β (f i)) := by
  intro m
  induction m with
  | zero =>
      simpa using (hasSum_fintype (fun _ : Fin 0 → ℤ => (1 : ℝ))).summable
  | succ m ih =>
      let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
      have hpair : Summable (fun p : ℤ × (Fin m → ℤ) =>
          expAbs β p.1 * ∏ i, expAbs β (p.2 i)) := by
        apply (summable_prod_of_nonneg (f := fun p : ℤ × (Fin m → ℤ) =>
          expAbs β p.1 * ∏ i, expAbs β (p.2 i)) (by
            intro p
            dsimp [expAbs]
            positivity)).2
        constructor
        · intro z
          exact (ih).mul_left (expAbs β z)
        · have hout : Summable (fun z : ℤ => expAbs β z *
              (∑' f : Fin m → ℤ, ∏ i, expAbs β (f i))) :=
            (summable_expAbs_int hβ).mul_right _
          refine hout.congr ?_
          intro z
          rw [← (ih).tsum_mul_left (expAbs β z)]
      apply (Equiv.summable_iff e).1
      convert hpair using 1
      funext p
      simp [e, Fin.consEquiv, Fin.prod_univ_succ]

private theorem summable_expAbs_pi {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    Summable (fun f : ι → ℤ => ∏ i, expAbs β (f i)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ep : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) :=
    Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℤ) e
  have hfin := summable_expAbs_fin β hβ (Fintype.card ι)
  apply (Equiv.summable_iff ep.symm).1
  convert hfin using 1
  funext f
  simp only [Function.comp_apply, ep, Equiv.piCongrLeft_symm_apply]
  exact Fintype.prod_equiv e
    (fun x : ι => expAbs β (f (e x)))
    (fun i : Fin (Fintype.card ι) => expAbs β (f i))
    (by intro x; rfl)

private theorem sos_period₁_int (n Θ₁ Θ₂ : ℕ+) (h : ℤ × ℤ → ℤ)
    (hh : h ∈ sosHeights n Θ₁ Θ₂) (x y q : ℤ) :
    h (x + q * ((n : ℕ) : ℤ), y) = h (x, y) - q * ((Θ₁ : ℕ) : ℤ) := by
  rcases hh with ⟨_, hperiod⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x + (k : ℤ) * ((n : ℕ) : ℤ), y)).1
      have hx : x + (k + 1) * ((n : ℕ) : ℤ) =
          x + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) := by ring
      rw [hx, hs, ih]
      ring
  | pred k ih =>
      let x' := x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ)
      have hs := (hperiod (x', y)).1
      have hx : x' + ((n : ℕ) : ℤ) = x + (- (k : ℤ)) * ((n : ℕ) : ℤ) := by
        dsimp [x']
        ring
      rw [hx] at hs
      have htarget : h (x', y) = h (x + (- (k : ℤ)) * ((n : ℕ) : ℤ), y) +
          ((Θ₁ : ℕ) : ℤ) := by linarith
      rw [htarget, ih]
      ring

private theorem sos_period₂_int (n Θ₁ Θ₂ : ℕ+) (h : ℤ × ℤ → ℤ)
    (hh : h ∈ sosHeights n Θ₁ Θ₂) (x y q : ℤ) :
    h (x, y + q * ((n : ℕ) : ℤ)) = h (x, y) - q * ((Θ₂ : ℕ) : ℤ) := by
  rcases hh with ⟨_, hperiod⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x, y + (k : ℤ) * ((n : ℕ) : ℤ))).2
      have hy : y + (k + 1) * ((n : ℕ) : ℤ) =
          y + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) := by ring
      rw [hy, hs, ih]
      ring
  | pred k ih =>
      let y' := y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ)
      have hs := (hperiod (x, y')).2
      have hy : y' + ((n : ℕ) : ℤ) = y + (- (k : ℤ)) * ((n : ℕ) : ℤ) := by
        dsimp [y']
        ring
      rw [hy] at hs
      have htarget : h (x, y') = h (x, y + (- (k : ℤ)) * ((n : ℕ) : ℤ)) +
          ((Θ₂ : ℕ) : ℤ) := by linarith
      rw [htarget, ih]
      ring

private theorem sos_normalize (n Θ₁ Θ₂ : ℕ+) (h : ℤ × ℤ → ℤ)
    (hh : h ∈ sosHeights n Θ₁ Θ₂) (x y : ℤ) :
    h (x, y) = h (x % ((n : ℕ) : ℤ), y % ((n : ℕ) : ℤ)) -
      (x / ((n : ℕ) : ℤ)) * ((Θ₁ : ℕ) : ℤ) -
      (y / ((n : ℕ) : ℤ)) * ((Θ₂ : ℕ) : ℤ) := by
  let N : ℤ := ((n : ℕ) : ℤ)
  let A : ℤ := ((Θ₁ : ℕ) : ℤ)
  let B : ℤ := ((Θ₂ : ℕ) : ℤ)
  have hx : x % N + (x / N) * N = x := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv x N
  have hy : y % N + (y / N) * N = y := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv y N
  have hpx := sos_period₁_int n Θ₁ Θ₂ h hh (x % N) y (x / N)
  have hpy := sos_period₂_int n Θ₁ Θ₂ h hh (x % N) (y % N) (y / N)
  have h₁ : h (x, y) = h (x % N, y) - (x / N) * A := by
    simpa only [N, A, hx] using hpx
  have h₂ : h (x % N, y) = h (x % N, y % N) - (y / N) * B := by
    simpa only [N, B, hy] using hpy
  rw [h₁, h₂]
  dsimp [N, A, B]
  ring

private theorem sos_eq_of_gradients (n Θ₁ Θ₂ : ℕ+)
    (h₁ h₂ : ℤ × ℤ → ℤ)
    (hh₁ : h₁ ∈ sosHeights n Θ₁ Θ₂) (hh₂ : h₂ ∈ sosHeights n Θ₁ Θ₂)
    (hgrad : ∀ x y : ℤ, 0 ≤ x → x < ((n : ℕ) : ℤ) →
      0 ≤ y → y < ((n : ℕ) : ℤ) →
      (h₁ (x + 1, y) - h₁ (x, y) = h₂ (x + 1, y) - h₂ (x, y)) ∧
      (h₁ (x, y + 1) - h₁ (x, y) = h₂ (x, y + 1) - h₂ (x, y))) :
    h₁ = h₂ := by
  have hroot₁ : h₁ (0, 0) = 0 := hh₁.1
  have hroot₂ : h₂ (0, 0) = 0 := hh₂.1
  have hrow : ∀ i : ℕ, (i : ℤ) < ((n : ℕ) : ℤ) →
      h₁ (i, 0) = h₂ (i, 0) := by
    intro i
    induction i with
    | zero => intro _; simpa using hroot₁.trans hroot₂.symm
    | succ i ih =>
        intro hi
        have hiNat : i + 1 < (n : ℕ) := by exact_mod_cast hi
        have hi' : (i : ℤ) < ((n : ℕ) : ℤ) := by
          exact_mod_cast (Nat.lt_of_succ_lt hiNat)
        have he := (hgrad (i : ℤ) 0 (by positivity) hi' (by omega) (by
          have hn : 0 < ((n : ℕ) : ℤ) := by positivity
          omega)).1
        rw [ih hi'] at he
        have : h₁ (↑i + 1, 0) = h₂ (↑i + 1, 0) := by linarith
        simpa [Nat.cast_succ] using this
  have hbase : ∀ i j : ℕ, (i : ℤ) < ((n : ℕ) : ℤ) →
      (j : ℤ) < ((n : ℕ) : ℤ) → h₁ (i, j) = h₂ (i, j) := by
    intro i j hi
    induction j with
    | zero => intro _; exact hrow i hi
    | succ j ih =>
        intro hj
        have hjNat : j + 1 < (n : ℕ) := by exact_mod_cast hj
        have hj' : (j : ℤ) < ((n : ℕ) : ℤ) := by
          exact_mod_cast (Nat.lt_of_succ_lt hjNat)
        have he := (hgrad (i : ℤ) (j : ℤ) (by positivity) hi (by positivity) hj').2
        rw [ih hj'] at he
        have : h₁ (↑i, ↑j + 1) = h₂ (↑i, ↑j + 1) := by linarith
        simpa [Nat.cast_succ] using this
  funext p
  rcases p with ⟨x, y⟩
  have hnorm₁ := sos_normalize n Θ₁ Θ₂ h₁ hh₁ x y
  have hnorm₂ := sos_normalize n Θ₁ Θ₂ h₂ hh₂ x y
  have hrx0 : 0 ≤ x % ((n : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  have hrxn : x % ((n : ℕ) : ℤ) < ((n : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ (by positivity)
  have hry0 : 0 ≤ y % ((n : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  have hryn : y % ((n : ℕ) : ℤ) < ((n : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ (by positivity)
  have hrxNat : (x % ((n : ℕ) : ℤ)).toNat < (n : ℕ) := by
    have hcast : ((x % ((n : ℕ) : ℤ)).toNat : ℤ) =
        x % ((n : ℕ) : ℤ) := Int.toNat_of_nonneg hrx0
    have hlt : ((x % ((n : ℕ) : ℤ)).toNat : ℤ) < ((n : ℕ) : ℤ) := by
      rw [hcast]
      exact hrxn
    exact_mod_cast hlt
  have hryNat : (y % ((n : ℕ) : ℤ)).toNat < (n : ℕ) := by
    have hcast : ((y % ((n : ℕ) : ℤ)).toNat : ℤ) =
        y % ((n : ℕ) : ℤ) := Int.toNat_of_nonneg hry0
    have hlt : ((y % ((n : ℕ) : ℤ)).toNat : ℤ) < ((n : ℕ) : ℤ) := by
      rw [hcast]
      exact hryn
    exact_mod_cast hlt
  have htile : h₁ (x % ((n : ℕ) : ℤ), y % ((n : ℕ) : ℤ)) =
      h₂ (x % ((n : ℕ) : ℤ), y % ((n : ℕ) : ℤ)) := by
    simpa [Int.toNat_of_nonneg hrx0, Int.toNat_of_nonneg hry0] using
      hbase (Int.toNat (x % ((n : ℕ) : ℤ))) (Int.toNat (y % ((n : ℕ) : ℤ)))
        (by exact_mod_cast hrxNat) (by exact_mod_cast hryNat)
  rw [hnorm₁, hnorm₂, htile]

private def sosVertexFinset (n : ℕ+) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) ×ˢ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ)

private abbrev SosVertex (n : ℕ+) := {x : ℤ × ℤ // x ∈ sosVertexFinset n}

private noncomputable def sosGradient (n : ℕ+) (h : ℤ × ℤ → ℤ)
    (e : SosVertex n × Fin 2) : ℤ :=
  if e.2 = 0 then h (e.1.1.1 + 1, e.1.1.2) - h e.1.1
  else h (e.1.1.1, e.1.1.2 + 1) - h e.1.1

private theorem sosEnergy_real_eq_grad_sum (n : ℕ+) (h : ℤ × ℤ → ℤ) :
    (sosEnergy n h : ℝ) = ∑ e : SosVertex n × Fin 2,
      |(sosGradient n h e : ℝ)| := by
  classical
  let T := sosVertexFinset n
  unfold sosEnergy
  simp only [Int.cast_sum, Int.cast_add, Int.cast_abs]
  rw [Finset.sum_subtype
    (Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) ×ˢ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))
    (by intro x; rfl)]
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro x
  rw [Fin.sum_univ_two]
  simp [sosGradient]

private theorem sosGradient_injective (n Θ₁ Θ₂ : ℕ+)
    (f g : {h : ℤ × ℤ → ℤ // h ∈ sosHeights n Θ₁ Θ₂})
    (hfg : sosGradient n f.1 = sosGradient n g.1) : f = g := by
  apply Subtype.ext
  apply sos_eq_of_gradients n Θ₁ Θ₂ f.1 g.1 f.2 g.2
  intro x y hx0 hxn hy0 hyn
  have hv : (x, y) ∈ sosVertexFinset n := by
    simp [sosVertexFinset, Finset.mem_product, Finset.mem_Ico, hx0, hxn, hy0, hyn]
  let v : SosVertex n := ⟨(x, y), hv⟩
  have hdx := congrFun hfg (v, (0 : Fin 2))
  have hdy := congrFun hfg (v, (1 : Fin 2))
  constructor
  · simpa [sosGradient] using hdx
  · simpa [sosGradient] using hdy

private theorem sosBoltzmann_eq_gradient_product (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (h : {f : ℤ × ℤ → ℤ // f ∈ sosHeights n Θ₁ Θ₂}) :
    Real.exp (-β * (sosEnergy n h.1 : ℝ)) =
      ∏ e : SosVertex n × Fin 2, expAbs β (sosGradient n h.1 e) := by
  rw [sosEnergy_real_eq_grad_sum]
  rw [Finset.mul_sum (Finset.univ : Finset (SosVertex n × Fin 2))
    (fun e => |(sosGradient n h.1 e : ℝ)|) (-β)]
  rw [Real.exp_sum]
  simp [expAbs]

/-- The SOS Boltzmann weights are summable at every positive inverse temperature. -/
theorem sosBoltzmann_summable (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (fun h : sosHeights n Θ₁ Θ₂ =>
      Real.exp (-β * (sosEnergy n h : ℝ))) := by
  classical
  let G := SosVertex n × Fin 2
  have hfiniteProduct : Summable (fun g : G → ℤ => ∏ e, expAbs β (g e)) :=
    summable_expAbs_pi hβ
  let gradient : {h : ℤ × ℤ → ℤ // h ∈ sosHeights n Θ₁ Θ₂} → G → ℤ :=
    fun h e => sosGradient n h.1 e
  have hgradient : Function.Injective gradient := by
    intro h k heq
    exact sosGradient_injective n Θ₁ Θ₂ h k heq
  have hcomp := hfiniteProduct.comp_injective hgradient
  refine hcomp.congr ?_
  intro h
  exact (sosBoltzmann_eq_gradient_product β n Θ₁ Θ₂ h).symm

/-- The HMSOS Boltzmann weights are summable at every positive inverse temperature. -/
theorem hmsosBoltzmann_summable (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (fun h : {f ∈ sosHeights n Θ₁ Θ₂ |
        ∀ x : ℤ × ℤ, f (x.1, x.2 + 1) ≤ f x} =>
      Real.exp (-β * (sosEnergy n h : ℝ))) := by
  have hsos := sosBoltzmann_summable β hβ n Θ₁ Θ₂
  exact hsos.comp_injective
    (i := fun h : {f ∈ sosHeights n Θ₁ Θ₂ |
      ∀ x : ℤ × ℤ, f (x.1, x.2 + 1) ≤ f x} =>
        (⟨h.1, h.2.1⟩ : sosHeights n Θ₁ Θ₂))
    (by
      intro a b hab
      have hval : a.1 = b.1 := by
        have h' := congrArg
          (fun z : sosHeights n Θ₁ Θ₂ => (z : ℤ × ℤ → ℤ)) hab
        simpa using h'
      exact Subtype.ext hval)

/-- The rooted SOS Gibbs law is a probability measure at positive inverse temperature. -/
theorem sosLaw_isProbabilityMeasure (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (sosLaw β n Θ₁ Θ₂) := by
  simpa [sosLaw] using
    (gibbsLaw_isProbabilityMeasure_of_summable
      (sosHeights n Θ₁ Θ₂) (fun h => (sosEnergy n h : ℝ)) id β
      (sosBoltzmann_summable β hβ n Θ₁ Θ₂)
      (sosHeights_nonempty n Θ₁ Θ₂))

/-- The rooted HMSOS Gibbs law is a probability measure at positive inverse temperature. -/
theorem hmsosLaw_isProbabilityMeasure (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (hmsosLaw β n Θ₁ Θ₂) := by
  simpa [hmsosLaw] using
    (gibbsLaw_isProbabilityMeasure_of_summable
      {h ∈ sosHeights n Θ₁ Θ₂ | ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x}
      (fun h => (sosEnergy n h : ℝ)) id β
      (hmsosBoltzmann_summable β hβ n Θ₁ Θ₂)
      (hmsosHeights_nonempty n Θ₁ Θ₂))

end TiltedIsing

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightSpectralTorus
public import TiltedIsing.Impl.Height.HeightSpectralIdentity
import Mathlib.Tactic

/-!
# The Parseval pairing of a torus `L²` function against a planar test function

Lemma 5.52 [`lem:low-momentum-density-comparison`] ("Test the two source slots with Schwartz profiles of Fourier support in `U`. On the lattice the shell expansion gives the actual covariance on these profiles"). For a function
`F ∈ L²(𝕋²)` with lattice Fourier coefficients `κ x = (2π)^{-2} ∫_{[-π,π]²} e^{ip·x} F(p) dp` and
a continuous real test function `ψ` on the plane vanishing outside the ball of radius `π`, we prove
`∑_x κ x ψ̌(x) = ∫_{[-π,π]²} ψ F`, where `ψ̌(x) = ∫ ψ(q) e^{-iq·x} dq`, as a `HasSum`.
The proof periodizes `ψ` to the torus and applies Mathlib's Parseval identity
`UnitAddTorus.hasSum_prod_mFourierCoeff`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate

namespace TiltedIsing.Impl.Height

noncomputable section

local notation "Plane" => HeightTestPlane

local instance haarMeasureSpaceParseval : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance haarProbabilityParseval : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The Fourier transform of a planar test function at a lattice point:
`ψ̌(x) = ∫ ψ(q) e^{-iq·x} dq`. -/
def heightLatticeTransform (ψ : Plane → ℝ) (x : ℤ × ℤ) : ℂ :=
  ∫ q, (ψ q : ℂ) * heightTestPhase q (-x)

/-- The representative in `(-π, π]²` of a point of the torus, as a planar momentum. -/
def torusRep (t : UnitAddTorus (Fin 2)) : Plane :=
  WithLp.toLp 2 (fun i => 2 * Real.pi * (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (t i)).1)

/-- The periodization of a planar function with support in `(-π, π)²` to the torus. -/
def periodizeTest (ψ : Plane → ℝ) (t : UnitAddTorus (Fin 2)) : ℂ := (ψ (torusRep t) : ℂ)

theorem measurable_torusRep : Measurable torusRep := by
  have h : Measurable (fun (t : UnitAddTorus (Fin 2)) (i : Fin 2) =>
      2 * Real.pi * (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (t i)).1) := by
    refine measurable_pi_iff.2 fun i => measurable_const.mul ?_
    exact measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc 1 (-(1 / 2 : ℝ))).measurable.comp (measurable_pi_apply i))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp h

theorem measurable_periodizeTest {ψ : Plane → ℝ} (hψ : Measurable ψ) :
    Measurable (periodizeTest ψ) :=
  Complex.measurable_ofReal.comp (hψ.comp measurable_torusRep)

private theorem rep_coord (y : ℝ) (hy : y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ((AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (y : UnitAddCircle)).1 = y) ∨
    (y = -(1 / 2) ∧ (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (y : UnitAddCircle)).1 = 1 / 2) := by
  rcases hy.1.eq_or_lt with h | h
  · right
    refine ⟨h.symm, ?_⟩
    have h1 : ((-(1 / 2 : ℝ) + 1 : ℝ) : UnitAddCircle) = ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle) :=
      AddCircle.coe_add_period 1 _
    have h2 : (-(1 / 2 : ℝ) + 1) ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
      ⟨by norm_num, le_rfl⟩
    rw [← h, ← h1]
    have := AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) h2
    rw [this]
    norm_num
  · left
    exact AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) ⟨h, by linarith [hy.2]⟩

theorem torusRep_norm_coord (t : UnitAddTorus (Fin 2)) (i : Fin 2) :
    |torusRep t i| ≤ Real.pi := by
  have h := (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (t i)).2
  simp only [mem_Ioc] at h
  simp only [torusRep]
  have hpi := Real.pi_pos
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

/-- Periodization is the identity on the closed momentum square, as far as a test function
vanishing outside the ball of radius `π` can see. -/
theorem periodizeTest_momentumTorusPoint {ψ : Plane → ℝ}
    (hψ0 : ∀ p : Plane, Real.pi ≤ ‖p‖ → ψ p = 0) {p : Plane} (hp : p ∈ heightSpectralSquare) :
    periodizeTest ψ (momentumTorusPoint p) = (ψ p : ℂ) := by
  unfold periodizeTest
  congr 1
  have hpi := Real.pi_pos
  have hcoord : ∀ i, torusRep (momentumTorusPoint p) i = p i ∨
      (p i = -Real.pi ∧ torusRep (momentumTorusPoint p) i = Real.pi) := by
    intro i
    have hy : p i / (2 * Real.pi) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      have := hp i
      rw [abs_le] at this
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith [this.1]
      · rw [div_le_iff₀ (by positivity)]; nlinarith [this.2]
    rcases rep_coord _ hy with h | ⟨h1, h2⟩
    · left
      simp only [torusRep, momentumTorusPoint]
      rw [h]
      field_simp
    · right
      constructor
      · have : p i = (p i / (2 * Real.pi)) * (2 * Real.pi) := by field_simp
        rw [this, h1]; ring
      · simp only [torusRep, momentumTorusPoint]
        rw [h2]; ring
  by_cases h : ∀ i, torusRep (momentumTorusPoint p) i = p i
  · congr 1
    ext i
    exact h i
  · rw [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rcases hcoord i with h | ⟨h1, h2⟩
    · exact absurd h hi
    · have hn1 : Real.pi ≤ ‖p‖ := by
        have := PiLp.norm_apply_le p i
        rw [Real.norm_eq_abs, h1, abs_neg, abs_of_pos hpi] at this
        exact this
      have hn2 : Real.pi ≤ ‖torusRep (momentumTorusPoint p)‖ := by
        have := PiLp.norm_apply_le (torusRep (momentumTorusPoint p)) i
        rw [Real.norm_eq_abs, h2, abs_of_pos hpi] at this
        exact this
      rw [hψ0 _ hn1, hψ0 _ hn2]

theorem conj_heightLatticeTransform (ψ : Plane → ℝ) (x : ℤ × ℤ) :
    conj (heightLatticeTransform ψ x) = heightLatticeTransform ψ (-x) := by
  unfold heightLatticeTransform
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [map_mul, Complex.conj_ofReal, conj_heightTestPhase, neg_neg]

/-- Lattice Fourier coefficients of a torus function in the height-momentum convention
`κ x = (2π)^{-2} ∫_{[-π,π]²} e^{ip·x} F(p) dp`. -/
def torusLatticeCoeff (F : UnitAddTorus (Fin 2) → ℂ) (x : ℤ × ℤ) : ℂ :=
  (∫ p in heightSpectralSquare, heightTestPhase p x * F (momentumTorusPoint p)) /
    (((2 * Real.pi) ^ 2 : ℝ) : ℂ)

private theorem not_mem_square_norm {p : Plane} (hp : p ∉ heightSpectralSquare) :
    Real.pi ≤ ‖p‖ := by
  simp only [heightSpectralSquare, mem_ofPred_eq, not_forall, not_le] at hp
  obtain ⟨i, hi⟩ := hp
  have := PiLp.norm_apply_le p i
  rw [Real.norm_eq_abs] at this
  linarith

private theorem integral_square_eq_integral {ψ : Plane → ℝ}
    (hψ0 : ∀ p : Plane, Real.pi ≤ ‖p‖ → ψ p = 0) (x : ℤ × ℤ) :
    ∫ p in heightSpectralSquare, (ψ p : ℂ) * heightTestPhase p x =
      ∫ p, (ψ p : ℂ) * heightTestPhase p x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  rw [hψ0 p (not_mem_square_norm hp)]
  simp

theorem memLp_periodizeTest {ψ : Plane → ℝ} (hψ : Continuous ψ)
    (hψ0 : ∀ p : Plane, Real.pi ≤ ‖p‖ → ψ p = 0) :
    MemLp (periodizeTest ψ) 2 (volume : Measure (UnitAddTorus (Fin 2))) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) Real.pi).exists_bound_of_continuousOn
    hψ.continuousOn
  refine MemLp.of_bound (measurable_periodizeTest hψ.measurable).aestronglyMeasurable (max C 0)
    (Filter.Eventually.of_forall fun t => ?_)
  unfold periodizeTest
  rw [Complex.norm_real]
  by_cases h : Real.pi ≤ ‖torusRep t‖
  · rw [hψ0 _ h]; simp
  · exact (hC _ (by rw [mem_closedBall, dist_zero_right]; exact (not_le.1 h).le)).trans
      (le_max_left _ _)

theorem mFourierCoeff_periodizeTest {ψ : Plane → ℝ} (hψ : Continuous ψ)
    (hψ0 : ∀ p : Plane, Real.pi ≤ ‖p‖ → ψ p = 0) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (periodizeTest ψ) n =
      heightLatticeTransform ψ (n 0, n 1) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast this.ne'
  unfold UnitAddTorus.mFourierCoeff
  simp only [smul_eq_mul]
  have h := integral_square_phase_comp (-n)
    (measurable_periodizeTest hψ.measurable).aestronglyMeasurable
  rw [eq_div_iff hpi, mul_comm, ← h]
  have hx : ((-n) 0, (-n) 1) = -(n 0, n 1) := by simp
  rw [hx]
  have h2 : ∫ p in heightSpectralSquare, heightTestPhase p (-(n 0, n 1)) *
        periodizeTest ψ (momentumTorusPoint p) =
      ∫ p in heightSpectralSquare, (ψ p : ℂ) * heightTestPhase p (-(n 0, n 1)) := by
    refine setIntegral_congr_fun measurableSet_heightSpectralSquare fun p hp => ?_
    rw [periodizeTest_momentumTorusPoint hψ0 hp, mul_comm]
  rw [h2, integral_square_eq_integral hψ0]
  rfl

theorem mFourierCoeff_eq_torusLatticeCoeff {F : UnitAddTorus (Fin 2) → ℂ}
    (hF : AEStronglyMeasurable F (volume : Measure (UnitAddTorus (Fin 2)))) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff F n = torusLatticeCoeff F (-(n 0, n 1)) := by
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast this.ne'
  unfold UnitAddTorus.mFourierCoeff torusLatticeCoeff
  simp only [smul_eq_mul]
  have h := integral_square_phase_comp (-n) hF
  have hx : ((-n) 0, (-n) 1) = -(n 0, n 1) := by simp
  rw [hx] at h
  rw [h]
  field_simp

private def negLatticeEquiv : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun n := (-(n 0), -(n 1))
  invFun x := ![-x.1, -x.2]
  left_inv n := by ext i; fin_cases i <;> simp
  right_inv x := by simp

/-- Parseval pairing: the lattice coefficients of an `L²` torus function against the lattice
Fourier transform of a test function sum to the pairing of the planar densities. -/
theorem hasSum_torusLatticeCoeff_mul_transform {F : UnitAddTorus (Fin 2) → ℂ}
    (hF : MemLp F 2 (volume : Measure (UnitAddTorus (Fin 2)))) {ψ : Plane → ℝ}
    (hψ : Continuous ψ) (hψ0 : ∀ p : Plane, Real.pi ≤ ‖p‖ → ψ p = 0) :
    HasSum (fun x : ℤ × ℤ => torusLatticeCoeff F x * heightLatticeTransform ψ x)
      (∫ p in heightSpectralSquare, (ψ p : ℂ) * F (momentumTorusPoint p)) := by
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hΦ := memLp_periodizeTest hψ hψ0
  let fL : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) := hΦ.toLp (periodizeTest ψ)
  let gL : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) := hF.toLp F
  have hP := UnitAddTorus.hasSum_prod_mFourierCoeff fL gL
  have hcf : ∀ n, UnitAddTorus.mFourierCoeff (fL : UnitAddTorus (Fin 2) → ℂ) n =
      UnitAddTorus.mFourierCoeff (periodizeTest ψ) n := fun n =>
    integral_congr_ae (by filter_upwards [hΦ.coeFn_toLp] with t ht; rw [ht])
  have hcg : ∀ n, UnitAddTorus.mFourierCoeff (gL : UnitAddTorus (Fin 2) → ℂ) n =
      UnitAddTorus.mFourierCoeff F n := fun n =>
    integral_congr_ae (by filter_upwards [hF.coeFn_toLp] with t ht; rw [ht])
  have hint : ∫ t, conj ((fL : UnitAddTorus (Fin 2) → ℂ) t) * (gL : UnitAddTorus (Fin 2) → ℂ) t =
      ∫ t, conj (periodizeTest ψ t) * F t :=
    integral_congr_ae (by
      filter_upwards [hΦ.coeFn_toLp, hF.coeFn_toLp] with t h1 h2; rw [h1, h2])
  simp only [hcf, hcg, hint] at hP
  -- evaluate the terms
  have hterm : ∀ n : Fin 2 → ℤ,
      conj (UnitAddTorus.mFourierCoeff (periodizeTest ψ) n) * UnitAddTorus.mFourierCoeff F n =
        (torusLatticeCoeff F (negLatticeEquiv n) * heightLatticeTransform ψ (negLatticeEquiv n)) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [mFourierCoeff_periodizeTest hψ hψ0, mFourierCoeff_eq_torusLatticeCoeff hF.aestronglyMeasurable,
      map_div₀, conj_heightLatticeTransform, Complex.conj_ofReal]
    have : negLatticeEquiv n = -(n 0, n 1) := by simp [negLatticeEquiv]
    rw [this]; ring
  simp only [hterm] at hP
  have hP' : HasSum (fun x : ℤ × ℤ =>
      (torusLatticeCoeff F x * heightLatticeTransform ψ x) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
      (∫ t, conj (periodizeTest ψ t) * F t) :=
    (negLatticeEquiv.hasSum_iff (f := fun x : ℤ × ℤ =>
      (torusLatticeCoeff F x * heightLatticeTransform ψ x) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))).1 hP
  have hP'' := hP'.mul_left (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
  convert hP'' using 1
  · funext x; field_simp
  · have hg : AEStronglyMeasurable (fun t => conj (periodizeTest ψ t) * F t)
        (volume : Measure (UnitAddTorus (Fin 2))) :=
      (Complex.continuous_conj.measurable.comp
        (measurable_periodizeTest hψ.measurable)).aestronglyMeasurable.mul hF.aestronglyMeasurable
    have h := integral_square_comp_momentumTorusPoint (fun t => conj (periodizeTest ψ t) * F t) hg
    have h2 : ∫ p in heightSpectralSquare, (ψ p : ℂ) * F (momentumTorusPoint p) =
        ∫ p in heightSpectralSquare, conj (periodizeTest ψ (momentumTorusPoint p)) *
          F (momentumTorusPoint p) := by
      refine setIntegral_congr_fun measurableSet_heightSpectralSquare fun p hp => ?_
      simp only [periodizeTest_momentumTorusPoint hψ0 hp, Complex.conj_ofReal]
    rw [h2, h, Complex.real_smul]

end

end TiltedIsing.Impl.Height


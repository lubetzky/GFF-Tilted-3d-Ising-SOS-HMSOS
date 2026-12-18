-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarModes
import all TiltedIsing.Impl.Reference.C3WardTestedLimit
import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairDensityOuter
import Mathlib.Tactic

/-! # Periodic Riemann sums for the smoothed ultraviolet scalar -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem wardUVGrid_finite (L : ℝ) (hL : 0 < L)
    (φ : (ℝ × ℝ) → ℂ) (hφ : HasCompactSupport φ) :
    ∃ S : Finset (ℤ × ℤ), ∀ q ∉ S, φ (packet7C3WardPeriodicMode L q) = 0 := by
  classical
  let F p := if p = (0 : ℝ × ℝ) then 0 else φ p
  have hF : HasCompactSupport F := by
    refine hφ.mono' ?_
    intro p hp
    apply subset_closure
    simp only [Function.mem_support, F] at hp ⊢
    by_contra hz
    exact hp (by simp [hz])
  obtain ⟨S, _, hS⟩ := squarePeriod_puncturedTest_finite L hL F hF (by simp [F])
  refine ⟨insert 0 S, fun q hq => ?_⟩
  have hq₀ : q ≠ 0 := fun h => hq (h ▸ Finset.mem_insert_self 0 S)
  have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
  have hp : packet7C3WardPeriodicMode L q ≠ 0 := by
    intro h
    have hz : (2 * Real.pi / L : ℝ) ≠ 0 := by positivity
    change (2 * Real.pi / L : ℝ) • ((q.1 : ℝ), (q.2 : ℝ)) = 0 at h
    have hh := (smul_eq_zero.mp h).resolve_left hz
    have h₁ : (q.1 : ℝ) = 0 := congrArg Prod.fst hh
    have h₂ : (q.2 : ℝ) = 0 := congrArg Prod.snd hh
    exact hq₀ (Prod.ext (Int.cast_eq_zero.mp h₁) (Int.cast_eq_zero.mp h₂))
  have h := hS q hqS
  rw [referenceLatticePeriodicMomentum_smul_one_eq hL.ne'] at h
  change F (packet7C3WardPeriodicMode L q) = 0 at h
  simpa only [F, ite_eq_right hp] using h

private theorem wardUVSquareRiemann_tendsto (F : (ℝ × ℝ) → ℂ)
    (hF : Continuous F) (hc : HasCompactSupport F) :
    Tendsto (fun L : Ici (1 : ℝ) =>
      ((L.val : ℂ)^2)⁻¹ * ∑' q, F (packet7C3WardPeriodicMode L.val q)) atTop
      (𝓝 (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, F p)) := by
  let E (p : ℝ × ℝ) := Real.exp (p.1 ^ 2 + p.2 ^ 2)
  have hE : Continuous E := by unfold E; fun_prop
  have hcE : HasCompactSupport (fun p => F p * (E p : ℂ)) := hc.mul_right
  have hnorm : Continuous (fun p => ‖F p * (E p : ℂ)‖) :=
    (hF.mul (Complex.continuous_ofReal.comp hE)).norm
  obtain ⟨C, hC⟩ := hcE.bddAbove_image hnorm.continuousOn
  have hbound (p : ℝ × ℝ) : ‖F p‖ ≤ max 0 C * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := by
    have h : ‖F p * (E p : ℂ)‖ ≤ max 0 C := by
      by_cases hp : p ∈ tsupport (fun p => F p * (E p : ℂ))
      · exact (hC ⟨p, hp, rfl⟩).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]
        exact le_max_left _ _
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le] at h
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr h
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hvol : ∀ A ∈ ({S} : Set _), referenceLatticeVolume A = 1 := by
    intro A hA
    rw [show A = S from hA]
    simp [S, referenceLatticeVolume]
  have ht : Tendsto (fun L : Ici (1 : ℝ) => L.val) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨⟨max c 1, le_max_right _ _⟩,
      fun L h => (le_max_left c 1).trans h⟩
  have h := referenceLatticePeriodicRiemannSum_tendsto_of_continuousAt_ne_zero
    (fun _ : Ici (1 : ℝ) => S) (fun L => L.val) {S} isCompact_singleton hvol
    (.of_forall fun _ => rfl) ht F (fun _ _ => hF.continuousAt) (le_max_left _ _)
    zero_lt_one (by simpa only [neg_one_mul] using hbound)
  refine h.congr fun L => ?_
  have hL : 0 < L.val := zero_lt_one.trans_le L.property
  dsimp only [S]
  rw [referenceLatticeVolume_smul_one_eq, Complex.ofReal_pow]
  simp_rw [referenceLatticePeriodicMomentum_smul_one_eq hL.ne']
  rfl

/-- The torus test as a function of the relative position in the
compact-width UV construction. -/
noncomputable def packet7C3WardUVPeriodicTest (s L : ℝ) (φ : (ℝ × ℝ) → ℂ)
    (y : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑' q, packet7C3WardUVFourierTest s φ (packet7C3WardPeriodicMode L q) y

/-- The limiting test in the same position units, with integration in
original momentum units. -/
noncomputable def packet7C3WardUVPlaneTest (s : ℝ) (φ : (ℝ × ℝ) → ℂ)
    (y : ℝ × ℝ) : ℂ :=
  ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, packet7C3WardUVFourierTest s φ p y

private theorem wardUVFourierTest_norm (s : ℝ) (φ : (ℝ × ℝ) → ℂ) (p y : ℝ × ℝ) :
    ‖packet7C3WardUVFourierTest s φ p y‖ = ‖φ p‖ * Real.exp ((p.1^2+p.2^2)/4) := by
  rw [packet7C3WardUVFourierTest, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  rw [show ‖Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ))‖ = 1 by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one]

private theorem wardUVPeriodicTest_norm_le (s L : ℝ) (hL : 0 < L) (φ : (ℝ × ℝ) → ℂ)
    (hc : HasCompactSupport φ) (y : ℝ × ℝ) :
    let E (p : ℝ × ℝ) : ℂ := (‖φ p‖ * Real.exp ((p.1^2+p.2^2)/4) : ℝ)
    ‖packet7C3WardUVPeriodicTest s L φ y‖ ≤
      ‖((L : ℂ)^2)⁻¹ * ∑' q, E (packet7C3WardPeriodicMode L q)‖ := by
  intro E
  let f (q : ℤ × ℤ) := packet7C3WardUVFourierTest s φ (packet7C3WardPeriodicMode L q) y
  obtain ⟨S,hS⟩ := wardUVGrid_finite L hL φ hc
  have hSf (q : ℤ × ℤ) (hq : q ∉ S) : f q = 0 := by
    simp only [f, packet7C3WardUVFourierTest, hS q hq, zero_mul]
  have hSE (q : ℤ × ℤ) (hq : q ∉ S) : E (packet7C3WardPeriodicMode L q) = 0 := by
    simp [E, hS q hq]
  change ‖((L : ℂ)^2)⁻¹ * ∑' q, f q‖ ≤ _
  rw [tsum_eq_sum hSf, tsum_eq_sum hSE, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hEq : ∑ q ∈ S, E (packet7C3WardPeriodicMode L q) = ((∑ q ∈ S, ‖f q‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun q _ => congrArg Complex.ofReal (wardUVFourierTest_norm s φ _ y).symm
  rw [hEq, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact norm_sum_le _ _

/-- At a fixed positive period, a compact Fourier test gives a bounded
test of the lifted smoothed measure for every relative position. -/
theorem packet7C3WardUVPeriodicTest_bounded (s L : ℝ) (hL : 0 < L)
    (φ : (ℝ × ℝ) → ℂ) (hc : HasCompactSupport φ) :
    ∃ D ≥ (0 : ℝ), ∀ y, ‖packet7C3WardUVPeriodicTest s L φ y‖ ≤ D :=
  ⟨_, norm_nonneg _, wardUVPeriodicTest_norm_le s L hL φ hc⟩

/-- Compact Fourier support bounds these Riemann tests uniformly in
relative position, and the tests converge pointwise on the plane. -/
theorem packet7C3WardUVPeriodicTest_tendsto (s : ℝ) (φ : (ℝ × ℝ) → ℂ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∀ L : Ici (1 : ℝ), Continuous (packet7C3WardUVPeriodicTest s L.val φ)) ∧
    (∀ y, Tendsto (fun L : Ici (1 : ℝ) => packet7C3WardUVPeriodicTest s L.val φ y) atTop
      (𝓝 (packet7C3WardUVPlaneTest s φ y))) ∧
    ∃ D ≥ (0 : ℝ), ∀ᶠ L : Ici (1 : ℝ) in atTop, ∀ y, ‖packet7C3WardUVPeriodicTest s L.val φ y‖ ≤ D := by
  have hcont (y : ℝ × ℝ) : Continuous (fun p => packet7C3WardUVFourierTest s φ p y) := by
    unfold packet7C3WardUVFourierTest
    fun_prop
  have hcompact (y : ℝ × ℝ) : HasCompactSupport (fun p => packet7C3WardUVFourierTest s φ p y) :=
    hc.mul_right.mul_right
  refine ⟨?_, fun y => wardUVSquareRiemann_tendsto _ (hcont y) (hcompact y), ?_⟩
  · intro L
    obtain ⟨S, hS⟩ := wardUVGrid_finite L.val (zero_lt_one.trans_le L.property) φ hc
    have hsum (y : ℝ × ℝ) : packet7C3WardUVPeriodicTest s L.val φ y =
        ((L.val : ℂ)^2)⁻¹ * ∑ q ∈ S, packet7C3WardUVFourierTest s φ (packet7C3WardPeriodicMode L.val q) y := by
      rw [packet7C3WardUVPeriodicTest, tsum_eq_sum (s := S)]
      intro q hq
      simp only [packet7C3WardUVFourierTest, hS q hq, zero_mul]
    rw [funext hsum]
    apply continuous_const.mul
    apply continuous_finsetSum _
    intro q _
    unfold packet7C3WardUVFourierTest
    fun_prop
  · let E (p : ℝ × ℝ) : ℂ := (‖φ p‖ * Real.exp ((p.1^2+p.2^2)/4) : ℝ)
    have hE : Continuous E := by unfold E; fun_prop
    have hcE : HasCompactSupport E := by
      refine hc.mono' ?_
      intro p hp
      apply subset_closure
      intro h
      apply hp
      simp [E, h]
    let C := (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, E p)
    have h := wardUVSquareRiemann_tendsto E hE hcE
    refine ⟨‖C‖+1, by positivity, ?_⟩
    have hBound := h.norm.eventually (gt_mem_nhds (show ‖C‖ < ‖C‖+1 by linarith))
    filter_upwards [hBound] with L hL y
    exact (wardUVPeriodicTest_norm_le s L.val (zero_lt_one.trans_le L.property) φ hc y).trans hL.le

/-- The Fourier test commutes with integration against a finite signed
smoothed UV measure. The finite support is set by the test, independent
of the coupling order and the upper cutoff. -/
theorem packet7C3WardUVPeriodicTest_integral (s L : ℝ) (hL : 0 < L)
    (φ : (ℝ × ℝ) → ℂ) (hc : HasCompactSupport φ)
    (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, packet7C3WardUVPeriodicTest s L φ y ∂[B; μ]) =
      ((L : ℂ)^2)⁻¹ * ∑' q, ∫ᵛ y, packet7C3WardUVFourierTest s φ (packet7C3WardPeriodicMode L q) y ∂[B; μ] := by
  intro B
  obtain ⟨S, hS⟩ := wardUVGrid_finite L hL φ hc
  let f q := packet7C3WardUVFourierTest s φ (packet7C3WardPeriodicMode L q)
  have hz (q : ℤ × ℤ) (hq : q ∉ S) (y : ℝ × ℝ) : f q y = 0 := by
    simp only [f, packet7C3WardUVFourierTest, hS q hq, zero_mul]
  have hi (q : ℤ × ℤ) : μ.Integrable (f q) := by
    have hcq : Continuous (f q) := by unfold f packet7C3WardUVFourierTest; fun_prop
    exact Integrable.of_bound hcq.aestronglyMeasurable _ (.of_forall fun y =>
      (wardUVFourierTest_norm s φ (packet7C3WardPeriodicMode L q) y).le)
  have hr (y : ℝ × ℝ) : packet7C3WardUVPeriodicTest s L φ y = ((L : ℂ)^2)⁻¹ * ∑ q ∈ S, f q y := by
    rw [packet7C3WardUVPeriodicTest, tsum_eq_sum (fun q hq => hz q hq y)]
  simp_rw [hr]
  rw [referenceTorus_vectorIntegral_const_mul, VectorMeasure.integral_finsetSum S (fun q _ => hi q)]
  congr 1
  symm
  apply tsum_eq_sum (s := S)
  intro q hq
  change (∫ᵛ y, f q y ∂[B; μ]) = 0
  rw [show f q = 0 from funext (hz q hq)]
  exact VectorMeasure.integral_zero

end TiltedIsing.Impl.Reference

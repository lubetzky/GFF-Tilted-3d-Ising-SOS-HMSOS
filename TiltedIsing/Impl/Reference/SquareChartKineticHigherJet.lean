-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartFirstTrimMasked
public import TiltedIsing.Impl.Reference.SquareChartKineticJet
public import TiltedIsing.Impl.Reference.SquareChartKineticWord
import all TiltedIsing.Impl.Reference.SquareChartKineticJet
import all TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import all TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Vanishing kinetic mesh of already irrelevant quadratic rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem corner_coordinate_abs_le (T : ℝ) (hT : 0 < T) (n : ℤ)
    (hn : n = 0 ∨ n = -1) : |2 * Real.pi / T * ((n : ℝ)+1/2)| = Real.pi / T := by
  rcases hn with rfl | rfl
  · rw [Int.cast_zero, abs_of_nonneg (by positivity)]
    ring
  · rw [show (2 * Real.pi / T * (((-1 : ℤ) : ℝ)+1/2)) = -(Real.pi / T) by push_cast; ring,
      abs_neg, abs_of_pos (div_pos Real.pi_pos hT)]

private theorem norm_corner_multiplier_le (T : ℝ) (hT : 0 < T)
    (n : ℤ × ℤ) (hn₁ : n.1 = 0 ∨ n.1 = -1) (hn₂ : n.2 = 0 ∨ n.2 = -1)
    (b : Bool) (vs : List (Fin 2)) :
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    ‖nativeOrdinaryJetMultiplier b (vs.map E) (adaptedMode T n)‖ ≤
      (Real.pi / T)^vs.length := by
  intro E
  induction vs with
  | nil => simp [nativeOrdinaryJetMultiplier]
  | cons v vs ih =>
    simp only [List.map_cons, List.length_cons, nativeOrdinaryJetMultiplier, List.prod_cons] at ih ⊢
    rw [norm_mul, pow_succ']
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := corner_coordinate_abs_le T hT n.1 hn₁
    have h₂ := corner_coordinate_abs_le T hT n.2 hn₂
    fin_cases v
    · cases b <;> simpa [E, momentumPairing, adaptedMode] using h₁.le
    · cases b <;> simpa [E, momentumPairing, adaptedMode] using h₂.le

private theorem norm_kineticHigherJet_pair_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2)) (hOrder : 0 < ordinaryJetOrder dirs)
    (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖(T : ℂ)^2 * nativeKineticTestTwo c L
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
        nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map ![(1,0),(0,1)]) (y i)))‖ ≤
      Q.sqrtDisc * (Real.pi / T)^(ordinaryJetOrder dirs - 1) := by
  intro c s T Q a
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  let A := Real.pi/T
  let d (i : Fin 2) := (dirs i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  let X := ExteriorAlgebra.ιMulti ℂ 2 (fun i => nativeOrdinaryOccurrenceJet c L T a (β i) (d i) (y i))
  let K (n : ℤ × ℤ) := (T : ℂ)^2 * nativeSourceProbe c L n 1 1 X
  let C := s * Q.sqrtDisc * A^(ordinaryJetOrder dirs)
  have hK (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ‖K n‖ ≤ C := by
    have hc := hMode n hn
    have hn' : (n.1 = 0 ∨ n.1 = -1) ∧ (n.2 = 0 ∨ n.2 = -1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp
    dsimp only [K, X]
    rw [nativeSquareSourceProbe_retainedPairJet_eq_mul c L T a n hc 1, ← mul_left_comm, kineticModes_area_pair D hL n hc β y]
    simp only [norm_mul]
    let M (i : Fin 2) := nativeOrdinaryJetMultiplier (β i).2 (d i) (adaptedMode T n)
    let F := if β 0 = (true,true) ∧ β 1 = (true,false) then
        twoPointFourierPhase (adaptedMode T n) (y 1 - y 0)
      else if β 0 = (true,false) ∧ β 1 = (true,true) then
        -twoPointFourierPhase (-adaptedMode T n) (y 1 - y 0)
      else 0
    have hF : ‖F‖ ≤ 1 := by
      unfold F
      split_ifs <;> simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    change ‖M 0‖ * ‖M 1‖ * (‖((s * Q.sqrtDisc : ℝ) : ℂ)‖ * ‖F‖) ≤ C
    have hM (i : Fin 2) : ‖M i‖ ≤ A^(dirs i).length :=
      norm_corner_multiplier_le T hT n hn'.1 hn'.2 (β i).2 (dirs i)
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.le Q.sqrtDisc_pos.le)]
    calc
      _ ≤ (A^(dirs 0).length * A^(dirs 1).length) * (s * Q.sqrtDisc) :=
        mul_le_mul (mul_le_mul (hM 0) (hM 1) (norm_nonneg _) (by positivity))
          (mul_le_of_le_one_right (by positivity [Q.sqrtDisc_pos]) hF)
          (mul_nonneg (mul_nonneg hs.le Q.sqrtDisc_pos.le) (norm_nonneg _))
          (by positivity [Q.sqrtDisc_pos])
      _ = C := by rw [← pow_add, mul_comm]; simp only [C, ordinaryJetOrder, Fin.sum_univ_two]
  have hLHS : (T : ℂ)^2 * nativeKineticTestTwo c L X =
      ((L : ℂ) / (4 * Real.pi)) * (K (0,0) - K (0,-1) + K (-1,0) - K (-1,-1)) := by
    simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, smul_eq_mul, K]
    ring
  change ‖(T : ℂ)^2 * nativeKineticTestTwo c L X‖ ≤ _
  rw [hLHS, norm_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h₀ := hK (0,0) (by simp)
  have h₁ := hK (0,-1) (by simp)
  have h₂ := hK (-1,0) (by simp)
  have h₃ := hK (-1,-1) (by simp)
  have hSum : ‖K (0,0) - K (0,-1) + K (-1,0) - K (-1,-1)‖ ≤ 4*C := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [h₀, h₁, h₂, h₃, norm_sub_le (K (0,0)) (K (0,-1))]
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  have hpow : ordinaryJetOrder dirs = (ordinaryJetOrder dirs - 1) + 1 := by omega
  unfold C A
  nth_rw 1 [hpow]
  rw [pow_succ]
  dsimp [T]
  field_simp

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

/-- A quadratic row with at least two derivatives has zero first Taylor jet.
Its actual masked kinetic test has an inverse-period bound in the same
pretrim mass, uniformly in derivative order once the mesh is fine enough. -/
theorem nativeSquareKineticPairedHigherJet_le_pretrim
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)] [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, (1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (hOrder : 2 ≤ ordinaryJetOrder dirs) (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a β dirs μ))‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T * r * ρ^2))) *
        ordinaryJetMass T κ ρ (r/2) r dirs μ := by
  intro c T Q a
  let B := ContinuousLinearMap.mul ℝ ℂ
  let s := r/2
  let A := Real.pi/T
  let n := ordinaryJetOrder dirs
  let C := Q.sqrtDisc * A^(n-1)
  let labels (i : Fin 2) := (dirs i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  let F (x : Quad) := nativeOrdinaryLabelledRetainedRead c L T a (nativeKineticTestTwo c L) β
    labels (x ∘ Sum.inl)
  have hT : 0 < T := Fact.out
  have hs : 0 < s := half_pos hr
  have hA : 0 ≤ A := div_nonneg Real.pi_pos.le hT.le
  have hC : 0 ≤ C := mul_nonneg Q.sqrtDisc_pos.le (pow_nonneg hA _)
  rw [nativeSquareKineticPairedJetWord_eq_pinned c L T j a hMode]
  change ‖(T : ℂ)^2 * (∫ᵛ x, F x ∂[B; μ])‖ₑ ≤ _
  obtain ⟨hm, K, hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
    c L T a (nativeKineticTestTwo c L) β labels
  have hF : μ.Integrable F := Integrable.of_bound
    (hm.comp (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin 2 ⊕ Fin 0))).aestronglyMeasurable
    K (ae_of_all _ fun x => hK (x ∘ Sum.inl))
  rw [← referenceUV_pair_const_mul μ F hF]
  have hRead (x : Quad) : ‖(T : ℂ)^2 * F x‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_kineticHigherJet_pair_le D hL
      (fun l hl => (hMode l hl).1) β dirs (by omega) (x ∘ Sum.inl))
  have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
    (μ := μ) (B := B) (f := fun x => (T : ℂ)^2 * F x) (ae_of_all _ hRead)
  simp only [B, ContinuousLinearMap.opENorm_mul, mul_one] at hInt
  have hWeight : μ.variation Set.univ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
    simpa only [lintegral_one] using lintegral_mono (μ := μ.variation)
      (fun x => referenceUV_torusSteinerWeight_one_le (r*T) κ hκ (r • x))
  have hPower : A^(n-1) ≤ (A/s)*s^(n-1) := by
    have hFine' : A/s ≤ 1 := (div_le_one hs).mpr hFine
    have he : 1 ≤ n-1 := by dsimp [n]; omega
    rw [show A^(n-1) = (A/s)^(n-1)*s^(n-1) by rw [← mul_pow, div_mul_cancel₀ _ hs.ne']]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (div_nonneg hA hs.le) hFine' he).trans_eq (pow_one _))
      (pow_nonneg hs.le _)
  refine (hInt.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hPower Q.sqrtDisc_pos.le)) hWeight)).trans_eq ?_
  have hCoef : ENNReal.ofReal (Q.sqrtDisc * (A/s*s^(n-1))) =
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T * r * ρ^2))) *
        ENNReal.ofReal (ρ^2*s*s^n/s^2) := by
    rw [← ENNReal.ofReal_mul (by positivity [Q.sqrtDisc_pos])]
    congr 1
    have hn : n = (n-1)+1 := by dsimp [n]; omega
    have hSn : s^n = s^(n-1)*s := by rw [← pow_succ, ← hn]
    rw [hSn]
    dsimp [A, s]
    field_simp
  change ENNReal.ofReal (Q.sqrtDisc * (A/s*s^(n-1))) * _ =
    ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T * r * ρ^2))) *
      (ENNReal.ofReal (ρ^2 * (Real.sqrt s)^2 * s^n / s^2) * _)
  rw [Real.sq_sqrt hs.le, hCoef, mul_assoc]
  rfl

/-- The kinetic tests of the higher-jet quadratic family are absolutely
summable and vanish with the mesh at fixed pretrim mass. -/
theorem nativeSquareKineticPairedHigherJetFamily_le_pretrim
    {I : Type*} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)] [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, (1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    (β : I → Fin 2 → Bool × Bool) (dirs : I → Fin 2 → List (Fin 2))
    (hOrder : ∀ i, 2 ≤ ordinaryJetOrder (dirs i)) (μ : I → VectorMeasure Quad ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let pre := nativeJetFamilyMass (fun _ : I => 2) T κ ρ (r/2) r dirs μ
    let test (i : I) := nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (μ i)))
    pre < ⊤ →
      Summable (fun i => ‖test i‖) ∧
      ‖∑' i, test i‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T * r * ρ^2))) * pre := by
  intro c T Q a pre test hpre
  let C := ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T * r * ρ^2)))
  have hSum : (∑' i, ‖test i‖ₑ) ≤ C * pre := by
    unfold pre nativeJetFamilyMass
    simp only [nativeJetMass_zeroSources]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i =>
      nativeSquareKineticPairedHigherJet_le_pretrim
        D hL j κ ρ r hr hκ hρ hFine hMode (β i) (dirs i) (hOrder i) (μ i)
  exact ⟨tsum_enorm_ne_top_iff_summable_norm.mp
      (hSum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpre)).ne,
    enorm_tsum_le_tsum_enorm.trans hSum⟩

end TiltedIsing.Impl.Reference.Packet7R1

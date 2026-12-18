-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContraction
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import TiltedIsing.Impl.Reference.FreeRun

/-! # Uniform degree and activity reserves for grouped plane contraction -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1

/-- A degree floor and a small incoming activity bound put the grouped
plane difference coefficient below the exponent used by the quartic
forcing bootstrap. Both reserves are independent of depth. -/
theorem stagedPlaneDifference_rate_le
    (Γ θ T : ℝ) (hΓ : 0 ≤ Γ) (hθ : 0 ≤ θ) (hT : 0 ≤ T) :
    ∃ ρ₀ ε : ℝ, 0 < ρ₀ ∧ 0 < ε ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ E : ℝ≥0∞, E ≤ ENNReal.ofReal ε →
        (51/100 : ℝ≥0∞) + ENNReal.ofReal (2560*Γ/ρ^2*T) +
          4480 * ENNReal.ofReal T * ENNReal.ofReal θ * E ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(3/4 : ℝ))) := by
  let A : ℝ := 256000*Γ*T
  let B : ℝ := 4480*T*θ
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hDen : 0 < 100*(1+B) := by positivity
  let ρ₀ := 1 + Real.sqrt A
  let ε := (100*(1+B))⁻¹
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hε : 0 < ε := inv_pos.mpr hDen
  refine ⟨ρ₀, ε, hρ₀, hε, ?_⟩
  intro ρ hρ E hE
  have hρpos := hρ₀.trans_le hρ
  have hSq : A ≤ ρ^2 := by
    rw [← Real.sq_sqrt hA]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg A)
    exact (le_add_of_nonneg_left zero_le_one).trans hρ
  have hUnary : 2560*Γ/ρ^2*T ≤ 1/100 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hρpos)]
    dsimp only [A] at hSq
    linarith
  have hConnected : B*ε ≤ 1/100 := by
    rw [show ε = 1 / (100*(1+B)) from (one_div _).symm, mul_one_div, div_le_iff₀ hDen]
    linarith
  have hHundred (n : ℝ) (hn : 0 ≤ n) :
      ENNReal.ofReal (n/100) = ENNReal.ofReal n / 100 := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hn, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (100 : ℝ)),
      ENNReal.ofReal_ofNat, div_eq_mul_inv]
  have hOne : ENNReal.ofReal (1/100 : ℝ) = (1/100 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_one] using hHundred 1 zero_le_one
  have hFirst : ENNReal.ofReal (2560*Γ/ρ^2*T) ≤ (1/100 : ℝ≥0∞) :=
    (ENNReal.ofReal_le_ofReal hUnary).trans_eq hOne
  have hSecond : 4480 * ENNReal.ofReal T * ENNReal.ofReal θ * E ≤ (1/100 : ℝ≥0∞) := by
    refine (mul_le_mul' le_rfl hE).trans ?_
    have h := ENNReal.ofReal_le_ofReal hConnected
    rw [ENNReal.ofReal_mul hB, show B = 4480*T*θ from rfl,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (4480 : ℝ)*T),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (4480 : ℝ)), ENNReal.ofReal_ofNat] at h
    exact h.trans_eq hOne
  have hσ : (53/100 : ℝ) ≤ (2 : ℝ) ^ (-(3/4 : ℝ)) := by
    have hP : ((53/100 : ℝ)^4) ≤ ((2 : ℝ) ^ (-(3/4 : ℝ)))^4 := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg, Real.rpow_natCast]
    exact le_of_not_gt fun h => (not_lt_of_ge hP)
      (pow_lt_pow_left₀ h (Real.rpow_nonneg (by norm_num) _) (by decide))
  calc
    _ ≤ (51/100 : ℝ≥0∞) + 1/100 + 1/100 :=
      add_le_add (add_le_add le_rfl hFirst) hSecond
    _ = ENNReal.ofReal (53/100 : ℝ) := by
      have h₅₁ : ENNReal.ofReal (51/100 : ℝ) = (51/100 : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_ofNat] using hHundred 51 (by norm_num)
      rw [← h₅₁, ← hOne, ← ENNReal.ofReal_add (by norm_num : 0 ≤ (51/100 : ℝ))
        (by norm_num : 0 ≤ (1/100 : ℝ)), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal hσ

/-- Below one incoming mass ceiling, two grouped recurrences with shared
relevant words and restored atoms have three-quarter decay in their
signed difference. The degree floor may be increased for other estimates. -/
theorem selectedStagedPlaneStep_differenceMass_contracts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ ρ₀ ε : ℝ, 0 < ρ₀ ∧ 0 < ε ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z ζ : ℂ)
        (ρ : ℝ) (x : ℝ≥0∞)
        (u v u' v' : ∀ p : SectorWord 0, VM p.1 0)
        (a : NativePositionLocalLabel 0 → ℂ),
        let D := packet7C3SelectedChart P i
        let mass (k : ℕ) := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
          (stagedScale k) (stagedScale k) (fun p => selectedPlaneDirections ∘ p.2.1)
        ‖z‖ ≤ 1/4 → ‖ζ⁻¹‖ ≤ 201/200 →
        ρ₀ ≤ ρ → x ≤ ENNReal.ofReal ε → mass j u ≤ x → mass j v ≤ x →
        (∀ p : SectorWord 0, ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
          u p = v p) →
        StagedOrdinaryGroupedPlaneStep D z ζ j (finiteWindowOrdinaryAsPlaneWords u) a u' →
        StagedOrdinaryGroupedPlaneStep D z ζ j (finiteWindowOrdinaryAsPlaneWords v) a v' →
        mass (j+1) (u'-v') ≤ ENNReal.ofReal ((2 : ℝ)^(-(3/4 : ℝ))) * mass j (u-v) := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,H⟩ := selectedStagedPlaneStep_differenceMass_le P
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hCap
  obtain ⟨ρ₀, ε₀, hρ₀, hε₀, hRate⟩ := stagedPlaneDifference_rate_le Γ θ
    (nativePositionPlaneTrimConstant κ) (zero_le_one.trans hΓ) hθ.le
    (nativePositionPlaneTrimConstant_nonneg κ)
  let ε : ℝ := min (ε₀/2) ((4*θ)⁻¹)
  have hε : 0 < ε := lt_min (half_pos hε₀) (by positivity)
  refine ⟨max ρ₀ (16*Real.sqrt Γ),ε,hρ₀.trans_le (le_max_left ..),hε,?_⟩
  intro i j z ζ ρ x u v u' v' a D full hz hDiv hρ hX hu hv hSame hU hV
  have hρpos := hρ₀.trans_le ((le_max_left ..).trans hρ)
  have hx : x < ⊤ := hX.trans_lt ENNReal.ofReal_lt_top
  let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have he : Function.Injective e := by
    rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
    have : n = m := congrArg Sigma.fst h
    subst m
    have : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
    subst q
    rfl
  let mass (p : SectorWord 0) := nativePositionPlaneLabelMass (m := 0) κ ρ (stagedScale j)
    (selectedPlaneDirections ∘ p.2.1)
  let E := ∑' p : SelectedScalarInputWord, max (mass (e p) (u (e p))) (mass (e p) (v (e p)))
  have hE : E ≤ 2*x := by
    calc
      E ≤ ∑' p : SectorWord 0, max (mass p (u p)) (mass p (v p)) :=
        ENNReal.tsum_comp_le_tsum_of_injective he (fun p => max (mass p (u p)) (mass p (v p)))
      _ ≤ ∑' p : SectorWord 0, (mass p (u p) + mass p (v p)) :=
        ENNReal.tsum_le_tsum fun p => max_le (le_self_add) (le_add_self)
      _ ≤ 2*x := by
        rw [ENNReal.tsum_add, two_mul]
        exact add_le_add hu hv
  have hTwo : 2*x ≤ ENNReal.ofReal (2*ε) := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl hX
  have hSmall : ENNReal.ofReal θ * E ≤ (1/2 : ℝ≥0∞) := by
    refine (mul_le_mul' le_rfl (hE.trans hTwo)).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    have hεθ := (le_div_iff₀ (by positivity : 0 < 4*θ)).mp
      (show ε ≤ 1/(4*θ) by rw [one_div]; exact min_le_right ..)
    have h := ENNReal.ofReal_le_ofReal (show θ*(2*ε) ≤ 1/2 by nlinarith only [hεθ])
    have hHalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat, one_div]
    exact h.trans_eq hHalf
  let Δ := ∑' p : SelectedScalarInputWord, mass (e p) ((u-v) (e p))
  have hΔ : Δ ≤ full j (u-v) :=
    ENNReal.tsum_comp_le_tsum_of_injective he (fun p => mass p ((u-v) p))
  have hFull : full j (u-v) ≤ 2*x := by
    have hSub := nativeJetPlaneFamilyMass_sub_le (fun p : SectorWord 0 => p.1) κ ρ
      (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1) u 0 v
    have hNeg : full j (-v) = full j v := by
      simp only [full, nativeJetPlaneFamilyMass, Pi.neg_apply, VectorMeasure.variation_neg]
    have hSub' : full j (u-v) ≤ full j u + full j v := by
      change full j (u-v) ≤ full j (u-0) + full j (0-v) at hSub
      simpa only [sub_zero, zero_sub, hNeg] using hSub
    exact hSub'.trans (by rw [two_mul]; exact add_le_add hu hv)
  have hFin (p : SelectedScalarInputWord) (y : ∀ p : SectorWord 0, VM p.1 0)
      (hy : full j y ≤ x) :
      (∫⁻ z, referencePlanar_steinerWeight κ (stagedScale j • z) ∂(y (e p)).variation) < ⊤ :=
    (ordinaryPlaneWordMass_activity_le κ ρ hρpos j y x hx hy).1 ⟨p.1.val,0,p.2,Fin.elim0⟩
  have hNative : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h, norm_zero]
    norm_num
  have hContract := H i 0 j z ζ hNative hz hDiv κ ρ hκ hCap ((le_max_right ..).trans hρ)
    (finiteWindowOrdinaryAsPlaneWords u) (finiteWindowOrdinaryAsPlaneWords v)
    (fun p => hFin p u hu) (fun p => hFin p v hv) (fun p => hSame (e p))
    ((hE.trans hTwo).trans_lt ENNReal.ofReal_lt_top)
    ((hΔ.trans (hFull.trans hTwo)).trans_lt ENNReal.ofReal_lt_top) hSmall a u' v' hU hV
  have hE₀ : E ≤ ENNReal.ofReal ε₀ :=
    (hE.trans hTwo).trans (ENNReal.ofReal_le_ofReal (by
      have h : ε ≤ ε₀/2 := min_le_left ..
      linarith))
  exact hContract.trans (mul_le_mul' (hRate ρ ((le_max_left ..).trans hρ) E hE₀) hΔ)

/-- In the positive-depth size induction, the carry and contracted
Taylor branches together spend at most the three-quarter fraction of
the incoming cap. The signed restored atoms use the remaining fraction. -/
theorem stagedPlaneSize_branchMass_le
    (Γ H T : ℝ) (hΓ : 0 ≤ Γ) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ ρ₀ ε : ℝ, 0 < ρ₀ ∧ 0 < ε ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ x : ℝ≥0∞, x ≤ ENNReal.ofReal ε →
        (51/100 : ℝ≥0∞) * x + ENNReal.ofReal T *
          (ENNReal.ofReal (16*Γ/ρ^2) * x + ENNReal.ofReal H * (2*x)^2) ≤
          ENNReal.ofReal ((2 : ℝ)^(-(3/4 : ℝ))) * x := by
  obtain ⟨ρ₀,ε,hρ₀,hε,Hrate⟩ := stagedPlaneDifference_rate_le Γ H T hΓ hH hT
  refine ⟨ρ₀,ε,hρ₀,hε,?_⟩
  intro ρ hρ x hx
  have hUnary : ENNReal.ofReal T * ENNReal.ofReal (16*Γ/ρ^2) ≤
      ENNReal.ofReal (2560*Γ/ρ^2*T) := by
    rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hΓ) (sq_nonneg ρ)) hT)
  have hQuad :
      ENNReal.ofReal T * (ENNReal.ofReal H * (2*x)^2) ≤
        (4480 * ENNReal.ofReal T * ENNReal.ofReal H * x) * x := by
    calc
      _ = (4 : ℝ≥0∞) * ENNReal.ofReal T * ENNReal.ofReal H * x * x := by
        rw [mul_pow, show (2 : ℝ≥0∞)^2 = 4 by norm_num, pow_two]
        ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (by norm_num) le_rfl) le_rfl)
        le_rfl) le_rfl
  calc
    _ ≤ ((51/100 : ℝ≥0∞) + ENNReal.ofReal (2560*Γ/ρ^2*T) +
        4480 * ENNReal.ofReal T * ENNReal.ofReal H * x) * x := by
      rw [mul_add, add_mul, add_mul, add_assoc, ← mul_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul' hUnary le_rfl) hQuad)
    _ ≤ _ := mul_le_mul' (Hrate ρ hρ x hx) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

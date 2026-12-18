-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
public import TiltedIsing.Impl.Reference.SelectedCenteredConnectedLimit
import TiltedIsing.Impl.Reference.SelectedCenteredScaledVacuum
import all TiltedIsing.Impl.Reference.SelectedCenteredScaledLimit
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import Mathlib.Tactic

/-! # The centered scalar estimate from the actual ordinary coefficient family -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private noncomputable def centeredReadoutMajorant (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => p
  | n+2 => p * (1/2)^n

private theorem centeredReadoutMajorant_nonneg {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    0 ≤ centeredReadoutMajorant p n := by
  cases n with
  | zero => exact le_rfl
  | succ n => cases n <;> simp only [centeredReadoutMajorant] <;> positivity

private theorem centeredReadoutMajorant_hasSum (p : ℝ) :
    HasSum (centeredReadoutMajorant p) (p*3) := by
  let b := centeredReadoutMajorant p
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)).mul_left p
  rw [show (1 - (1/2 : ℝ))⁻¹ = 2 by norm_num] at hg
  have h₂ : HasSum (fun n => b (n+2)) (p*2) := hg
  have h₁ : Summable (fun n => b (n+1)) := (summable_nat_add_iff 1).mp h₂.summable
  have hb : Summable b := (summable_nat_add_iff 1).mp h₁
  have he : (∑' n, b n) = p*3 := by
    calc
      _ = b 0 + ∑' n, b (n+1) := tsum_eq_zero_add' h₁
      _ = b 0 + (b 1 + ∑' n, b (n+2)) :=
        congrArg (b 0 + ·) (tsum_eq_zero_add' h₂.summable)
      _ = _ := by rw [h₂.tsum_eq]; change 0 + (p + p*2) = p*3; ring
  exact he ▸ hb.hasSum

private theorem selectedCenteredUV_eventually_ne_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight
        (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0 := by
  obtain ⟨d,C,κ,hd,hC,hκ,U,V,hlim,H⟩ := selectedCenteredZeroInput_signedBudget P 1 zero_lt_one
  refine ⟨d, hd, ?_⟩
  intro i g hg D
  let t := packet7InitialRadius D / 2
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop t⁻¹] with L hL hlarge
  have hSide : 1 ≤ t*L := by
    rw [← div_le_iff₀' ht, one_div]
    exact hlarge
  exact ((H i g hg).2 L hL hSide).2.1

/-- The same ordinary family can supply the connected majorants, signed
limits, and perturbed vacuum summability for the centered scalar estimate.
The ordinary engineering budget, low-mode reconstruction and ratio guards
are needed at the selected depths. Earlier vacuum guards follow from the UV
guard and the same family at selected depths, and are supplied at skipped depths.
The first moment is taken through the finite pencil, as in the proof of Proposition 5.31 [`prop:source-flow-bound`]. -/
theorem selectedCenteredReadoutOn_of_ordinaryInputSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (depths : Set ℕ)
    (hOrd : ∀ A : ℝ, 1 ≤ A → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        (∀ j ∈ depths, ‖nativeStepRatio D g j‖ ≤ 1/2 ∧ ‖nativeStepRatio D g (j+1)‖ ≤ 1/2) ∧
        ∀ j ∈ depths,
          (∀ᶠ L : ℝ in atTop, ∀ k < j, k ∉ depths → nativeReceivingVacuum D g L k ≠ 0) ∧
          let r := ((2 : ℝ)^j)⁻¹
          ∃ (I : Type) (f : I → ℕ) (_hf : ∀ l, Even (f l))
            (β : ∀ l, Fin (f l) → Bool × Bool)
            (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (_ : ∀ L l, IsFiniteMeasure (U L l).variation)
            (_ : ∀ l, IsFiniteMeasure (V l).variation)
            (E : I → ℝ≥0∞),
            (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
            (∑' l, E l) ≤ ENNReal.ofReal (C * ‖g‖) ∧
            (∀ᶠ L : ℝ in atTop,
              (∀ l, ENNReal.ofReal (A^(f l) * (r^(f l/2) / r^2)) *
                (U L l).variation Set.univ ≤ E l) ∧
              ∀ hT : 0 < t*L, letI : Fact (0 < t*L) := ⟨hT⟩
              ∃ J : Alg (irDim c L),
                nativeReceivingLowModeProjection c L j J =
                  nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) ∧
                let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
                (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
                (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)))) :
    SelectedCenteredReadoutOn P depths := by
  obtain ⟨Γ₁,κ₁,hΓ₁,hκ₁,H₁⟩ := selectedCenteredLog_one_le_of_scaledInputSeries P
  obtain ⟨Γ₂,B₂,κ₂,hΓ₂,hB₂,hκ₂,H₂⟩ := selectedCenteredLog_nonlinear_le_of_scaledInputSeries P
  obtain ⟨Γ₀,B₀,κ₀,hΓ₀,hB₀,hκ₀,H₀⟩ := selectedCenteredLog_vacuum_summable_of_scaledInputSeries P
  obtain ⟨A₃,κ₃,hA₃,hκ₃,H₃⟩ := selectedCenteredLog_arity_tendsto_of_scaledInputSeries P
  let A := max (max (1 + 4 * Real.sqrt Γ₁) (1 + 4 * Real.sqrt Γ₂))
    (max (4 * Real.sqrt Γ₀) A₃)
  have hA : 1 ≤ A := hA₃.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨d₀,C,hd₀,hC,hInput⟩ := hOrd A hA
  let κ := max (max κ₁ κ₂) (max κ₀ κ₃)
  let θ := max (B₀/Γ₀) (B₂/Γ₂)
  have hθ : 0 < θ := (div_pos hB₀ (zero_lt_one.trans_le hΓ₀)).trans_le (le_max_left _ _)
  obtain ⟨du, hdu, hUVGuard⟩ := selectedCenteredUV_eventually_ne_zero P
  let d := min (min d₀ du) ((2*θ*C)⁻¹)
  have hd : 0 < d := lt_min (lt_min hd₀ hdu) (by positivity)
  have hdOrd : d ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hdUV : d ≤ du := (min_le_left _ _).trans (min_le_right _ _)
  have hdiv {z : ℂ} (hz : ‖z‖ ≤ 1/2) : 1/2 ≤ ‖1 + z‖ := by
    have h := norm_sub_le (1 + z) z
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hs : 0 < s.val := s.property
  refine selectedCenteredReadoutOn_of_connected_limits P depths (κ := κ) hd
    (show 0 < 6*s.val*C by positivity)
    (hκ₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))) ?_ ?_
  · intro i j g hj hg
    obtain ⟨hIn, hOut⟩ := (hInput i g (hg.trans_le hdOrd)).1 j hj
    exact ⟨norm_pos_iff.mp ((by norm_num : 0 < (1/2 : ℝ)).trans_le (hdiv hIn)),
      norm_pos_iff.mp ((by norm_num : 0 < (1/2 : ℝ)).trans_le (hdiv hOut))⟩
  intro i w j g hj hg x hx D r R Lg q dif
  have hz k hk := ((hInput i g (hg.trans_le hdOrd)).1 k hk).1
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let t := c/2
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hpref : ‖nativeCarry D j g‖ * (t * Q.sqrtDisc) ≤ s.val := by
    have hc : t*Q.sqrtDisc = s.val/2 := by
      have h := congrArg (fun v => v.val/2) (P.chart i.1 i.2).1
      change D.shell.dStar.val = s.val/2 at h
      dsimp only [t, c]
      rw [packet7InitialRadius, h, ← packet7C3_discriminant_eq]
      change 2*(s.val/2)/Q.sqrtDisc/2 * Q.sqrtDisc = _
      field_simp [Q.sqrtDisc_pos.ne']
    have hcarr : ‖nativeCarry D j g‖ ≤ 2 := by
      have hh : 1/2 ≤ ‖nativeDivisor D g (j+1)‖ :=
        hdiv ((hInput i g (hg.trans_le hdOrd)).1 j hj).2
      have hhPos := lt_of_lt_of_le (by norm_num : 0 < (1/2 : ℝ)) hh
      rw [nativeCarry, norm_inv, inv_le_iff_one_le_mul₀ hhPos]
      linarith only [hh]
    rw [hc]
    have hh : 0 ≤ s.val / 2 := by positivity
    exact (mul_le_mul_of_nonneg_right hcarr hh).trans_eq (by ring)
  have hsmall (M : ℝ≥0∞) (hM : M ≤ ENNReal.ofReal (C * ‖g‖)) {θ' : ℝ} (hθ' : θ' ≤ θ) :
      ENNReal.ofReal θ' * M ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hg' : ‖g‖ < (2*θ*C)⁻¹ := hg.trans_le (min_le_right _ _)
    have hh := (lt_div_iff₀ (show 0 < 2*θ*C by positivity)).mp
      (show ‖g‖ < 1/(2*θ*C) by simpa only [one_div] using hg')
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ') hM).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    have hh' : θ * (C * ‖g‖) ≤ 1/2 := by nlinarith only [hh]
    exact (ENNReal.ofReal_le_ofReal hh').trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  have hInitial := hUVGuard i g (hg.trans_le hdUV)
  have hOutside := ((hInput i g (hg.trans_le hdOrd)).2 j hj).1
  have hPrev (j' : ℕ) (hLe : j' ≤ j) : ∀ᶠ L : ℝ in atTop, ∀ k < j', nativeReceivingVacuum D g L k ≠ 0 := by
    induction j' with
    | zero => exact Eventually.of_forall fun _ k hk => (Nat.not_lt_zero k hk).elim
    | succ k ih =>
      have hlt : k < j := Nat.lt_of_succ_le hLe
      have ih := ih hlt.le
      by_cases hmem : k ∈ depths
      · obtain ⟨I,f,hf,β,U,V,hU,hV,E,hUlim,hE,hData⟩ :=
          (hInput i g (hg.trans_le hdOrd)).2 k hmem |>.2
        letI inputFinite := hU
        filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_selectedProbe_in_lowShell D k,
          hInitial, ih, hData] with L hL hm hUV hIR H n hn
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact hIR n hlt
        letI periodPositive : Fact (0 < t*L) := ⟨mul_pos ht hL⟩
        obtain ⟨J,hMask,hCoord,hSum⟩ := H.2 Fact.out
        let Rk := ((2 : ℝ)^n)⁻¹
        let M := ∑' l, ENNReal.ofReal (A^(f l)) *
          (ENNReal.ofReal (Rk^(f l/2) / Rk^2) * (U L l).variation Set.univ)
        have hM : M ≤ ENNReal.ofReal (C * ‖g‖) := by
          dsimp only [M, Rk]
          simp_rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hA) _)]
          exact (ENNReal.tsum_le_tsum H.1).trans hE
        have hA₀ : 4 * Real.sqrt Γ₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
        have hV := (H₀ i g w hL n 0 0 (hz n hmem) hm (by simp) hUV hIR f hf β (U L)
          A hA₀ (hM.trans_lt ENNReal.ofReal_lt_top) (hsmall M hM (le_max_left _ _))
          J hMask hCoord hSum).2.2
        exact (congrArg scalarPart (nativeCenteredOrdinaryWeight_zero D g w L n 0)).symm.trans_ne hV
      · filter_upwards [ih, hOutside] with L hIR hL n hn
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt' | rfl
        · exact hIR n hlt'
        · exact hL n hlt hmem
  obtain ⟨I,f,hf,β,U,V,hU,hV,E,hUV,hE,hData⟩ :=
    ((hInput i g (hg.trans_le hdOrd)).2 j hj).2
  letI dataFinite := hU
  letI limitFinite := hV
  have hEFin := hE.trans_lt ENNReal.ofReal_lt_top
  have hKpos : 0 < (‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal := by
    have hx' : 0 < ‖x.1‖ + ‖x.2‖ := by
      by_contra! h
      exact hx (Prod.ext (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2]))
        (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2])))
    exact mul_pos hx' (ENNReal.toReal_pos
      (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1).trans_le
        (one_le_continuumSourceJetWeight (hκ₁.le.trans ((le_max_left _ _).trans (le_max_left _ _))) r x)))
      ENNReal.ofReal_ne_top)
  have hτsmall (τ : ℂ) (hτ : τ ∈ Metric.closedBall 0 R) {k : ℝ} (hk : k ≤ κ) :
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight k r x).toReal) ≤ 1 := by
    have h := Metric.mem_closedBall.mp hτ
    rw [dist_zero_right] at h
    change ‖τ‖ ≤ ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal)⁻¹ at h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (centeredScaleWeight_mono hk r x) (by positivity)) (norm_nonneg τ)).trans
      (by rwa [← one_div, le_div_iff₀ hKpos] at h)
  let p := s.val * C * ‖g‖ * r
  let b := centeredReadoutMajorant p
  have hb := centeredReadoutMajorant_nonneg (show 0 ≤ p by positivity)
  have hbs := (centeredReadoutMajorant_hasSum p).summable
  have hbSum := (centeredReadoutMajorant_hasSum p).tsum_eq
  refine ⟨fun n => 2 * b n,hbs.mul_left 2,?_,?_,?_⟩
  · rw [tsum_mul_left, hbSum]
    dsimp only [p]
    exact le_of_eq (by ring)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D,
      eventually_selectedProbe_in_lowShell D j, hInitial, hPrev j le_rfl, hData]
      with L hL hn hm hUVL hIR H
    obtain ⟨hEnv,hJ⟩ := H
    letI periodPositive : Fact (0 < t*L) := ⟨mul_pos ht hL⟩
    obtain ⟨J,hMask,hcoord,hsum⟩ := hJ Fact.out
    let M := ∑' l, ENNReal.ofReal (A^(f l) * (r^(f l/2) / r^2)) * (U L l).variation Set.univ
    have hM : M ≤ ENNReal.ofReal (C * ‖g‖) := (ENNReal.tsum_le_tsum hEnv).trans hE
    have hM₀ : (∑' l, ENNReal.ofReal (A^(f l)) *
        (ENNReal.ofReal (r^(f l/2) / r^2) * (U L l).variation Set.univ)) = M := by
      unfold M
      congr 1
      funext l
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hA) _)]
    have hP : ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc) * r) * M ≤
        ENNReal.ofReal p := by
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpref hr.le)) hM).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg s.property.le hr.le)]
      congr 1
      dsimp only [p]
      ring
    have hθ₂ := hsmall M hM (le_max_right _ _)
    have hscale : 2 * ENNReal.ofReal (B₂/Γ₂) * M^2 ≤ M := by
      calc
        _ = (2 * (ENNReal.ofReal (B₂/Γ₂) * M)) * M := by rw [pow_two]; ac_rfl
        _ ≤ 1 * M := by
          apply mul_le_mul' _ le_rfl
          calc
            _ ≤ (2 : ℝ≥0∞) * 2⁻¹ := mul_le_mul' le_rfl hθ₂
            _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        _ = _ := one_mul _
    have hq (τ : ℂ) (hτ : τ ∈ Metric.closedBall 0 R) (n : ℕ) : ‖q L τ n‖ ≤ b n := by
      have hτ₁ := hτsmall τ hτ ((le_max_left _ _).trans (le_max_left _ _))
      have hτ₂ := hτsmall τ hτ ((le_max_right _ _).trans (le_max_left _ _))
      have h₁ := H₁ i g w hL j x τ (hz j hj) hm hτ₁ hn f hf β (U L) A
        ((le_max_left _ _).trans (le_max_left _ _)) J hMask hcoord hsum
      have h₂ := (H₂ i g w hL j x τ (hz j hj) hm hτ₂ hn f hf β (U L) A
        ((le_max_right _ _).trans (le_max_left _ _)) hθ₂ J hMask hcoord hsum).1
      have he : ‖q L τ n‖ₑ ≤ ENNReal.ofReal (b n) := by
        cases n with
        | zero =>
          simp [b, centeredReadoutMajorant, q, Lg, nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
        | succ n =>
          cases n with
          | zero => exact h₁.trans hP
          | succ k =>
            refine (h₂ k).trans ((mul_le_mul' (mul_le_mul' le_rfl hscale) le_rfl).trans ?_)
            refine (mul_le_mul' hP le_rfl).trans_eq ?_
            change ENNReal.ofReal p * (2 : ℝ≥0∞)⁻¹ ^ k = ENNReal.ofReal (p * (1/2)^k)
            rw [ENNReal.ofReal_mul (show 0 ≤ p by positivity), ENNReal.ofReal_pow (by norm_num)]
            norm_num [ENNReal.ofReal_div_of_pos]
      exact (ENNReal.ofReal_le_ofReal_iff (hb n)).mp (by simpa only [ofReal_norm] using he)
    have hzero : (0 : ℂ) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self (inv_nonneg.mpr hKpos.le)
    refine ⟨hUVL,hIR,?_,fun τ hτ n => ?_⟩
    · intro τ hτ
      have hA₀ : 4 * Real.sqrt Γ₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
      have hVac := H₀ i g w hL j x τ (hz j hj) hm
        (hτsmall τ hτ ((le_max_left _ _).trans (le_max_right _ _))) hUVL hIR f hf β (U L) A hA₀
        (hM₀.symm ▸ hM.trans_lt ENNReal.ofReal_lt_top) (hM₀.symm ▸ hsmall M hM (le_max_left _ _))
        J hMask hcoord hsum
      exact ⟨hVac.2.1,hbs.of_nonneg_of_le (fun _ => norm_nonneg _) (hq τ hτ)⟩
    · exact (norm_sub_le _ _).trans ((add_le_add (hq τ (Metric.sphere_subset_closedBall hτ) n)
        (hq 0 hzero n)).trans_eq (by ring))
  · intro τ hτ n
    have hA' : A₃ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have getLimit (v : ℂ) (hv : v ∈ Metric.closedBall 0 R) :
        ∃ v₀ : ℂ, Tendsto (fun L => q L v n) atTop (𝓝 v₀) := by
      apply H₃ i g w j x v (hz j hj)
        (hτsmall v hv ((le_max_right _ _).trans (le_max_right _ _))) f hf β U V hUV E hEFin _ n
      filter_upwards [hData] with L H
      refine ⟨fun l => ?_,H.2⟩
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hA₃) hA' _) (by positivity))) le_rfl).trans (H.1 l)
    obtain ⟨v,hv⟩ := getLimit τ (Metric.sphere_subset_closedBall hτ)
    obtain ⟨v₀,hv₀⟩ := getLimit 0 (Metric.mem_closedBall_self (inv_nonneg.mpr hKpos.le))
    exact ⟨v-v₀,hv.sub hv₀⟩

/-- The ordinary series criterion when the estimates hold at every depth. -/
theorem selectedCenteredReadout_of_ordinaryInputSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (hOrd : ∀ A : ℝ, 1 ≤ A → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) ∧
        ∀ j : ℕ, let r := ((2 : ℝ)^j)⁻¹
          ∃ (I : Type) (f : I → ℕ) (_hf : ∀ l, Even (f l))
            (β : ∀ l, Fin (f l) → Bool × Bool)
            (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (_ : ∀ L l, IsFiniteMeasure (U L l).variation)
            (_ : ∀ l, IsFiniteMeasure (V l).variation)
            (E : I → ℝ≥0∞),
            (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
            (∑' l, E l) ≤ ENNReal.ofReal (C * ‖g‖) ∧
            (∀ᶠ L : ℝ in atTop,
              (∀ l, ENNReal.ofReal (A^(f l) * (r^(f l/2) / r^2)) *
                (U L l).variation Set.univ ≤ E l) ∧
              ∀ hT : 0 < t*L, letI : Fact (0 < t*L) := ⟨hT⟩
              ∃ J : Alg (irDim c L),
                nativeReceivingLowModeProjection c L j J =
                  nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) ∧
                let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
                (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
                (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)))) :
    SelectedCenteredReadoutTarget P := by
  suffices SelectedCenteredReadoutOn P Set.univ by
    obtain ⟨δ, C, k, hδ, hC, hk, H⟩ := this
    exact ⟨δ, C, k, hδ, hC, hk, fun i w j g => H i w j g (Set.mem_univ j)⟩
  apply selectedCenteredReadoutOn_of_ordinaryInputSeries P Set.univ
  intro A hA
  obtain ⟨d, C, hd, hC, H⟩ := hOrd A hA
  refine ⟨d, C, hd, hC, fun i g hg => ?_⟩
  obtain ⟨hz, hSeries⟩ := H i g hg
  exact ⟨fun j _ => ⟨hz j, hz (j+1)⟩, fun j _ =>
    ⟨Eventually.of_forall fun _ _ _ h => (h (Set.mem_univ _)).elim, hSeries j⟩⟩

end TiltedIsing.Impl.Reference.Packet7R1

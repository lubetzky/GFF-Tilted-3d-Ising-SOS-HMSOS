-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledJointTrackSeed
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinOrdinaryTrack
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingUniform
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Metric Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow TwoRun PlaneContract
open scoped ENNReal Topology

/-- At a fixed shell, the actual joint Ward UV seed contributes an
area-normalized scalar bounded at the quarter rate, uniformly in the
opposite transfers and in all sufficiently large periods. -/
theorem selectedWardSampledJointSeed_terminal_quarterRate
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ),
      g ∈ ball (0 : ℂ) d →
      let D := packet7C3SelectedChart P i
      ∃ B ≥ (0 : ℝ), ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
        let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
        ∀ n, ‖earlierJoinTerminalRead D g L j (A n j).2.1
          (sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (A n 0).2.2)‖ ≤
            B * decay (1/4)^j := by
  obtain ⟨δp, Θ, ρ, κp, hδp, hΘ, hρ, hκp, hTrack⟩ := selectedJointTrackPrice_of_ordinaryTrack P
  obtain ⟨δu, κu, _, B, hδu, hκu, _, hB, hWords⟩ :=
    selectedWardSampledJointWords_weightedMaskedRead_and_steinerLimit P ρ hρ
  obtain ⟨θv, Γv, rv, hθv, hΓv, hrv, hVacLog⟩ :=
    selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  let θ := max (2048*Θ) θv
  let Γ := max ((ρ / 20)^2) Γv
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  obtain ⟨ro, κ, ρo, e, _, hro, hκ, hκCap, _, hρΓ, he, heSmall, _, _, _, hRows⟩ :=
    ordinary.choose_spec.2 P (hs.trans (min_le_left ..)) θ Γ (min κu κp)
      (hθv.trans_le (le_max_right ..)) (hΓv.trans (le_max_right ..)) (lt_min hκu hκp)
  have hρo : ρ ≤ ρo := by
    have ht := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ Γv))
      (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
    rw [Real.sqrt_sq (by positivity : 0 ≤ ρ / 20)] at ht
    linarith only [ht]
  have hSmall : ENNReal.ofReal Θ * ENNReal.ofReal e ≤ ENNReal.ofReal (1/4096 : ℝ) := by
    rw [← ENNReal.ofReal_mul hΘ.le]
    have ht := (mul_le_mul_of_nonneg_right (le_max_left (2048*Θ) θv) he.le).trans heSmall
    exact ENNReal.ofReal_le_ofReal (by linarith only [ht])
  let d := min δu (min δp (min ro rv))
  refine ⟨d, lt_min hδu (lt_min hδp (lt_min hro hrv)), ?_⟩
  intro i w g hg D
  let c := packet7InitialRadius D
  let G := packet7C3Parameters D
  let C : ℂ := 2 * (((c/2 : ℝ) : ℂ) * G.sqrtDisc)⁻¹ ^ 2 * (G.Z : ℂ)⁻¹ ^ 2 *
    (packet7C3WardInitialDensity D g w)⁻¹ * (packet7C3WardInitialDensity D g w)⁻¹
  let M := ‖C‖ₑ * B
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top enorm_ne_top hB
  refine ⟨M.toReal/2, by positivity, ?_⟩
  intro j
  obtain ⟨U, _, _, hBudget, hRead⟩ := hWords i g (ball_subset_ball (min_le_left ..) hg) w w
  obtain ⟨hz, hVac, u, hu, _⟩ := hRows i
  have hDiscO : ball (0 : ℂ) d ⊆ ball 0 ro := ball_subset_ball (by dsimp [d]; simp)
  have hZ z (hz' : z ∈ ball (0 : ℂ) d) := hz z (hDiscO hz')
  have hV (k : ℕ) := (hVac k).mono fun _ h z hz' => h z (hDiscO hz')
  have hOrd : SelectedOrdinaryUniformReceivingRows D d κ ρo e u :=
    fun k => (hu k).mono fun _ h z hz' => h z (hDiscO hz')
  have hLog := hVacLog i d κ ρo e (by dsimp [d]; simp) hκ.le
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ..)) (by norm_num)).trans hρΓ)
    ((mul_le_mul_of_nonneg_right (le_max_right ..) he.le).trans heSmall) u hOrd hZ hV
  have hPrice := hTrack i g ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp))
    d κ κ ρo ρ e hg hκ.le le_rfl hρo (hκCap.trans (min_le_right ..)) le_rfl hSmall
    u hOrd (hZ g hg) (fun t => (hV t).mono fun _ ht => ht g hg)
    (fun t => (hLog t).mono fun _ ht => ht g hg) 0 j
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ c/2*L :=
    ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_id).eventually_ge_atTop 1
  filter_upwards [hRead, hSide, hPrice, eventually_gt_atTop (0 : ℝ), hV j] with L hReadL hTL hPriceL hL hVacL
  intro a A n
  let T := c/2*L
  let Q := nativeReceivingLowModeProjection c L 0
  let window : Window := ⟨D, L, hL, 0⟩
  let _ : Fact (0 < T) := ⟨zero_lt_one.trans_le hTL⟩
  have hM₀ := hBudget ⟨T,hTL⟩
  have hMκ :
      (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then ENNReal.ofReal (ρ^f) * ∑ β, ∫⁻ x,
        referenceUV_torusSteinerWeight T κ x ∂(U ⟨⟨f,hf⟩,β⟩ ⟨T,hTL⟩).variation else 0) ≤ B := by
    refine (ENNReal.tsum_le_tsum fun f => ?_).trans hM₀
    split_ifs
    · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ =>
        lintegral_mono fun _ => referenceTorus_torusSteinerWeight_mono T (hκCap.trans (min_le_left ..)) _)
    · exact le_rfl
  obtain ⟨words, hMass, hSeed⟩ :=
    wardJointTrackSeed_of_weightedMaskedRead window κ ρ hκ.le hρ C B hB
      (fun l => U l ⟨T,hTL⟩) (fun n => (A n 0).2.2) hMκ
      (fun n u => (hReadL hL hTL n).2.2 u)
  obtain ⟨hEven, hNeutral, hSigned⟩ := hSeed n
  have hq : (fun l : Fin 2 => if l = 0 then -(-n) else -n) = ![n,-n] := by
    funext l
    fin_cases l <;> simp
  have h := hPriceL hL (-n) words (Q (A n 0).2.2) (A n j).2.1 M (lt_top_iff_ne_top.mpr hM)
    (by simpa only [pow_zero, inv_one] using hMass) hEven hNeutral
    (fun v => by rw [hq]; exact hSigned v)
  have hRate : (9/16 : ℝ) ≤ decay (1/4) := by
    have hp : decay (1/4)^4 = (1/2 : ℝ) := by
      rw [decay_pow,
        show -(1/4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    by_contra! hh
    have ht := pow_lt_pow_left₀ hh (decay_pos _).le (by decide : (4 : ℕ) ≠ 0)
    rw [hp] at ht
    norm_num at ht
  rw [← wardJointSeed_terminal_eq_of_seedMask D g L j (A n 0).2.2 (A n j).2.1 (hVacL g hg)]
  have hPriceBound : ‖earlierJoinTerminalRead D g L j (A n j).2.1
      (sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (Q (A n 0).2.2))‖ ≤
      (M.toReal / 2) * (9/16 : ℝ)^j := by
    simpa only [Nat.zero_add] using h
  exact hPriceBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hRate j) (by positivity))

end TiltedIsing.Impl.Reference.Packet7R1

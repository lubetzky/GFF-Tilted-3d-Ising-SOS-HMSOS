-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroLog
public import TiltedIsing.Impl.Reference.SelectedCenteredZeroPairOne
public import TiltedIsing.Impl.Reference.SelectedCenteredZeroVacuum
import TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # The finite selected shell-zero centered pencil -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredScaleOneWeight_mono {k k' : ℝ} (h : k ≤ k')
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (continuumSourceJetWeight k 1 x).toReal ≤ (continuumSourceJetWeight k' 1 x).toReal := by
  classical
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  let X := Finset.univ.image (fun i : Fin 2 ⊕ Fin 1 =>
    (1 : ℝ) • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => 0) i)
  change ENNReal.ofReal (referenceUV_steinerWeight k X) ≤ ENNReal.ofReal (referenceUV_steinerWeight k' X)
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerWeight
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (referenceUV_steinerLength_nonneg X (Finset.univ_nonempty.image _))

/-- The actual normalized shell-zero pair on the finite centered
pencil has one common displacement-scaled disc. Its vacuum is
nonzero and the change of its signed readout is bounded before any
passage to the plane. The outgoing field divisor remains explicit. -/
theorem selectedCenteredZeroPencil_finite
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A κ : ℝ, 0 < d ∧ 0 < A ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
        ‖g‖ < d → ∀ {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        1 ≤ t*L → ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        scalarPart (nativeCenteredOrdinaryWeight D g w L 0 x τ) ≠ 0 ∧
        ‖nativeCenteredOrdinaryReadout D g w L 0 x τ -
          nativeCenteredOrdinaryReadout D g w L 0 x 0‖ₑ ≤
          ENNReal.ofReal (A * ‖nativeCarry D 0 g‖ *
            (t*(packet7C3Parameters D).sqrtDisc) * ‖g‖) := by
  obtain ⟨dv, Cv, κv, hdv, hCv, hκv, Hv⟩ := selectedCenteredZeroLog_vacuum_summable P
  obtain ⟨d₁, C₁, κ₁, hd₁, hC₁, hκ₁, H₁⟩ := selectedCenteredZeroLog_one_bound P
  obtain ⟨d₂, C₂, κ₂, hd₂, hC₂, hκ₂, H₂⟩ := selectedCenteredZeroLog_nonlinear_bound P
  obtain ⟨du, Cu, ku, hdu, hCu, hku, U, Uplane, hPlane, Hu⟩ :=
    selectedCenteredZeroInput_signedBudget P 1 zero_lt_one
  let d := min (min dv d₁) (min d₂ (min du 1))
  let κ := max κv (max κ₁ κ₂)
  let A := 2*C₁ + 4*C₂
  refine ⟨d, A, κ, lt_min (lt_min hdv hd₁) (lt_min hd₂ (lt_min hdu zero_lt_one)),
    by positivity, hκv.trans_le (le_max_left _ _), ?_⟩
  intro i g w hg L hL x τ D c t hSide hn hτ
  have hdvl : ‖g‖ < dv := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd₁l : ‖g‖ < d₁ := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hd₂l : ‖g‖ < d₂ := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdul : ‖g‖ < du := hg.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hg₁ : ‖g‖ ≤ 1 := hg.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hmono {k : ℝ} (hk : k ≤ κ) :
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight k 1 x).toReal) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (centeredScaleOneWeight_mono hk x)
      (by positivity)) (norm_nonneg _)).trans hτ
  have hτv := hmono (le_max_left κv (max κ₁ κ₂))
  have hτ₁ := hmono ((le_max_left κ₁ κ₂).trans (le_max_right κv (max κ₁ κ₂)))
  have hτ₂ := hmono ((le_max_right κ₁ κ₂).trans (le_max_right κv (max κ₁ κ₂)))
  have hp : ‖adaptedMode L (0,0)‖ ≤ c :=
    (norm_le_planeNorm _).trans ((Finset.mem_filter.mp hn).2.le)
  obtain ⟨_, hVacτ, hV⟩ := Hv i g w hdvl hL x τ hSide hn hτv
  refine ⟨hV, ?_⟩
  by_cases hdiv : nativeDivisor D g 1 = 0
  · simp [nativeCenteredOrdinaryReadout, nativeOutgoingProbe, hdiv]
  let q (τ : ℂ) (n : ℕ) := nativeOutgoingProbe D g w L 1 (nativeCenteredLogCoefficient D g w L 0 x τ n)
  let E := ‖nativeCarry D 0 g‖ * (t*(packet7C3Parameters D).sqrtDisc)
  let B₁ := ENNReal.ofReal (E * (C₁ * ‖g‖))
  let B₂ := ENNReal.ofReal (C₂ * ‖nativeCarry D 0 g‖ * (t*(packet7C3Parameters D).sqrtDisc) * ‖g‖^2)
  have hq₁ (τ : ℂ) : (‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ₁ 1 x).toReal) ≤ 1) →
      ‖q τ 1‖ₑ ≤ B₁ := fun h =>
    H₁ i g w hd₁l hL x τ hSide hn h
  have hq₂ (τ : ℂ) : (‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ₂ 1 x).toReal) ≤ 1) →
      ∀ n : ℕ, ‖q τ (n+2)‖ₑ ≤ B₂ * (2 : ℝ≥0∞)⁻¹ ^ n := fun h n =>
    H₂ i g w hd₂l hL x τ hSide hp h hn n
  have hs (τ : ℂ) (ht : ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ₂ 1 x).toReal) ≤ 1) :
      Summable (fun n => ‖q τ n‖) := by
    apply (summable_nat_add_iff 2).mp
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have h := ENNReal.tsum_le_tsum (hq₂ τ ht)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two] at h
    exact (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))).ne
  have hsτ := hs τ hτ₂
  have hs₀ := hs 0 (by simp)
  have hUV := ((Hu i g hdul).2 L hL hSide).2.1
  have hEqτ := (nativeCenteredOrdinaryReadout_of_connected_summable D g w hL 0 hn hdiv hUV
    (by simp) x τ hVacτ hsτ).2
  have hVac₀ := (Hv i g w hdvl hL x 0 hSide hn (by simp)).2.1
  have hEq₀ := (nativeCenteredOrdinaryReadout_of_connected_summable D g w hL 0 hn hdiv hUV
    (by simp) x 0 hVac₀ hs₀).2
  have hqz (τ : ℂ) : q τ 0 = 0 := by
    simp [q, nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  rw [hEqτ, hEq₀, ← hsτ.of_norm.tsum_sub hs₀.of_norm]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable,
    hqz τ, hqz 0, sub_self, enorm_zero, zero_add]
  have hb₁ := enorm_sub_le.trans (add_le_add (hq₁ τ hτ₁) (hq₁ 0 (by simp)))
  have hb₂ (n : ℕ) : ‖q τ (n+2)-q 0 (n+2)‖ₑ ≤
      (B₂ + B₂) * (2 : ℝ≥0∞)⁻¹ ^ n :=
    (enorm_sub_le.trans (add_le_add (hq₂ τ hτ₂ n) (hq₂ 0 (by simp) n))).trans_eq (add_mul _ _ _).symm
  refine (add_le_add hb₁ (ENNReal.tsum_le_tsum hb₂)).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, add_mul]
  let r := ‖g‖
  have hr : 0 ≤ r := norm_nonneg _
  have hE : 0 ≤ E := by
    have ht : 0 < t := (packet7C3_selectedTopCarrier D).1
    exact mul_nonneg (norm_nonneg _) (mul_nonneg ht.le (packet7C3Parameters D).sqrtDisc_pos.le)
  have hBr (x : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal x * 2 = ENNReal.ofReal (x*2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hx]
  have hB₂ : B₂ = ENNReal.ofReal (E * C₂ * r^2) := by
    unfold B₂ E r
    congr 1
    ring
  rw [hB₂, hBr _ (by positivity)]
  simp only [B₁]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hr₂ : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left hg₁ hr]
  have hle := mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ E*C₂ by positivity)
  change _ ≤ A * ‖nativeCarry D 0 g‖ * (t*(packet7C3Parameters D).sqrtDisc) * r
  rw [show A * ‖nativeCarry D 0 g‖ * (t*(packet7C3Parameters D).sqrtDisc) * r = A*E*r by unfold E; ring]
  dsimp only [A]
  ring_nf at hle ⊢
  linarith only [hle]

end TiltedIsing.Impl.Reference.Packet7R1

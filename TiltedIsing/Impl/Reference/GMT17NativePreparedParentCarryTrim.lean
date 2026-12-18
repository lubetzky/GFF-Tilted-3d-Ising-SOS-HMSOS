-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryMemory
public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerTransport
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelLowFormAbsoluteAlgebra
import TiltedIsing.Impl.RG.JetKernelOriginReadoutBound
import Mathlib.Tactic

/-! # Trimming the localized quartic mark at its receiving shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native GMT17Printed TiltedIsing.Impl.RG
open scoped ENNReal

private theorem carryKernel_quadratic_zero (d : ℝ) (w : ℂ) :
    (preparedParentCarryKernel d w).value 2 = 0 := by
  funext a x
  apply JetKernel.ofRelative_support_pred _ _ (fun {n} _ => n ≠ 2) (by intros; rfl) ?_
    2 a x (by simp)
  intro n a x hn
  have he : n = 1 := by omega
  subst n
  rfl

private theorem trim_quadratic_zero_of_value_zero {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (h : K.value 2 = 0) (D : InfraredShellData) (l : ℕ) :
    (@JetKernel.trim chartCellSampler _ K D l).value 2 = 0 := by
  letI sampler : JetSamplingKernel := chartCellSampler
  funext a x
  have hz : (JetKernel.ofRelative p (K.trimRelativeCoefficients D l)).value 2 a x = 0 := by
    apply JetKernel.ofRelative_support_pred _ _ (fun {n} _ => n ≠ 2) (by intros; rfl) ?_
      2 a x (by simp)
    intro n b y hn
    have he : n = 1 := by omega
    subst n
    simp [JetKernel.trimRelativeCoefficients, JetKernel.quadraticTrimCoefficient, h]
  change K.retainIrrelevant.value 2 a x + _ = 0
  rw [hz]
  simp [JetKernel.retainIrrelevant, h]

/-- The native trim puts the localized carry into the irrelevant
carrier. On the active tests its value is preserved, since the
ordered quartic at zero momentum vanishes. The trim spends only a
fixed norm constant at the same receiving scale. -/
theorem preparedParentCarryKernel_trim_at_receiver :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 0 < b → ∀ (w : ℂ),
        let d := chartCellSamplingRadius D l
        let s := infraredScale D l
        let K := preparedParentCarryKernel d w
        let T := @JetKernel.trim chartCellSampler _ K D l
        T.IsIrrelevant ∧ T.normAt κ b s ≤ ENNReal.ofReal (C * b ^ 4 * ‖w‖ * radius l) ∧
          ∀ {R : ℝ}, R ≤ d → T.LowEquivalent R K := by
  obtain ⟨C₀, κ₀, hC₀, hκ₀, hCarry⟩ := preparedParentCarryKernel_receiving_bound
  obtain ⟨cap, hcap, hTrim⟩ := chartCellSampler_trim_normAt_le
  have hS : 0 < Real.sqrt 2 := by positivity
  let κ := min cap (κ₀ / Real.sqrt 2)
  have hκ : 0 < κ := lt_min hcap (div_pos hκ₀ hS)
  have hκ₀' : Real.sqrt 2 * κ ≤ κ₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hS).mp (min_le_right _ _)
  obtain ⟨C₁, hC₁, hbnd⟩ := hTrim κ hκ (min_le_left _ _)
  refine ⟨κ, C₁ * C₀, hκ, mul_pos hC₁ hC₀, ?_⟩
  intro D l hl b hb w d s K T
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hr : 0 < radius l := by unfold radius; positivity
  have hK := (JetKernel.normAt_le_of_spatialWeight_le K (ρ := b) hs.le hκ₀').trans
    (hCarry D l l hl le_rfl b w)
  rw [div_self hr.ne', mul_one] at hK
  have hfinite : K.FiniteAt (Real.sqrt 2 * κ) b s := hK.trans_lt ENNReal.ofReal_lt_top
  refine ⟨@JetKernel.trim_isIrrelevant chartCellSampler _ K D l, ?_, ?_⟩
  · have hT := hbnd D (l - 1) b chartCellFermi K
    simp only [Nat.sub_add_cancel hl] at hT
    refine hT.trans ((mul_le_mul' le_rfl hK).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hC₁.le]
    congr 1
    ring
  · intro R hR n φ hφ
    by_cases hq : n = 0
    · subst n
      have hk : K.value 2 = 0 := carryKernel_quadratic_zero d w
      have ht : T.value 2 = 0 := trim_quadratic_zero_of_value_zero K hk D l
      simp [JetKernel.lowForm, hk, ht]
    by_cases hq' : n = 2
    swap
    · have ht (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Position) :
          T.value (n + 2) a x = K.value (n + 2) a x :=
        @JetKernel.trim_value_of_degree_ne chartCellSampler _ K D l (n + 2)
          (by omega) (by omega) a x
      simp only [JetKernel.lowForm, ht]
    subst n
    have hread : (K.localReadout s).quartic = 0 := by
      change (preparedParentCarryKernel d w).symbol 3 id 0 = 0
      have hd := chartCellSamplingRadius_pos D l
      have hq : momentumNorm (0 : GMT17Printed.Momentum) ≤ d := by
        simpa [momentumNorm] using hd.le
      rw [preparedParentCarryKernel_symbol d hd (chartCellSampler_valid D l) w 0 hq hq]
      simp [preparedParentCarryTransport, preparedParentCarryPhase, chartCellMomentum]
    have hκ' : 0 < Real.sqrt 2 * κ := mul_pos hS hκ
    have hRπ : R ≤ Real.pi :=
      hR.trans (by dsimp only [d]; linarith [chartCellSamplingRadius_lt D l, Real.pi_pos])
    have h := @JetKernel.FiniteAt.trim_quartic_lowForm_subtraction chartCellSampler _ K
      _ b s R hfinite hκ' hb hs D l (chartCellSampler_valid D l) hR hRπ φ hφ
    let L := JetKernel.localize chartCellFermi s (K.localReadout s)
    have hL : L.FiniteAt (Real.sqrt 2 * κ) b s :=
      JetKernel.localize_finiteAt _ _ _ _ _
    change T.lowForm 2 φ = (K.add (L.smul (-1))).lowForm 2 φ at h
    rw [hfinite.lowForm_add (hL.smul (-1)) hκ'.le hb hs 2 φ hφ,
      JetKernel.lowForm_smul, show L.lowForm 2 φ = _ from JetKernel.localize_lowForm_quartic _ _ _ _,
      hread] at h
    have hz : jetLocalQuartic chartCellFermi 0 = JetKernel.zero chartCellFermi := by
      apply JetKernel.ext_value
      funext n a x
      simp [jetLocalQuartic, JetKernel.onsite, JetKernel.zero]
    simpa [hz, JetKernel.lowForm, JetKernel.zero] using h

/-- For an inherited raw family in cell units, charge the signed
subtraction of its own collapsed quartic to that family's raw mass.
The factor two converts the cell coefficient to the native weight
of the sampled mark. -/
theorem preparedParentInheritedCollapsedCarryMass_of_rawMass :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 0 < b →
      ∀ {I : Type} (K : I → JetKernel chartCellFermi),
        let s := infraredScale D l
        (∑' i, (K i).normAt κ b s) < ⊤ →
        let T := fun i =>
          @JetKernel.trim chartCellSampler _ (preparedParentCarryKernel (chartCellSamplingRadius D l)
            (-(2 * ((K i).localReadout s).quartic))) D l
        (∑' i, (T i).normAt κ b s) ≤ ENNReal.ofReal (C * radius l) *
          (∑' i, (K i).normAt κ b s) := by
  obtain ⟨κ, C, hκ, hC, hTrim⟩ := preparedParentCarryKernel_trim_at_receiver
  refine ⟨κ, 48 * C, hκ, by positivity, ?_⟩
  intro D l hl b hb I K s hK T
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hr : 0 ≤ radius l := by unfold radius; positivity
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let c := ((K i).localReadout s).quartic
  have hfin : (K i).FiniteAt κ b s := (ENNReal.le_tsum i).trans_lt hK
  have hcoef := hfin.localReadout_quartic_bound hκ.le hb hs
  have hMark := (hTrim D l hl b hb (-(2 * c))).2.1
  rw [norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hMark
  refine hMark.trans ?_
  have he := ENNReal.ofReal_toReal hfin.ne
  rw [← he, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 48 * C * radius l)]
  apply ENNReal.ofReal_le_ofReal
  calc
    C * b ^ 4 * (2 * ‖c‖) * radius l = (2 * C * radius l) * (b ^ 4 * ‖c‖) := by ring
    _ ≤ (2 * C * radius l) * (24 * ((K i).normAt κ b s).toReal) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17NativeShell

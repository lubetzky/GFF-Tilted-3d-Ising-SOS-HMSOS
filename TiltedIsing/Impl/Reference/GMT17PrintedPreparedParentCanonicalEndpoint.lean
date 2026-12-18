-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCanonicalForest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCanonicalMass
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
import Mathlib.Tactic

/-! # The canonical endpoint on actual small prescribed prefixes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private noncomputable def enlargeTreeShellControl {p : Fin 2 → Momentum}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C₁ CΓ : ℝ}
    (P : JetKernelTreeShellControl g κ s c₁ cΓ) (h₁ : c₁ ≤ C₁) (hΓ : cΓ ≤ CΓ) :
    JetKernelTreeShellControl g κ s C₁ CΓ where
  gramSpace := P.gramSpace
  normedGroup := P.normedGroup
  innerSpace := P.innerSpace
  left := P.left
  right := P.right
  kappa_nonneg := P.kappa_nonneg
  scale_pos := P.scale_pos
  line_pos := P.line_pos.trans_le h₁
  gram_pos := P.gram_pos.trans_le hΓ
  gram := P.gram
  left_bound l := (P.left_bound l).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΓ P.scale_pos.le)) (pow_nonneg P.scale_pos.le _))
  right_bound l := (P.right_bound l).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΓ P.scale_pos.le)) (pow_nonneg P.scale_pos.le _))
  line_summable := P.line_summable
  line_bound l m := (P.line_bound l m).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (pow_nonneg P.scale_pos.le _))
      P.scale_pos.le)

private noncomputable def enlargeSineBranchShellControl {p : Fin 2 → Momentum}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C₁ CΓ M : ℝ}
    (P : SineBranchShellControl g κ s c₁ cΓ M) (h₁ : c₁ ≤ C₁) (hΓ : cΓ ≤ CΓ) :
    SineBranchShellControl g κ s C₁ CΓ M where
  shell := enlargeTreeShellControl P.shell h₁ hΓ
  radius := P.radius
  radius_nonneg := P.radius_nonneg
  radius_le := P.radius_le
  displacement := P.displacement
  lines l m a b := by
    obtain ⟨hs, h⟩ := P.lines l m a b
    refine ⟨hs, h.trans ?_⟩
    have hs₀ := P.shell.scale_pos.le
    have ha : 0 ≤ a.elim 1 (fun _ => P.radius) := by cases a <;> simp [P.radius_nonneg]
    have hb : 0 ≤ b.elim 1 (fun _ => P.radius) := by cases b <;> simp [P.radius_nonneg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h₁ hs₀) (by positivity)) (by positivity)

private theorem testedRoot_hasSum_of_mass_and_coefficients {I : Type} {p : Fin 2 → Momentum}
    (K : I → JetKernel p) (B : JetKernel p) {κ b s R : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hm : (∑' i, (K i).normAt κ b s) < ⊤)
    (he : ∀ n a x, HasSum (fun i => (K i).value n a x) (B.value n a x))
    (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    Summable (fun i => ‖(K i).lowForm n φ‖) ∧
      HasSum (fun i => (K i).lowForm n φ) (B.lowForm n φ) := by
  have hnorm := GMT17NativeShell.lowForm_sectorMass_bound K hκ hb hs hm n φ hφ
  have hB : JetKernel.tsum K = B := by
    apply JetKernel.ext_value
    funext n a x
    exact (he n a x).tsum_eq
  refine ⟨hnorm, ?_⟩
  rw [← hB, JetKernel.lowForm_tsum_of_norms _ hκ hb hs hm n φ hφ]
  exact hnorm.of_norm.hasSum

/-- Uniform positive-depth canonical endpoint on the common packets.
The bare activity interval and the prescribed-input threshold are
chosen before the prefix. Both the top line and the inner lines are
the actual calibrated checkerboard multipliers. -/
theorem chartCellPositiveRoot_hasSum_commonTest (D : InfraredShellData) :
    let A := chartTwoStartUnitCandidate D
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧
      ∀ a : ℝ, |a| < R → ∀ (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ), (h 0).2 = 0 →
      (∀ j ≤ J, 1 ≤ j →
        (∀ ω, ‖(h j).1.1 ω‖ ≤ η) ∧ (∀ ω k, ‖(h j).1.2.1 ω k‖ ≤ η) ∧
        ‖(h j).1.2.2‖ ≤ η ∧ ‖(h j).2‖ ≤ η) →
      ∀ j < J, ∀ n : ℕ, ∀ q : Probe (j + 2) (n + 2),
        let V : JetKernel A.p := chartCellBare a
        let O := A.rootOut V h (j + 1)
        let B := A.step (j := j + 1) (fun i => h i.val) (A.prescribed V h (j + 1))
        let φ := preparedParentCellProbe D q
        Summable (fun i => ‖(O.term i).lowForm n φ‖) ∧
          HasSum (fun i => (O.term i).lowForm n φ) (B.lowForm n φ) := by
  intro A
  obtain ⟨c₁, cΓ, κin, hc₁, hcΓ, hκin, hInner⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨κtop, t₁, tΓ, hκtop, ht₁, htΓ, hTop⟩ := chartTwoStartUnit_productTopShellControl D
  let C₁ := max c₁ t₁
  let CΓ := max cΓ tΓ
  let cap := min κin (κtop / Real.sqrt 2)
  have hcap : 0 < cap := lt_min hκin (div_pos hκtop (by positivity))
  have hC₁ : 0 < C₁ := hc₁.trans_le (le_max_left _ _)
  have hCΓ : 0 < CΓ := hcΓ.trans_le (le_max_left _ _)
  let M := chartInnerLineRadius D
  have hM : 1 ≤ M := le_max_left _ _
  have hc : A.loc = .sine := rfl
  obtain ⟨κ₁, b₁, E₁, C, hk₁, hb₁, hE₁, hC, hExact⟩ :=
    A.sineItem3At_of_trim_bound_with_rate_cap hc cap hcap (chartCellSineRem_first_normAt_le D)
      (chartCellSampler_valid D) C₁ CΓ M hC₁ hCΓ hM
  obtain ⟨κ₂, b₂, E₂, hk₂, hb₂, hE₂, hE₂96, hMass⟩ :=
    A.sineRootOut_positiveMass_of_trim_bound hc cap hcap (chartCellSineRem_first_normAt_le D)
      (chartCellSampler_valid D) C₁ CΓ M hC₁ hCΓ hM
  let η := min E₁ E₂
  have hη : 0 < η := lt_min hE₁ hE₂
  have h96 : η ≤ 1 / 96 := (min_le_right _ _).trans hE₂96
  let ε : ConditionalRGDegreeParameter := ⟨η, hη, h96.trans_lt (by norm_num)⟩
  obtain ⟨R₁, B₁, hR₁, _, hBare₁⟩ := chartPhysicalBare_admitted ε D.dStar κ₁.val κ₁.property
  obtain ⟨R₂, B₂, hR₂, _, hBare₂⟩ := chartPhysicalBare_admitted ε D.dStar κ₂.val κ₂.property
  refine ⟨min R₁ R₂, η, lt_min hR₁ hR₂, hη, ?_⟩
  intro a ha h J hz hdata j hj n q
  let W := chartPhysicalBare a
  have hp : W.fermiPoint = A.p := rfl
  have hCtrl (κ : {x : ℝ // 0 < x}) (hκ : κ.val ≤ cap) :
      JetKernelTreeShellControl (A.pair (j := 0) (fun i => h i.val))
          (Real.sqrt 2 * κ.val) (infraredScale D 0) C₁ CΓ := by
    let P := Classical.choice (hTop (h 0).1)
    have hH : (fun i : Fin 1 => h i.val) = fun _ => ((h 0).1, 0) := by
      funext i
      rw [Fin.eq_zero i]
      exact Prod.ext rfl hz
    have hrate : Real.sqrt 2 * κ.val ≤ κtop := by
      rw [mul_comm]
      exact (le_div_iff₀ (show 0 < Real.sqrt 2 by positivity)).mp (hκ.trans (min_le_right _ _))
    rw [hH]
    exact enlargeTreeShellControl (P.lowerRate (mul_nonneg (Real.sqrt_nonneg _) κ.property.le) hrate)
      (le_max_right _ _) (le_max_right _ _)
  have hNext (κ : {x : ℝ // 0 < x}) (hκ : κ.val ≤ cap) (l : ℕ) (hl : l < J) :
      let H : Hist (l + 1) := fun i => h i.val
      Nonempty (SineBranchShellControl (A.oldUnitPair H) κ.val
        (infraredScale D (l + 1)) C₁ CΓ M) ∧
      (∀ ω, ‖(h (l + 1)).1.1 ω‖ ≤ η) ∧ (∀ ω k, ‖(h (l + 1)).1.2.1 ω k‖ ≤ η) ∧
      ‖(h (l + 1)).1.2.2‖ ≤ η ∧ ‖(h (l + 1)).2‖ ≤ η := by
    intro H
    have hh := hdata (l + 1) (Nat.succ_le_of_lt hl) (Nat.succ_pos _)
    obtain ⟨P⟩ := hInner κ.property.le (hκ.trans (min_le_left _ _)) (Nat.succ_pos l) H
      (hh.2.2.2.trans (h96.trans (by norm_num)))
    exact ⟨⟨enlargeSineBranchShellControl P (le_max_left _ _) (le_max_left _ _)⟩, hh⟩
  obtain ⟨hδ₁, hδ₁ε, hbW₁⟩ := hBare₁ a (ha.trans_le (min_le_left _ _))
  obtain ⟨hδ₂, hδ₂ε, hbW₂⟩ := hBare₂ a (ha.trans_le (min_le_right _ _))
  have hE := hExact ε (min_le_left _ _) W hp _ hδ₁ hδ₁ε hbW₁ h J hz (hCtrl κ₁ hk₁)
    (hNext κ₁ hk₁) (j + 1) (Nat.succ_le_of_lt hj)
  have hM' := hMass ε (min_le_right _ _) W hp _ hδ₂ hδ₂ε hbW₂ h J hz (hCtrl κ₂ hk₂)
    (hNext κ₂ hk₂) j hj
  let V : JetKernel A.p := hp ▸ W.toJetKernel
  have hV : V = chartCellBare a := chartPhysicalBare_toJetKernel a
  have ht := testedRoot_hasSum_of_mass_and_coefficients (A.rootOut V h (j + 1)).term
    (A.step (j := j + 1) (fun i => h i.val) (A.prescribed V h (j + 1)))
    κ₂.property.le (zero_lt_one.trans_le hb₂)
    (div_pos D.dStar.property (by positivity)) hM' hE.1 n (preparedParentCellProbe D q)
      (preparedParentCellProbe_summableFirst D (by omega) q)
  let Result (v : JetKernel A.p) : Prop :=
    let O := A.rootOut v h (j + 1)
    let B := A.step (j := j + 1) (fun i => h i.val) (A.prescribed v h (j + 1))
    let φ := preparedParentCellProbe D q
    Summable (fun i => ‖(O.term i).lowForm n φ‖) ∧
      HasSum (fun i => (O.term i).lowForm n φ) (B.lowForm n φ)
  exact (congrArg Result hV).mp ht

end TiltedIsing.Impl.Reference.GMT17Printed

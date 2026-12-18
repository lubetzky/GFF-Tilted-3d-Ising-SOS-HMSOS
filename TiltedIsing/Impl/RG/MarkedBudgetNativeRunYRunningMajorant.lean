-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudget
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYEndpointMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPositiveRadiusSeed
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunNativeOccurrenceRows
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeReserves
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceInitial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PacketTranslation
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointOrigin
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import TiltedIsing.Impl.RG.RouteBNativeEndpointLaws
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeMarkedMono
import Mathlib.Tactic

/-! # Positive-radius corrected seed and its running native majorant -/

@[expose] public section

open scoped ENNReal NNReal Classical

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

open Packet3 Packet8NativeTrajectoryAt TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge

local notation "Z" => ℤ × ℤ

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
  (T : Packet8NativeTrajectoryAt hb hx w d)

/-- Corrected positive orders on the common word radius and the smaller support discs. -/
def P8CorrectedSeed (κ ρ R B : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0) : Prop :=
  0 < R ∧ 0 < B ∧ T.PositiveRadiusMarkedBulkInput ∧
  (∀ E, 0 < r E ∧ (E.card : ℝ) * (r E : ℝ) ≤ R) ∧
  (∀ (E : Finset CoefficientRgEdge) n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
    (fun t : CoefficientRgFiniteSource E => T.sourceField t n a x) p 0 (r E)) ∧
  ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ Summable (fun m => b (m+1)) ∧
    (∑' m, b (m+1)) ≤ B ∧ ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow 0 κ ρ e) ∧
      (∑' z, T.runningSourceWordRow 0 κ ρ e z) * R ^ m ≤ b m

/-- The radii precede the choice of temperature, trajectory and supported tuple. -/
theorem p8CorrectedSeed_of_outerCaps
    {sMin q x₀ lam τ B : ℝ}
    (hsMin : 0 < sMin) (hq : 0 ≤ q) (hq' : q < 1) (hx₀ : 0 < x₀)
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hsmall : lam * x₀ ≤ 1 / 4)
    (c : P188.Pos) (σ : ℝ≥0) (hσ : 0 < σ) (hB : 0 < B) (A : ℝ) :
    ∃ R : ℝ, ∃ r : Finset CoefficientRgEdge → ℝ≥0,
    ∀ {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
      (T : Packet8NativeTrajectoryAt hb hx w d) {κ ρ Ci Cg Cp : ℝ},
    let s := infraredScale T.outer.shell 0
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    T.fieldWeight = c →
    firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ ENNReal.ofReal A →
    0 < ρ →
    JetKernelTreeShellControl g κ s Ci Cg →
    (∀ l b : JetLeg × Z, ‖g.value l b‖ * jetKernelOneStepLineWeight κ s (l.2 - b.2) ≤
      Cp * s ^ (1 + (l.1.2.order + b.1.2.order))) →
    κ * Real.sqrt s ≤ T.spatialWeight.val → s ≤ 1 →
    T.outerInput.normAt κ ρ s ≤ ENNReal.ofReal x₀ →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4 / 5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    sMin ≤ s → 2 * ρ * Real.sqrt s / min 1 c.val ≤ q →
    Real.sqrt Cg / ρ ≤ τ → Ci / Cg ≤ lam → P8CorrectedSeed T κ ρ R B r := by
  obtain ⟨M,L,hM,hL,hSeed⟩ := Packet8NativeTrajectoryAt.sourceField_initialTaylor_of_outerCaps
    hsMin hq hq' hx₀ hlam hτ hsmall (ENNReal.ofReal A)
    ENNReal.ofReal_lt_top c σ hσ
  obtain ⟨R,hR,_,hSum,hTotal⟩ :=
    TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt.runningSourceSeed_geometricBudget hM hL hB
  let r (E : Finset CoefficientRgEdge) : ℝ≥0 :=
    ⟨min (1 / (2 * L * ((E.card : ℝ) + 1))) (R / ((E.card : ℝ) + 1)), by positivity⟩
  have hr (E) : 0 < r E := by
    change (0 : ℝ) < min (1 / (2 * L * ((E.card : ℝ) + 1))) (R / ((E.card : ℝ) + 1))
    exact lt_min (by positivity) (by positivity)
  refine ⟨R,r,?_⟩
  intro F β x y d hb hx w T κ ρ Ci Cg Cp s g hc hw hρ G hp hk hs hU h1 h2 h3 h4 h5 h6
  have hm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight c σ ≤
      ENNReal.ofReal A := by
    rw [← hc]
    exact hw
  obtain ⟨ha,hrow⟩ := hSeed T hρ G hp hk hs hU hm h1 h2 h3 h4 h5 h6
  refine ⟨hR,hB,⟨σ,_,hσ,hw⟩,fun E => ⟨hr E,?_⟩,?_,fun m => M*(L*R)^m,
    fun m => by positivity,hSum,hTotal,?_⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (E.card : ℝ) + 1)]
    nlinarith only [hR.le]
  · intro E n a z
    obtain ⟨p,hp⟩ := ha E n a z
    exact ⟨p,hp.mono (by exact_mod_cast hr E)
      (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  · intro m hm e
    let E := coefficientRgSourceTupleSupport e
    let v (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have he := T.runningSourceFixedWordMass_zero_of_seed κ ρ (Nat.pos_of_ne_zero hm) e
      (fun n a z => (ha E n a z).choose_spec.analyticAt)
    obtain ⟨ht,ht'⟩ := hrow (Nat.pos_of_ne_zero hm) v
    refine ⟨ht.congr (fun z => (he z).symm),?_⟩
    exact (congrArg (· * R ^ m) (tsum_congr he)).trans_le
      ((mul_le_mul_of_nonneg_right ht' (pow_nonneg hR.le _)).trans_eq
        (by change M * L ^ m * R ^ m = M * (L * R) ^ m
            rw [mul_pow, mul_assoc]))

/-- Running rows keep their support-indexed analytic radii and the seven-sixths depth loss. -/
def P8RunningDisc (κ ρ R B : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0) : Prop :=
  0 < R ∧ 0 < B ∧ T.PositiveRadiusMarkedBulkInput ∧ (∀ E, 0 < r E) ∧
  ∀ j : ℕ, (∀ (E : Finset CoefficientRgEdge) n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
    (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j t n α x) p 0 (r E)) ∧
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
      (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ (7 / 6 : ℝ)^j * B

theorem p8RunningDisc_of_correctedSeed (C : JetFlowConstants)
    {R B U₀ Cp : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0}
    (h : P8CorrectedSeed T C.κ C.ρ R B r)
    (hz : ∀ k, |T.normalization.z k| ≤ 1 / 100) (hp : 0 < Cp)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) C.κ
      (infraredScale T.native.shell j) C.c₁ C.cΓ)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight C.κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order))) :
    let s := infraredScale T.native.shell
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    (C.c₁ / C.cΓ) / 2 * (U₀ + Cp / C.c₁ * s 0 * B) ≤ 1 / 160 →
    (∀ j, (U j).FiniteAt C.κ C.ρ (s j) ∧ ((U j).normAt C.κ C.ρ (s j)).toReal ≤ U₀) →
    (∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) (r E)) →
    P8RunningDisc T C.κ C.ρ R B r := by
  intro s U hSmall hU hOrd
  obtain ⟨hR,hB,hM,hr,ha,b,hb,hS,hTotal,hW⟩ := h
  refine ⟨hR,hB,hM,fun E => (hr E).1,?_⟩
  obtain ⟨σ,_,hσ,hMark⟩ := hM
  exact T.runningSourceFieldDifference_allScales_sevenSixths (U₀ := U₀) C hz σ hσ
    (hMark.trans_lt ENNReal.ofReal_lt_top) hp G hpoint hR r
    (fun E => (hr E).1) (fun E => (hr E).2) hB.le b hb hS hTotal hSmall hU hOrd ha hW

theorem p180NativeMajorant_of_runningDisc
    {κ ρ R B Ci Cg Cp : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0}
    (h : P8RunningDisc T κ ρ R B r)
    (hk : 0 ≤ κ) (hρ : 0 < ρ) (hp : 0 ≤ Cp)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Ci Cg)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hDeg : 20 * Real.sqrt Cg ≤ ρ)
    (hCap : 2 * (Cp / Cg) * (T.native.shell.dStar.val * B) ≤ 1 / 4)
    (hU : ∀ j, let s := infraredScale T.native.shell j
      let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      U.FiniteAt κ ρ s ∧ (Ci / Cg) * (U.normAt κ ρ s).toReal ≤ 1 / 4) :
    P180NativeMajorant T := by
  obtain ⟨hR,hB,⟨σ,_,hσ,hm⟩,hr,hAll⟩ := h
  intro j c z pair E
  obtain ⟨ha,hw⟩ := hAll j
  have hg := (G j).gram_pos
  have hs := (G j).scale_pos
  let s := infraredScale T.native.shell j
  let M := s * ((7 / 6 : ℝ)^j * B)
  have hM : 0 ≤ M := by unfold M s; positivity
  obtain ⟨hbnn,hFix,hFixCap,hDegree⟩ :=
    T.nativeVacuumDegreeCaps_of_wordBudget j hρ hg.le hR (by positivity) hDeg hw
  have hsmall := (Packet8NativeTrajectoryAt.nativeVacuumMark_damped_sevenSixths
    T.native.shell j hB.le
    (div_nonneg hp hg.le) hCap).2
  have hOrd : (4 * (5 / 4 : ℝ)) * Real.sqrt Cg ≤ ρ := by
    linarith [Real.sqrt_nonneg Cg]
  let L := max 1 (4 * M) * (2 * R⁻¹)
  have hL : 0 ≤ L := by unfold L; positivity
  have hRows {m : ℕ} (hne : m ≠ 0) (v : Fin m → E) :
      let a u := ‖coefficientRgSourceTaylorReadout (p180NativeTerm T j u E) v‖
      Summable a ∧ ∑' u, a u ≤ L ^ m := by
    intro a
    let W := sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → Z) (Subtype.val ∘ v)
    let b (u : SourceRGRunningVacuumIndex) :=
      (∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2)) * (W * a u)
    have hW : 1 ≤ W := Real.one_le_exp (mul_nonneg hk (Real.sqrt_nonneg _))
    have hbd : Summable b ∧ (∑' u, b u) ≤ 4 * M * (2 * R⁻¹) ^ m :=
      T.runningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets j σ hσ
        (hm.trans_lt ENNReal.ofReal_lt_top) hρ hp (G j) (hpoint j) (hU j).1
        _ (fun f l => hbnn f l) _ (by norm_num) hOrd hM (inv_nonneg.mpr hR.le)
        (hU j).2 hsmall ⟨0,Nat.pos_of_ne_zero hne⟩ v hDegree
        (fun f l i hf => hFixCap f l _ hf) (T.runningSourceInput_analyticAt_of_series j r ha) hFix
    have hab (u) : a u ≤ b u := by
      unfold b
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
        (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (by norm_num)) hW)
    have hsa := hbd.1.of_nonneg_of_le (fun u => norm_nonneg _) hab
    refine ⟨hsa, (hsa.tsum_le_tsum hab hbd.1).trans (hbd.2.trans ?_)⟩
    unfold L
    rw [mul_pow (max 1 (4 * M)) (2 * R⁻¹)]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right 1 _).trans (le_self_pow₀ (le_max_left ..) hne)) (by positivity)
  let k := L * (E.card : ℝ)
  have hk' : 0 ≤ k := mul_nonneg hL (Nat.cast_nonneg _)
  let t : ℝ≥0 := ⟨min (r E : ℝ) (1 / (2 * (k + 1))), by positivity⟩
  have ht : 0 < (t : ℝ) := lt_min (by exact_mod_cast hr E) (by positivity)
  have hpack : k * (t : ℝ) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hk').trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (k + 1))]
    linarith
  have hDisc := T.fieldDifference_analyticOnNhd_of_series j E (r E) (ha E)
  obtain ⟨hana,hzero,_⟩ := runningVacuum_analytic_mass_of_rowBounds T.native T.shells
    T.prescription T.compensated j (T.sourceField (E := E)) (T.sourceField_zero E) hL
    (R := t) (hpack.trans_lt (by norm_num))
    (fun n α x => (hDisc n α x).mono (Metric.ball_subset_ball (min_le_left _ _))) hRows
  refine ⟨L,t,ht,hL,hpack,hana,?_⟩
  intro m v a
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · have h0 : a = fun _ => 0 := by
      funext u
      unfold a p180NativeTerm
      rw [coefficientRgSourceTaylorReadout_zero_order]
      exact norm_eq_zero.mpr (hzero u)
    rw [h0]
    exact ⟨summable_zero, by simp⟩
  · exact hRows hm'.ne' v

/-- The stopped shell data are converted into the native coefficient majorant. -/
theorem p180NativeMajorant_of_stoppedRows (C : JetFlowConstants)
    {Cp u R B : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0}
    (hp : 0 < Cp) (hu : 0 ≤ u) (hR : 0 < R) (hB : 0 < B) (hr : ∀ E, 0 < r E)
    {σ : ℝ≥0} {A : ℝ≥0∞} (hσ : 0 < σ) (hA : A < ⊤)
    (hm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ A)
    (hOrd : C.c₁ / C.cΓ * u ≤ 1 / 4)
    (hCap : 2 * (Cp / C.cΓ) * (T.native.shell.dStar.val * B) ≤ 1 / 4) :
    let s := infraredScale T.native.shell
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    (∀ j, SourceRGShellBounds T.native j C.κ C.c₁ C.cΓ (T.shells j)) →
    (∀ j (l m : JetLeg) (x : Z),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l,x) (m,0)‖ *
        jetKernelOneStepLineWeight C.κ (s j) x ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, (U j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal u) →
    (∀ j, (∀ E n a x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated (T.sourceField (E := E)) j Y n a x) q 0 (r E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ)^j * B) →
    P180NativeMajorant T := by
  intro s U hShell hPoint hU hRows
  have hM : T.PositiveRadiusMarkedBulkInput :=
    ⟨σ,A.toReal,hσ,hm.trans_eq (ENNReal.ofReal_toReal hA.ne).symm⟩
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hDeg : 20 * Real.sqrt C.cΓ ≤ C.ρ := by
    have h := C.gram_reserve
    change 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 0.09 at h
    rw [← mul_div_assoc] at h
    linarith only [(div_le_iff₀ hρ).mp h,hρ]
  have hdisc : P8RunningDisc T C.κ C.ρ R B r := ⟨hR,hB,hM,hr,hRows⟩
  refine p180NativeMajorant_of_runningDisc T (Ci := C.c₁) (Cg := C.cΓ) hdisc C.κ_pos.le hρ hp.le
    (fun j => (hShell j).1.2.some) ?_ hDeg hCap ?_
  · intro j l m
    have hPair := (sourceRGPairing T.native T.shells j).translate (-m.2) l m
    have hValue : (sourceRGPairing T.native T.shells j).value
        (l.1, l.2 - m.2) (m.1, 0) =
        (sourceRGPairing T.native T.shells j).value l m := by
      simpa only [sub_eq_add_neg, add_neg_cancel] using hPair
    rw [← hValue]
    exact hPoint j l.1 m.1 (l.2 - m.2)
  · intro j
    have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hU j)).trans_eq
      (ENNReal.toReal_ofReal hu)
    exact ⟨(hU j).trans_lt ENNReal.ofReal_lt_top,
      (mul_le_mul_of_nonneg_left hReal (div_nonneg C.c₁_pos.le C.cΓ_pos.le)).trans hOrd⟩

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end

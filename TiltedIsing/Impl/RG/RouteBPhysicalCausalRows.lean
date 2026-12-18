-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalOrdinaryActions
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.RG.RouteBPhysicalSignedRows
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorSlots
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYInitialColorDisc
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYRunningDiscSuccessor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningOrdinary
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.BulkFirstStepRates
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # All-order physical lattice readout from the common running disc -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Filter Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped ENNReal NNReal Topology

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The corrected endpoint and causal caps give the signed physical
readout for every positive source order on the packed native disc.
The ordinary and marked Wick budgets use its same support radii. -/
theorem packet9RouteBPhysical_connectedOutput_eq_of_causalCaps_and_commonDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched)
      {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
      (C : JetFlowConstants) {BF M K cPlanar Cp u R B : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0},
    C.κ ≤ cap → 0 < Cp → 0 ≤ u → M * d ≤ u → C.c₁ / C.cΓ * u ≤ 1 / 4 →
    Packet8SelectedCausalFlowCaps T C BF M K cPlanar Cp →
    P8RunningDisc T C.κ C.ρ R B r →
    (∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2) →
    (∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
      (T.prescription.normalization j) (r E)) →
    (∀ j E, AnalyticAt ℂ (T.shellSource (E := E) j) 0) →
    2 * (Cp / C.cΓ) * (T.native.shell.dStar.val * B) ≤ 1 / 4 →
    ∀ j {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge),
      (packet8NativeRunYPhysical T).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 =
        T.signedScalarReadout j e := by
  obtain ⟨cap, hcap, hSuccessor⟩ := p8YColorInductionSuccessorAt_of_runningDisc_and_ordinaryReserves T
  refine ⟨cap, hcap, ?_⟩
  intro hT a c K₀ σ hCorr hσ C BF M K cPlanar Cp u R B r hκCap hCp hu hCold hSmall
    hCaps hDisc hPack hWick hShellAnalytic hCap
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hPos : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hB : 0 < B := hDisc.2.1
  have hActions := p8YPhysical_ordinaryActions_of_causalCaps T hT C hCaps hu hCold
    (hSmall.trans (by norm_num))
  obtain ⟨_, hs, hRatio, hShell, _, hPoint, _⟩ := hCaps
  let s := infraredScale T.native.shell
  let P j := let Y := (packet8NativeRunYPhysical T).toPrimitive
    (physicalKernelChart (movingNativeChart T.outer) false).input (Y.state j).1 (Y.state j).2
  let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
  let A := T.prescription.normalization
  have hFin (j : ℕ) : (P j).FiniteAt C.κ C.ρ (s j) ∧ (V j).FiniteAt C.κ C.ρ (s j) :=
    ⟨(hActions j).1.trans_lt ENNReal.ofReal_lt_top, (hActions j).2.1.trans_lt ENNReal.ofReal_lt_top⟩
  have hP (j : ℕ) : C.c₁ / C.cΓ * ((P j).normAt C.κ C.ρ (s j)).toReal ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hu (hActions j).1) hPos).trans hSmall
  have hV (j : ℕ) : C.c₁ / C.cΓ * ((V j).normAt C.κ C.ρ (s j)).toReal ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hu (hActions j).2.1) hPos).trans hSmall
  have H (j : ℕ) := (hShell j).2.2
  have hPoint' (j : ℕ) (l m : JetLeg × Pt) :
      ‖(sourceRGPairing T.native T.shells j).value l m‖ *
        jetKernelOneStepLineWeight C.κ (s j) (l.2 - m.2) ≤
        Cp * (s j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
    have hValue := (sourceRGPairing T.native T.shells j).translate (-m.2) l m
    simp only [← sub_eq_add_neg, sub_self] at hValue
    rw [← hValue]
    exact hPoint j l.1 m.1 (l.2 - m.2)
  have hAnalytic j := T.runningSourceInput_analyticAt_of_series j r (hDisc.2.2.2.2 j).1
  have hInit := p8YColorInductionInvariantAt_zero_of_P188_and_runningWordMass
    T hT hCorr hσ C.κ_pos.le hρ (hActions 0).2.2 (hAnalytic 0) (hShellAnalytic 0)
    (fun hm e => ((hDisc.2.2.2.2 0).2 hm.ne' e).1)
  have hSlot := p8YSlotReplacementAt_of_colorInvariant T 0 (H 0) (hs 0) hρ hInit
    (hFin 0).1 (hFin 0).2
  have hGram : 20 * Real.sqrt C.cΓ ≤ C.ρ := by
    have h := C.gram_reserve
    change 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 0.09 at h
    rw [← mul_div_assoc] at h
    linarith only [(div_le_iff₀ hρ).mp h, hρ]
  refine packet9RouteBPhysical_connectedOutput_eq_of_runningDisc T hT
    hDisc C.κ_pos hρ hCp.le (fun j => (H j).1.2.some) hPoint' hGram hCap
    (fun j => ⟨(hFin j).2, hV j⟩) hInit hSlot ?_
  intro j
  have hDiv := T.nativeState_degreeReserves_of_smallRatio hT C (le_refl C.cΓ) j (hRatio (j+1))
  rw [T.nativeState_divisor_eq_prescription hT j] at hDiv
  obtain ⟨hζ, _, _, hBoost⟩ := hDiv
  rw [nativeReceivingUnit_eq_sqrt _ hζ] at hBoost
  have hτ : 0 ≤ Real.sqrt C.cΓ / C.ρ := by positivity
  have hBranch : Real.sqrt (‖(A j)⁻¹‖ / 2) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    change (5 / 4 : ℝ) * Real.sqrt (‖(A j)⁻¹‖ / 2) + _ ≤ _ at hBoost
    linarith only [hBoost]
  have hSelf : Real.sqrt (‖(A j)⁻¹‖ / 2) + Real.sqrt C.cΓ / C.ρ ≤ 4 / 5 := by
    linarith only [hBoost, hτ]
  refine hSuccessor hT j C.κ_pos hκCap hρ hCp hDisc (H j) (H (j+1)) (hs j) (hs (j+1))
    (fun k _ => hFin k) ((hP j).trans (by norm_num)) ((hV j).trans (by norm_num))
    hζ hBranch hSelf (hActions (j+1)).2.2 (hShellAnalytic (j+1)) hPack (hWick j) ?_ (hPoint' j)
  have hDecay : s j * ((7/6 : ℝ)^j * B) ≤ T.native.shell.dStar.val * B := by
    unfold s infraredScale
    rw [← mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) hB.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
      T.native.shell.dStar.property.le
  have hTerm : (Cp / C.cΓ) * (s j * ((7/6 : ℝ)^j * B)) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hDecay (div_nonneg hCp.le C.cΓ_pos.le)).trans (by linarith only [hCap])
  have hFactor : (C.c₁ / C.cΓ) / 2 *
      (((V j).normAt C.κ C.ρ (s j)).toReal + (Cp / C.c₁) * s j * ((7/6 : ℝ)^j * B)) =
      ((C.c₁ / C.cΓ) * ((V j).normAt C.κ C.ρ (s j)).toReal +
        (Cp / C.cΓ) * (s j * ((7/6 : ℝ)^j * B))) / 2 := by
    field_simp [C.c₁_pos.ne', C.cΓ_pos.ne']
  rw [hFactor]
  linarith only [hV j, hTerm]

/-- The signed physical equality uses the running disc at any positive
spatial rate. Narrow the rate for the colour induction and shrink the
word radius to pay for the marked mass. The smaller support radii
then satisfy the packing condition without changing the signed row. -/
theorem packet9RouteBPhysical_connectedOutput_eq_of_causalCaps_and_runningDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {BF M K cPlanar Cp u R B : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0}
    (hCp : 0 < Cp) (hu : 0 ≤ u) (hCold : M * d ≤ u) (hSmall : C.c₁ / C.cΓ * u ≤ 1 / 4)
    (hCaps : Packet8SelectedCausalFlowCaps T C BF M K cPlanar Cp)
    (hDisc : P8RunningDisc T C.κ C.ρ R B r)
    (hWick : ∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
      (T.prescription.normalization j) (r E))
    (hShellAnalytic : ∀ j E, AnalyticAt ℂ (T.shellSource (E := E) j) 0)
    (j : ℕ) {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) :
    (packet8NativeRunYPhysical T).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 =
      T.signedScalarReadout j e := by
  obtain ⟨cap, hcap, hRead⟩ :=
    packet9RouteBPhysical_connectedOutput_eq_of_causalCaps_and_commonDisc T
  let C' : JetFlowConstants := { C with κ := min C.κ cap, κ_pos := lt_min C.κ_pos hcap }
  have hκ : C'.κ ≤ C.κ := min_le_left ..
  have hR := hDisc.1
  have hB := hDisc.2.1
  let q := (Cp / C.cΓ) * (T.native.shell.dStar.val * B)
  have hq : 0 ≤ q := mul_nonneg (div_nonneg hCp.le C.cΓ_pos.le)
    (mul_nonneg T.native.shell.dStar.property.le hB.le)
  let lam := (1 + 8 * q)⁻¹
  have hDen : 0 < 1 + 8 * q := by linarith
  have hlam : 0 < lam := inv_pos.mpr hDen
  have hlam₁ : lam ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hR' : 0 < R * lam := mul_pos hR hlam
  let packed (E : Finset CoefficientRgEdge) : ℝ≥0 :=
    ⟨(R * lam) / (2 * ((E.card : ℝ) + 1)), by positivity⟩
  let r' (E : Finset CoefficientRgEdge) := min (r E) (packed E)
  have hr' (E : Finset CoefficientRgEdge) : 0 < r' E :=
    lt_min (hDisc.2.2.2.1 E) (show (0 : ℝ) < (packed E : ℝ) by
      change 0 < (R * lam) / (2 * ((E.card : ℝ) + 1))
      exact div_pos hR' (by positivity))
  have hrle (E : Finset CoefficientRgEdge) : r' E ≤ r E := min_le_left ..
  have hScale (j : ℕ) : 0 ≤ infraredScale T.native.shell j :=
    div_nonneg T.native.shell.dStar.property.le (by positivity)
  have hDisc' : P8RunningDisc T C'.κ C'.ρ (R * lam) (B * lam) r' := by
    refine ⟨hR', mul_pos hB hlam, hDisc.2.2.1, hr', ?_⟩
    intro j
    have hs := hScale j
    obtain ⟨hSeries, hWord⟩ := hDisc.2.2.2.2 j
    refine ⟨?_, ?_⟩
    · intro E n α x
      obtain ⟨q, hq⟩ := hSeries E n α x
      exact ⟨q, hq.mono (by exact_mod_cast hr' E) (by exact_mod_cast hrle E)⟩
    · intro m hm e
      obtain ⟨hSum, hBound⟩ := hWord hm e
      have hNonneg (z : SourceRGFixedMarkWord) : 0 ≤ T.runningSourceWordRow j C'.κ C'.ρ e z := by
        unfold Packet8NativeTrajectoryAt.runningSourceWordRow sourceRGFixedMarkWordWeight
          sourceRGFixedMarkOutgoingWeight
        have hρ : 0 ≤ C'.ρ := zero_le_one.trans C'.rho_ge_one
        positivity
      have hRow (z : SourceRGFixedMarkWord) :
          T.runningSourceWordRow j C'.κ C'.ρ e z ≤ T.runningSourceWordRow j C.κ C.ρ e z := by
        unfold Packet8NativeTrajectoryAt.runningSourceWordRow sourceRGFixedMarkWordWeight
          sourceRGFixedMarkOutgoingWeight
        change C.ρ ^ z.1.val * _ * (_ * Real.exp (C'.κ * _)) / _ * _ ≤
          C.ρ ^ z.1.val * _ * (_ * Real.exp (C.κ * _)) / _ * _
        have hρ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
        gcongr
      have hSum' := hSum.of_nonneg_of_le hNonneg hRow
      have hBound' := (mul_le_mul_of_nonneg_right (hSum'.tsum_le_tsum hRow hSum)
        (pow_nonneg hR.le m)).trans hBound
      have hPow : lam ^ m ≤ lam := by
        simpa only [pow_one] using pow_le_pow_of_le_one hlam.le hlam₁ (Nat.pos_of_ne_zero hm)
      refine ⟨hSum', ?_⟩
      rw [mul_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul hBound' hPow (pow_nonneg hlam.le _) (by positivity)
  have hCaps' : Packet8SelectedCausalFlowCaps T C' BF M K cPlanar Cp := by
    obtain ⟨hFlow, hs, hRatio, hShell, hPlanar, hPoint, hOrd⟩ := hCaps
    refine ⟨hFlow, hs, hRatio, ?_, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨hK, hWide, hNarrow⟩ := hShell j
      exact ⟨hK,
        lastMode_sourceShellBounds_weakenWeight (by positivity [C'.κ_pos])
          (mul_le_mul_of_nonneg_left hκ (Real.sqrt_nonneg _)) hWide,
        lastMode_sourceShellBounds_weakenWeight C'.κ_pos.le hκ hNarrow⟩
    · exact fun j => lastMode_sourceShellBounds_weakenWeight C'.κ_pos.le hκ (hPlanar j)
    · intro j l m z
      unfold jetKernelOneStepLineWeight at hPoint ⊢
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)))
        (norm_nonneg _)).trans (hPoint j l m z)
    · intro j
      let U := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j
      let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      exact ⟨(U.normAt_le_of_spatialWeight_le (hScale j) hκ).trans (hOrd j).1,
        (V.normAt_le_of_spatialWeight_le (hScale j) hκ).trans (hOrd j).2⟩
  refine hRead hT hCorr hσ C' (min_le_right ..) hCp hu hCold hSmall hCaps' hDisc' ?_ ?_
    hShellAnalytic ?_ j e
  · intro E
    have hrE : (r' E : ℝ) ≤ (packed E : ℝ) := by
      exact_mod_cast (min_le_right (r E) (packed E))
    refine (mul_le_mul_of_nonneg_left hrE (Nat.cast_nonneg _)).trans ?_
    change (E.card : ℝ) * ((R * lam) / (2 * ((E.card : ℝ) + 1))) ≤ (R * lam) / 2
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hR']
  · intro j E
    exact (hWick j E).of_input_zero_eq rfl
  · change 2 * (Cp / C.cΓ) * (T.native.shell.dStar.val * (B * lam)) ≤ 1 / 4
    rw [show 2 * (Cp / C.cΓ) * (T.native.shell.dStar.val * (B * lam)) =
      2 * q * lam by dsimp [q]; ring]
    change 2 * q * (1 + 8 * q)⁻¹ ≤ 1 / 4
    rw [← div_eq_mul_inv, div_le_iff₀ hDen]
    linarith

/-- Transport the all-order signed row to the exact stopped trace. The
ordinary action is small after raising the cold cutoff at the fixed
causal prices. The running disc and Wick bounds refer to the same pick
and field price as the causal bounds. -/
theorem packet9RouteBPhysical_signedRows_on_stoppedTrace
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (C : JetFlowConstants) {BF M K cPlanar Cp : ℝ} (hM : 0 ≤ M) (hCp : 0 < Cp)
    (hCorrected : Packet8AtomicCorrectedOn P)
    (hCaps : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C BF M K cPlanar Cp))
    (hDisc : P188.Along P.hRun.selection fun _ T =>
      ∃ (R B : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0),
        P8RunningDisc T C.κ C.ρ R B r ∧
        ∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
          (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
          (T.prescription.normalization j) (r E))
    (hShell : Packet8AtomicEventuallyOn P
      (fun A _ => ∀ j E, AnalyticAt ℂ (A.trajectory.shellSource (E := E) j) 0)) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      ∀ j (m : ℕ) (e : Fin (m + 1) → CoefficientRgEdge),
        (packet8NativeRunYPhysical A.trajectory).connectedOutput j
          (List.ofFn e) 0 Fin.elim0 Fin.elim0 = A.trajectory.signedScalarReadout j e) := by
  obtain ⟨a, c, K₀, σ, hσ, hCorr⟩ := hCorrected
  let u := C.cΓ / (4 * C.c₁)
  have hu : 0 < u := div_pos C.cΓ_pos (by positivity [C.c₁_pos])
  have hSmall : C.c₁ / C.cΓ * u ≤ 1 / 4 := by
    apply le_of_eq
    dsimp [u]
    field_simp [C.cΓ_pos.ne', C.c₁_pos.ne']
  let S := P.hRun.selection
  have hRate : Tendsto (fun β => M * coefficientRgMovingScale S.B.val S.q.val β)
      atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property).const_mul M
  have hRows : P188.Along S (fun _ T =>
      (∀ j E, AnalyticAt ℂ (T.shellSource (E := E) j) 0) →
      ∀ j (m : ℕ) (e : Fin (m + 1) → CoefficientRgEdge),
        (packet8NativeRunYPhysical T).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 =
          T.signedScalarReadout j e) := by
    unfold P188.Along at hCaps hCorr hDisc ⊢
    filter_upwards [hCaps, hCorr, hDisc, hRate.eventually_le_const hu]
      with β hCaps hCorr hDisc hCold
    intro hb ξ i sites hAnalytic j m e
    let T := P188.run S β hb ξ i sites
    obtain ⟨hT, hCausal⟩ := hCaps hb ξ i sites
    obtain ⟨R, B, r, hDisc, hWick⟩ := hDisc hb ξ i sites
    have hRate₀ : 0 ≤ coefficientRgMovingScale S.B.val S.q.val β :=
      mul_nonneg S.B.property.le (Real.exp_nonneg _)
    exact packet9RouteBPhysical_connectedOutput_eq_of_causalCaps_and_runningDisc T
      hT (hCorr hb ξ i sites) hσ C hCp (mul_nonneg hM hRate₀) le_rfl
      (hSmall.trans' (mul_le_mul_of_nonneg_left hCold (div_nonneg C.c₁_pos.le C.cΓ_pos.le)))
      hCausal hDisc hWick hAnalytic j e
  obtain ⟨βRows, hAt⟩ := along_stopped P.hRun hRows
  unfold Packet8AtomicEventuallyOn at hShell ⊢
  filter_upwards [eventually_ge_atTop βRows, hShell] with β₀ hβ₀ hShellAt
  intro hbase β hβ hb x y hx
  exact hAt β₀ hβ₀ β hβ hb x y hx (hShellAt hbase β hβ hb x y hx)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

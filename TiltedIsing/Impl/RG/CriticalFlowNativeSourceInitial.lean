-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSeedTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PacketTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOuterSectionLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCorrectionMass
import Mathlib.Tactic

/-! # Common source radius and fixed-label Taylor mass at native shell zero -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance nativeSourceInitialFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

private theorem correctedSource_belowTwo (T : Packet8NativeTrajectoryAt hb hx w d)
    (e : CoefficientRgEdge) (es : SourceWord) (n : ℕ) (hn : n < 2)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    T.correctedSource (e :: es) n a x = 0 := by
  let U : SourceWord → Raw := fun
    | [] => T.outerInput.value
    | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs)
  let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
  have hCarry : U (e :: es) n a x = 0 := by
    unfold U firstStepOrderedSourceEndpoint
    have hzero (E : Finset CoefficientRgEdge) (S : CoefficientRgFiniteSource E) :
        coefficientRgFirstStepSourceField T.bulk T.outer.shell.p S n a x = 0 := by
      simp [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, not_le.mpr hn]
    have hl : (e :: es).length ≠ 0 := by simp
    simp only [hzero, coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout,
      iteratedFDeriv_const_of_ne hl]
    simp
  have hZero {r : ℕ} (p : JetKernelOneStepColorDatum (r + 1)) (V : Fin (r + 1) → Raw) :
      sourceRGRawColorContraction g (r + 1) p V n a x = 0 := by
    have hne := (lt_of_lt_of_le hn p.nonconstant).ne
    simp [sourceRGRawColorContraction, sourceRGRawSector, hne]
  change orderedField g U (e :: es) n a x = 0
  unfold orderedField allocate
  simp only [hCarry, hZero, tsum_zero, Finset.sum_const_zero, mul_zero, add_zero]

/-- On the compensated native trajectory, the marked UV norm and outer
shell caps give a common source disc and the initial running-word bound
for each fixed labelled tuple. The constants are fixed before the chart,
the trajectory, the support and the source order (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceField_initialTaylor_of_outerCaps
    {sMin dMax x₀ lam τmax : ℝ}
    (hsMin : 0 < sMin) (hdMax₀ : 0 ≤ dMax) (hdMax : dMax < 1) (hx₀ : 0 < x₀)
    (hlam : 0 ≤ lam) (hτmax : 0 ≤ τmax) (hsmall : lam * x₀ ≤ 1 / 4)
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤)
    (c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
    ∀ {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
    ∀ {κ ρ Cint Cgram Cpoint : ℝ} (_hρ : 0 < ρ),
    let s := infraredScale T.outer.shell 0
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    JetKernelTreeShellControl g κ s Cint Cgram →
    (∀ l b : JetLeg × Pt, ‖g.value l b‖ * jetKernelOneStepLineWeight κ s (l.2 - b.2) ≤
      Cpoint * s ^ (1 + (l.1.2.order + b.1.2.order))) →
    κ * Real.sqrt s ≤ T.spatialWeight.val → s ≤ 1 →
    T.outerInput.normAt κ ρ s ≤ ENNReal.ofReal x₀ →
    firstBulkSourceMarkedNorm T.bulk T.spatialWeight c σ ≤ Bmax →
    1 / Real.sqrt 2 + Real.sqrt Cgram / ρ ≤ 4 / 5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cgram / ρ) ≤ 1 →
    sMin ≤ s → 2 * ρ * Real.sqrt s / min 1 c.val ≤ dMax →
    Real.sqrt Cgram / ρ ≤ τmax → Cint / Cgram ≤ lam →
    let sn := infraredScale T.native.shell 0
    (∀ (E : Finset CoefficientRgEdge) n a z, ∃ p,
      HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t : CoefficientRgFiniteSource E =>
        T.sourceField t n a z) p 0 (ENNReal.ofReal (1 / (2 * L * ((E.card : ℝ) + 1))))) ∧
    ∀ {m : ℕ}, 0 < m → ∀ {E : Finset CoefficientRgEdge} (e : Fin m → E),
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ sn (Subtype.val ∘ e) z *
        ‖coefficientRgSourceTaylorReadout (fun t => T.sourceField t z.1.val
          (fun j => (z.2 j).1) (fun j => (z.2 j).2)) e‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m := by
  obtain ⟨A, L, hA, hL, hGeo⟩ := vacuumPlanar_expandedCorrectionSector_geometric_of_outerCaps
    hsMin hdMax₀ hdMax hx₀.le hlam hτmax hsmall Bmax hBmax c σ hσ
  refine ⟨A, L, hA, hL, ?_⟩
  intro F β x y hb hx w d T κ ρ Cint Cgram Cpoint hρ s g G hpoint hSpace hs₁ hNorm hMark
    hUnary hBranch hScale hReserve hτ hRatio sn
  have hw := physicalT2_packetMarked_translate T.split T.packetOne T.weight T.parameter T.sites
  have hD : 2 * ρ * Real.sqrt s / min 1 c.val < 1 := hReserve.trans_lt hdMax
  have hSmall : (Cint / Cgram) * x₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hRatio hx₀.le).trans hsmall
  have hSmall' : (Cint / Cgram) * (T.outerInput.normAt κ ρ s).toReal ≤ 1 / 4 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
    rw [ENNReal.toReal_ofReal hx₀.le] at hh
    exact (mul_le_mul_of_nonneg_left hh (div_nonneg G.line_pos.le G.gram_pos.le)).trans hSmall
  let U : SourceWord → Raw := fun
    | [] => T.outerInput.value
    | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
  let B := vacuumPlanarCorrectedCoefficientEnvelope g U
  have he : T.correctedSource = orderedField g U := rfl
  have hB := (emittedNative_correctedSectorBudgets_of_outerCaps T.outer T.outerInput T.bulk hw
    T.spatialWeight c σ hσ Bmax hBmax hMark hρ hx₀ G hpoint hSpace hs₁ hNorm
    hUnary hBranch hD hSmall).2.2
  have hLim := emittedSection_correctedInput_limit_of_outerCaps T.outer T.outerInput T.bulk hw
    T.spatialWeight c σ hσ Bmax hBmax hMark hρ G hpoint hSpace hs₁
    (hNorm.trans_lt ENNReal.ofReal_lt_top) hUnary hBranch hD hSmall' U (fun _ _ _ _ => le_rfl)
  have hDom (e n a z) : ‖T.correctedSource e n a z‖ ≤ ‖B e n a z‖ := by
    rw [he]
    exact le_of_tendsto (hLim e n a z).2.norm (Eventually.of_forall (hLim e n a z).1)
  have hsEq : sn = s / 2 := by
    change (T.outer.shell.dStar.val / 2) / (2 : ℝ)^0 =
      T.outer.shell.dStar.val / (2 : ℝ)^0 / 2
    simp
  have hsn : 0 < sn := hsEq ▸ half_pos G.scale_pos
  have hBound {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) :
      let row := fun z : SourceRGFixedMarkWord => sourceRGFixedMarkWordWeight κ ρ sn e z *
        ‖T.correctedSource (List.ofFn e) z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m := by
    have hGeo' := hGeo T.outer T.outerInput T.spatialWeight T.bulk hw hMark hρ G hpoint hSpace
      hs₁ hNorm hUnary hBranch hScale hReserve hτ hRatio hm (fun j => (e j).2)
    have hSector : Summable (correctionSectorRow B (fun j => (e j).2) κ ρ sn) ∧
        (∑' z, correctionSectorRow B (fun j => (e j).2) κ ρ sn z) ≤ A * L ^ m := by
      rw [hsEq]
      exact hGeo'
    have h := fixedSourceWordMass_le_of_relativeSector T.correctedSource B hB hDom
      hρ hsn hm e hSector.1
    refine ⟨h.1, h.2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hSector.2 hsn.le).trans
      (mul_le_of_le_one_left (by positivity) (by rw [hsEq]; linarith))
  obtain ⟨hAnalytic, hWord⟩ := orderedSourceSeed_series_and_wordMass_of_geometric
    T.correctedSource G.kappa_nonneg hρ hsn hA hL (fun hm e => hBound hm e)
  refine ⟨?_, fun {m} hm {E} e => hWord hm e⟩
  intro E n a z
  by_cases hn : 2 ≤ n
  · exact hAnalytic E n hn a z
  · have hzero (t : CoefficientRgFiniteSource E) : T.sourceField t n a z = 0 := by
      unfold sourceField
      calc
        _ = ∑' _ : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro m
          unfold coefficientRgSourceTaylorSum
          apply Finset.sum_eq_zero
          intro e _
          change T.correctedSource (List.ofFn (fun i => (e i).val)) n a z *
            (∏ i, t (e i)) = 0
          rw [List.ofFn_succ, T.correctedSource_belowTwo _ _ n (by omega), zero_mul]
        _ = 0 := tsum_zero
    have hR : 0 < ENNReal.ofReal (1 / (2 * L * ((E.card : ℝ) + 1))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    refine ⟨_, (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (e := (0 : CoefficientRgFiniteSource E))
      (c := (0 : ℂ))).mono hR le_top |>.congr ?_⟩
    exact fun t _ => (hzero t).symm

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

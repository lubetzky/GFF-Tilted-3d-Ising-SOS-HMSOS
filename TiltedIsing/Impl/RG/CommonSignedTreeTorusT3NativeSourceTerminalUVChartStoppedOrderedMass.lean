-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSeedTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlanePinMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PacketTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOuterSectionLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCorrectionMass
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance stoppedOrderedMassFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The outer shell and marked endpoint caps bound the actual ordered
coefficients at native shell zero. The geometric constants are fixed
before the trajectory and the labelled source tuple. -/
theorem correctedSource_geometricWordMass_of_outerCaps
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
    ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      let row := fun z : SourceRGFixedMarkWord => sourceRGFixedMarkWordWeight κ ρ sn e z *
        ‖T.correctedSource (List.ofFn e) z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)‖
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
  intro m hm e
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

/-- The same closed disc used for shell-zero Taylor reconstruction also
gives absolute mass jointly in the source word and all field positions. -/
theorem correctedSource_weightedWords_summable_of_geometricWordMass
    (T : Packet8NativeTrajectoryAt hb hx w d) {κ ρ B L : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hL : 0 < L)
    (hMass : ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      let row := fun z : SourceRGFixedMarkWord =>
        sourceRGFixedMarkWordWeight κ ρ (infraredScale T.native.shell 0) e z *
          ‖T.correctedSource (List.ofFn e) z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)‖
      Summable row ∧ (∑' z, row z) ≤ B * L ^ m)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (hX : ‖X‖ ≤ 1 / (2 * L * ((E.card : ℝ) + 1)))
    (n : ℕ) (a : Fin n → JetLeg) (hn : 2 ≤ n) :
    let J := Σ m : ℕ, Fin (m+1) → E
    Summable (fun z : J × (Fin n → Pt) =>
      ‖T.correctedSource (List.ofFn (Subtype.val ∘ z.1.2)) n a z.2 * ∏ i, X (z.1.2 i)‖) := by
  have hRadius : 0 < 2 * L * ((E.card : ℝ) + 1) := by positivity
  have hSmall : (E.card : ℝ) * ‖X‖ * L < 1 := by
    calc
      _ ≤ (E.card : ℝ) * (1 / (2 * L * ((E.card : ℝ) + 1))) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)) hL.le
      _ < 1 := by
        rw [mul_one_div, div_mul_eq_mul_div, div_lt_one hRadius]
        nlinarith only [hL, mul_nonneg (Nat.cast_nonneg E.card : (0 : ℝ) ≤ E.card) hL.le]
  exact orderedSourceSeed_weightedWords_summable_of_geometricMass T.correctedSource
    hκ hρ (by simpa only [infraredScale, pow_zero, div_one] using T.native.shell.dStar.property) hL.le (fun e => hMass (Nat.succ_pos _) e) X hSmall n a hn

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

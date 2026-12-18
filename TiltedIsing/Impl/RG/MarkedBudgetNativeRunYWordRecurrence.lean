-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalExterior
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSupportMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYRunningMajorant
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningWordRows
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution

/-! # The recurrence from the incoming word reserves -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped NNReal ENNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The native field identity in the successor follows from the
incoming word bound and ordinary Wick budget on a packed source disc. -/
theorem p8YNativeSignedReadout_succ_eq_orderedField_of_packedWordBound
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ c₁ cΓ Cp R B : ℝ} (hρ : 0 < ρ) (hCp : 0 < Cp) (hR : 0 < R) (hB : 0 ≤ B)
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hζ : T.prescription.normalization j ≠ 0)
    (hpoint : ∀ l v : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l v‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - v.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + v.1.2.order)))
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    {m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (α : Fin n → JetLeg)
    (x : Fin n → Pt) (radius : NNReal) (hr : 0 < radius) :
    let E := coefficientRgSourceTupleSupport e
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let P := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt cΓ / ρ
    let g := sourceRGPairing T.native T.shells j
    let N : SourceWord → Raw := fun v n a z => T.signedLatticeReadout j n a z v.get
    (D.input (P.state j).1 (P.state j).2).FiniteAt κ ρ s → U.FiniteAt κ ρ s →
    a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (c₁ / cΓ) / 2 * ((U.normAt κ ρ s).toReal + (Cp / c₁) * s * B) ≤ 1 / 2 →
    (E.card : ℝ) * (radius : ℝ) ≤ R / 2 →
    SourceRGOrdinaryWickWordBudget g (T.runningSourceInput j E) ρ s ζ radius →
    (∀ n b y, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native
        T.shells T.prescription T.compensated T.sourceField j A n b y) p 0 radius) →
    (∀ {q : ℕ}, q ≠ 0 → ∀ v : Fin q → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ v) ∧
      (∑' z, T.runningSourceWordRow j κ ρ v z) * R ^ q ≤ B) →
    T.signedLatticeReadout (j+1) n α x e =
      sourceRGRawNormalize ζ (orderedField g N (List.ofFn e)) n α x := by
  intro E s U P D ζ a τ g N hP hU hSelf hBranch hSmall hPack hOrd hIn hWord
  let G : JetKernelTreeShellControl g κ s c₁ cΓ := H.1.2.some
  have hAnalytic := hI.1.2.2.1
  have hRows {k q : ℕ} (c : JetKernelOneStepColorDatum (k+1)) (hq : q ≠ 0) (v : Fin q → E) :=
    T.runningSourceWickRows_summable_of_wordBudget j σ hσ hMarked hρ hCp.le G
      hpoint hU hAnalytic (fun hm e => (hWord hm e).1) c hq v
  obtain ⟨hS, hB'⟩ := T.runningSourceWickSupportMass_of_uniformWordBound j σ hσ hMarked
    hρ hCp hR hB G hpoint radius hPack hU hζ hSelf hBranch hSmall hAnalytic hWord
  exact p8YNativeSignedReadout_succ_eq_orderedField_of_countedWickMass T j H hs hρ hζ hI hP hU
    hr e α x hOrd (fun c hm e h π => hRows c hm e h π) hS hB' hIn

/-- The running-disc producer supplies the native recurrence for every
positive source word on the shell's common packed disc. -/
theorem p8YNativeReceivingRecurrence_of_runningDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {κ ρ c₁ cΓ Cp R B : ℝ} {r : Finset CoefficientRgEdge → NNReal}
    (hRun : P8RunningDisc T κ ρ R B r) (hρ : 0 < ρ) (hCp : 0 < Cp)
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hζ : T.prescription.normalization j ≠ 0)
    (hpoint : ∀ l v : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l v‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - v.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + v.1.2.order))) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let P := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt cΓ / ρ
    let g := sourceRGPairing T.native T.shells j
    let N : SourceWord → Raw := fun v n a z => T.signedLatticeReadout j n a z v.get
    (D.input (P.state j).1 (P.state j).2).FiniteAt κ ρ s → U.FiniteAt κ ρ s →
    a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (c₁ / cΓ) / 2 * ((U.normAt κ ρ s).toReal + (Cp / c₁) * s * ((7/6 : ℝ) ^ j * B)) ≤ 1 / 2 →
    (∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2) →
    (∀ E, SourceRGOrdinaryWickWordBudget g (T.runningSourceInput j E) ρ s ζ (r E)) →
    (P8YColorInductionInvariantAt T j κ ρ →
      ∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge),
      (fun n a x => T.signedLatticeReadout (j+1) n a x e) =
        sourceRGRawNormalize ζ (orderedField g N (List.ofFn e))) := by
  intro s U P D ζ a τ g N hP hU hSelf hBranch hSmall hPack hOrd hI m hm e
  obtain ⟨hR, hB, ⟨σ, _, hσ, hM⟩, hr, hAll⟩ := hRun
  obtain ⟨hIn, hWord⟩ := hAll j
  cases m with
  | zero => omega
  | succ m =>
    let E := coefficientRgSourceTupleSupport e
    have hB' : 0 ≤ (7 / 6 : ℝ)^j * B := by positivity
    funext n α x
    exact p8YNativeSignedReadout_succ_eq_orderedField_of_packedWordBound T j σ hσ
      (hM.trans_lt ENNReal.ofReal_lt_top) hρ hCp hR hB' H hs hζ hpoint hI e α x
      (r E) (hr E) hP hU hSelf hBranch hSmall (hPack E) (hOrd E) (hIn E) hWord

end TiltedIsing.Impl.RG

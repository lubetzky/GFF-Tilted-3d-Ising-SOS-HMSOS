-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorFourier
import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree

/-! # Recover the physical Y prefix from the full colour test -/

public section

namespace TiltedIsing.Impl.RG

open Classical Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

private theorem sourceRG_fourierRows_summable_of_discMass
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (K : Raw) (hMass : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖K z.1 z.2.1 z.2.2‖)
    {n : ℕ} (hn : 2 ≤ n) (he : Even n) (a : Fin n → Fin 4) (b : Fin n → JetMultiIndex)
    (q : Fin n → ℝ × ℝ) :
    Summable fun x => K n (fun t => (a t,b t)) x * jetSymbolPhase a q x := by
  obtain ⟨l, hl⟩ := he
  obtain ⟨k, hk⟩ : ∃ k, n = 2*k+2 := ⟨l-1, by omega⟩
  clear hl
  subst n
  have h := sourceRGRawRows_summable_of_discMass hκ hρ hs K hMass k (fun t => (a t,b t))
  have hPhase (x : Fin (2*k+2) → Pt) : ‖jetSymbolPhase a q x‖ ≤ 1 := by
    simp only [jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.norm_exp_I_mul_ofReal, le_refl]
  refine (summable_norm_iff.mpr h).of_norm_bounded (fun x => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hPhase x)

/-- Absolute spatial masses and the adapted colour tests provide the
one- and two-source Fourier portion of the physical prefix. Odd retained
degrees vanish by charge support. -/
theorem p8YPrefix_of_colorPairing_and_discMass (hT : T.IsMatched) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hPair : P8YColorAdaptedPairingAt T j) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let mass (K : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell j) 0 z *
        ‖K z.1 z.2.1 z.2.2‖
    (sourceRGActionSetoid T.native j).r (D.input (B.state j).1 (B.state j).2) V →
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    (∀ E : Finset CoefficientRgEdge, AnalyticAt ℂ (T.shellSource (E := E) j) 0) →
    (∀ {m : ℕ}, 0 < m → m ≤ 2 → ∀ e : Fin m → CoefficientRgEdge,
      let U := B.sourcePrepared j (List.ofFn e)
      let W : Raw := fun n α x => T.signedLatticeReadout j n α x e
      mass U ∧ mass W ∧ SourceRGRawExteriorField U ∧ SourceRGRawExteriorField W) →
    P8YPrefix T j := by
  intro B D V mass hAction hInput hShell hMass
  have hPaired := (p8YPhysical_state_of_isMatched T hT j).2
  have hValue (a b) : (B.paired j).value a b = (sourceRGPairing T.native T.shells j).value a b :=
    congrArg (fun g => g.value a b) hPaired
  refine ⟨hAction, hValue, hInput, hShell, ?_⟩
  intro m hm hm₂ e n hn a q hband L R
  obtain ⟨hU, hW, hUext, hWext⟩ := hMass hm hm₂ e
  let U := B.sourcePrepared j (List.ofFn e)
  let W : Raw := fun n α x => T.signedLatticeReadout j n α x e
  change mass U at hU
  change mass W at hW
  change SourceRGRawExteriorField U at hUext
  change SourceRGRawExteriorField W at hWext
  by_cases he : Even n
  · have hs : 0 < infraredScale T.native.shell j :=
      div_pos T.native.shell.dStar.property (by positivity)
    refine ⟨fun b => ⟨?_, ?_⟩, p8YPrepared_fourier_eq_native_of_colorPairing T j hPair
      hm e hn he a q hband⟩
    · exact sourceRG_fourierRows_summable_of_discMass hκ hρ hs U hU hn he a b q
    · exact sourceRG_fourierRows_summable_of_discMass hκ hρ hs W hW hn he a b q
  · have hL (b x) : L b x = 0 := by
      change U n (fun t => (a t,b t)) x * _ = 0
      rw [hUext.eq_zero_of_odd he, zero_mul]
    have hR (b x) : R b x = 0 := by
      change W n (fun t => (a t,b t)) x * _ = 0
      rw [hWext.eq_zero_of_odd he, zero_mul]
    refine ⟨fun b => ⟨?_, ?_⟩, ?_⟩
    · exact summable_zero.congr (fun x => (hL b x).symm)
    · exact summable_zero.congr (fun x => (hR b x).symm)
    · simp only [hL, hR, tsum_zero, zero_mul, Finset.sum_const_zero]

end TiltedIsing.Impl.RG

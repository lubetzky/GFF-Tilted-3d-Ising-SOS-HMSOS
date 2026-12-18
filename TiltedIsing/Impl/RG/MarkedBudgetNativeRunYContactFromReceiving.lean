-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonReceiving
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceProjectionTransport
import Mathlib.Tactic

/-! # The physical singleton contact from the common normalized receiving test -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The actual stored native singleton contact is the zero-frequency
test of its untrimmed field. The matched physical normalization
transports that test to the prescribed bilinear read. -/
theorem q8YRestore_of_normalizedReceivingPairing
    (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge)
    (hAnalytic : ∀ E n a x, AnalyticAt ℂ (fun A => T.runningSourceInput (j+1) E A n a x) 0) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let K := sourceRGRawNormalize (T.prescription.normalization j)
      (orderedField (B.paired j) (B.sourcePrepared j) [e])
    let W : Raw := fun n a x => T.signedLatticeReadout (j+1) n a x ![e]
    (∀ φ : JetLowFamily Real.pi 2,
      (∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) →
      (∑ α, ∑' x, K 2 α x * ∏ t, φ.jetValue t (α t) (x t)) =
        ∑ α, ∑' x, W 2 α x * ∏ t, φ.jetValue t (α t) (x t)) →
    ∀ i t, B.source (j+1) e i t =
      (1 + (B.history (j+1)).2)⁻¹ * B.bilinearRead j e i t := by
  intro B K W hPair i t
  have hs : 0 < infraredScale T.native.shell (j+1) :=
    div_pos T.native.shell.dStar.property (by positivity)
  have hZero : 0 ∈ jetAdaptedLowRegion T.native (j+1) := by
    change momentumNorm (T.native.A (0 : ℝ × ℝ)) ≤ 2 * infraredScale T.native.shell (j+1)
    rw [map_zero]
    simpa [momentumNorm] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le
  have hRead := congrFun (congrFun
    (sourceRGRawBilinearReadout_eq_of_fullLowPairing K W Real.pi_pos.le hZero hPair) i) t
  have hW :
      W = sourceRGRawOneSource
        (fun A : CoefficientRgFiniteSource {e} =>
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField (j+1) A)
        (fun _ => 1) := by
    funext n a x
    have h := q8RunningVacuumChild_eq_oneSource T (j+1) n e a x hAnalytic
    rw [T.runningVacuumChild_eq_maskedInput (j+1) (fun _ => True) a x ![e] hAnalytic] at h
    simpa only [W, Packet8NativeTrajectoryAt.signedLatticeReadout, ite_true] using h
  have hLocal : B.source (j+1) e i t = sourceRGRawBilinearReadout K i t := by
    have hSrc : B.source (j+1) e i t = packet8NativeRunYContact T (j+1) e i t :=
      packet8NativeRunY_source_succ T j e i t
    rw [hSrc, hRead, hW]
    rfl
  have hζ : 1 + (B.history (j+1)).2 = T.prescription.normalization j := by
    change 1 + KernelChart.z (B.state (j+1)).1 = _
    rw [(p8YPhysical_state_of_isMatched T hT (j+1)).1,
      T.nativeState_ratio_eq hT (j+1), T.prescription_normalization_eq]
  rw [hLocal, hζ, Item5PrimitivePrefix.bilinearRead, item5_bilinearSymbol_zero]
  let a : Fin 2 → JetLeg := ![(jetBlackLabel i, JetMultiIndex.zero), (jetWhiteLabel t, JetMultiIndex.zero)]
  have ha : (fun l => ((![jetBlackLabel i, jetWhiteLabel t] : Fin 2 → Fin 4) l, JetMultiIndex.zero)) = a := by
    funext l
    fin_cases l <;> rfl
  simp only [ha, sourceRGRawBilinearReadout, K, sourceRGRawNormalize, Nat.reduceDiv, pow_one, tsum_mul_left]
  congr 1
  exact ((Equiv.addRight (fun _ : Fin 2 => anchor e)).tsum_eq
    (orderedField (B.paired j) (B.sourcePrepared j) [e] 2 a)).symm

end TiltedIsing.Impl.RG

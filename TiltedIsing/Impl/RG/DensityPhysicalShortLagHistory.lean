-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedUnitDiscStep
public import TiltedIsing.Impl.RG.DensityShortLagHistory
public import TiltedIsing.Impl.RG.RouteBReferenceOrientedRun
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio
import Mathlib.Tactic

/-! # Matched histories in the physical and sampled-reference unit comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Lozenge Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1

/-- On the real C.3 slice, the real history mark controls the complex
differences. Positivity of the field product recovers the
reality of each native ratio from the successive products. -/
theorem packet8_nativeOrdinaryMark_complex_of_real
    (D : AdaptedInfraredCutoffData) (g : ℝ) (q z : ℕ → ℝ)
    (hQuartic : ∀ j, (packet7C3Quartic D g j).im = 0)
    (hField : ∀ j, 0 < (packet7C3Field D g j).re ∧ (packet7C3Field D g j).im = 0)
    (j : ℕ) :
    ‖packet7C3Quartic D g j - (q j : ℂ)‖ +
      ‖nativeStepRatio D g (j + 1) - (z (j + 1) : ℂ)‖ =
      |q j - (packet7C3Quartic D g j).re| + |z (j + 1) - (nativeStepRatio D g (j + 1)).re| := by
  have hRatio (n : ℕ) : (nativeStepRatio D g n).im = 0 := by
    have h := congrArg Complex.im (nativeField_succ D g n)
    simp only [nativeDivisor, (hField (n + 1)).2, Complex.mul_im, Complex.add_im, Complex.one_im,
      zero_add, (hField n).2, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hField n).1.ne'
  have hQCast : ((packet7C3Quartic D g j).re : ℂ) = packet7C3Quartic D g j :=
    Complex.ext rfl (by simp [hQuartic j])
  have hZCast : ((nativeStepRatio D g (j + 1)).re : ℂ) = nativeStepRatio D g (j + 1) :=
    Complex.ext rfl (by simp [hRatio (j + 1)])
  nth_rw 1 [← hQCast, ← hZCast]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm _ (q j), abs_sub_comm _ (z (j + 1))]

/-- The actual physical and oriented sampled histories differ at the
eighth rate once the matched quartic and outgoing field increments have
that rate. The incoming ratio uses the outgoing comparison one shell earlier. -/
theorem p8YPhysical_historyDifference_of_orientedMark
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ C L : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hO : O.UniformBounds C criticalHistoryExponent)
    (hd : O.dBeta ≤ d) (hHistory : T.history = O.flow.history)
    (hRatio : ∀ j, ‖(T.normalization.z j : ℂ)‖ ≤ 1 / 2)
    (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r,
      (((g : ℂ) / (packet7C3Parameters T.native).discriminant)^r •
        V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (hMark : ∀ j,
      ‖packet7C3Quartic T.native g j - (T.history.lambda j : ℂ)‖ +
        ‖nativeStepRatio T.native g (j + 1) - (T.normalization.z (j + 1) : ℂ)‖ ≤
        L * (2 : ℝ) ^ (-(j : ℝ) / 8)) :
    let X := routeBOrientedTaylorRun (movingNativeChart T.outer) b g c V hfin
    let Y := packet8NativeRunYPhysical T
    ∀ j, ‖(X.history j).1 - (Y.history j).1‖ +
        ‖(X.history j).2 - (Y.history j).2‖ + ‖X.outgoing j - Y.outgoing j‖ ≤
        (3 * (C * d) + L + L / decay (1/8)) * decay (1/8)^j := by
  intro X Y
  have hYRatio (j : ℕ) : ‖(Y.history j).2‖ ≤ 1 / 2 := by
    change ‖KernelChart.z (PhysicalT2BulkHistory.state (movingNativeChart T.outer)
      T.compensated j).1‖ ≤ _
    rw [T.nativeState_ratio_eq hT j]
    exact hRatio j
  have hQuad := packet8_shortLag_quadraticDifference_of_uniformFlowBounds T O hC hO hd
    hHistory X Y (fun _ => ⟨rfl, rfl⟩) hYRatio (p8YPhysical_quadratics_of_isMatched T hT)
  have hNext (j : ℕ) : (Y.history (j + 1)).2 = Y.outgoing j :=
    (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).2.2
  refine packet8_shortLag_historyDifference_of_marks X Y hL rfl
    (packet8NativeRunYPhysical_initialRatio T) (fun _ => rfl) hNext hQuad ?_
  intro j
  have hQuartic : (Y.history j).1.2.2 = (T.history.lambda j : ℂ) :=
    T.nativeState_quartic_eq hT j
  have hz : Y.outgoing j = (T.normalization.z (j + 1) : ℂ) := by
    change (packet8NativeRunY T).outgoing j = _
    rw [packet8NativeRunY_outgoing]
    change 1 + (T.normalization.z (j + 1) : ℂ) - 1 = _
    ring
  have hXQuartic : (X.history j).1.2.2 = packet7C3Quartic T.native g j := rfl
  have hXz : X.outgoing j = nativeStepRatio T.native g (j + 1) := rfl
  rw [hQuartic, hz, hXQuartic, hXz]
  exact hMark j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

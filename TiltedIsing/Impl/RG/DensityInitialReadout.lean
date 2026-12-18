-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The initial density readout of the corrected source -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

private theorem hasDerivAt_zero_of_positivePowers {f : ℂ → ℂ} (c : ℕ → ℂ)
    {R : ℝ≥0} (hR : 0 < R)
    (hSum : ∀ t : ℂ, ‖t‖ < (R : ℝ) → HasSum (fun m => c m * t ^ (m + 1)) (f t))
    (hAbs : ∀ t : ℂ, ‖t‖ < (R : ℝ) → Summable (fun m => ‖c m * t ^ (m + 1)‖)) :
    HasDerivAt f (c 0) 0 := by
  let r : ℝ≥0 := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : (r : ℝ) < (R : ℝ) := by
    dsimp [r]
    exact half_lt_self (by exact_mod_cast hR)
  let a : ℕ → ℂ
    | 0 => 0
    | m + 1 => c m
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hpNorm (m : ℕ) : ‖p m‖ = ‖a m‖ := by
    simp [p, FormalMultilinearSeries.ofScalars, norm_smul,
      ContinuousMultilinearMap.norm_mkPiAlgebraFin]
  have hMajor : Summable (fun m => ‖p m‖ * (r : ℝ) ^ m) := by
    apply (summable_nat_add_iff 1).mp
    simpa [hpNorm, a, norm_mul, norm_pow] using hAbs (r : ℂ) (by simpa using hrR)
  have hp : HasFPowerSeriesOnBall f p 0 (r : ℝ≥0∞) := by
    refine ⟨p.le_radius_of_summable hMajor, by exact_mod_cast hr, ?_⟩
    intro t ht
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at ht
    have htSum := hSum t (ht.trans hrR)
    have h : HasSum (fun m => a (m + 1) * t ^ (m + 1))
        (f t - ∑ i ∈ Finset.range 1, a i * t ^ i) := by
      simpa [a] using htSum
    have hFull : HasSum (fun m => a m * t ^ m) (f t) := (hasSum_nat_add_iff' 1).mp h
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
      using hFull
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, a] using hp.hasFPowerSeriesAt.hasDerivAt

/-- Differentiate the absolutely convergent Taylor reconstruction
along a finite-source direction. The tangent is its degree-one term. -/
theorem P188.Taylor.hasDerivAt_line {R : ℝ≥0}
    {W : (m : ℕ) → (Fin (m + 1) → CoefficientRgEdge) → ℂ}
    {G : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ}
    (hR : 0 < R) (hTaylor : P188.Taylor R W G) {E : Finset CoefficientRgEdge}
    (a : CoefficientRgFiniteSource E) :
    HasDerivAt (fun t : ℂ => G E (t • a))
      (coefficientRgSourceTaylorSum 1 (fun e => W 0 (fun i => (e i).val)) a) 0 := by
  let r : ℝ≥0 := R / (‖a‖₊ + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  let b (m : ℕ) := coefficientRgSourceTaylorSum (m + 1)
    (fun e => W m (fun i => (e i).val)) a
  have hSum (t : ℂ) (ht : ‖t‖ < (r : ℝ)) : HasSum (fun m => b m * t ^ (m + 1)) (G E (t • a)) := by
    have ha : ‖t • a‖ < (R : ℝ) := by
      rw [norm_smul]
      have hBound : ‖t‖ * (‖a‖ + 1) < (R : ℝ) := by
        apply (lt_div_iff₀ (by positivity : 0 < ‖a‖ + 1)).mp
        simpa only [r, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, coe_nnnorm] using ht
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg t)).trans_lt hBound
    refine (hTaylor.hasSum_orders (t • a) ha).congr_fun (fun m => ?_)
    simp only [b, coefficientRgSourceTaylorSum, Pi.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_mul, mul_assoc]
    apply Finset.sum_congr rfl
    intro e _
    ring
  exact hasDerivAt_zero_of_positivePowers b hr hSum (fun t ht => (hSum t ht).summable.norm)

/-- The selected corrected source is differentiable at zero in every
finite-source direction, as required for the physical contraction. -/
theorem Packet8NativeTrajectoryAt.sourceField_differentiableAt_zero_of_corrected
    {F : Weak51.Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {R : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    {E : Finset CoefficientRgEdge} (direction : CoefficientRgFiniteSource E) (n : ℕ)
    (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    DifferentiableAt ℂ (fun t : ℂ => T.sourceField (t • direction) n α z) 0 :=
  ((hT.2.2.2.1 n α z).hasDerivAt_line hR direction).differentiableAt

set_option backward.isDefEq.respectTransparency false in
/-- In every field degree, the shell-zero derivative at a singleton source
is the corrected word with that edge. -/
theorem Packet8NativeTrajectoryAt.initialSingleton_eq_correctedSource_of_P188
    {F : Weak51.Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {R : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    (e : CoefficientRgEdge) :
    sourceRGRawOneSource
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.sourceField (E := {e})) 0) (fun _ => 1) = T.correctedSource [e] := by
  classical
  let E : Finset CoefficientRgEdge := {e}
  let i : E := ⟨e, Finset.mem_singleton_self e⟩
  have : Subsingleton E := ⟨fun u v => Subtype.ext
    ((Finset.mem_singleton.mp u.property).trans (Finset.mem_singleton.mp v.property).symm)⟩
  let : Unique E := { default := i, uniq := fun _ => Subsingleton.elim _ _ }
  funext n α z
  let f : CoefficientRgFiniteSource E → ℂ := fun A => T.sourceField A n α z
  let direction : CoefficientRgFiniteSource E := fun _ => 1
  have hDerivative := ((hT.2.2.2.1 n α z).hasDerivAt_line hR direction).deriv
  change deriv (fun t : ℂ => f (t • direction)) 0 =
    coefficientRgSourceTaylorSum 1
      (fun e' : Fin 1 → E => T.correctedSource (List.ofFn (fun l => (e' l).val)) n α z)
      direction at hDerivative
  change deriv (fun t : ℂ => f (t • direction)) 0 = _
  rw [hDerivative, coefficientRgSourceTaylorSum, Fintype.sum_unique]
  simp only [direction, Finset.prod_const_one, mul_one, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- The initial diagonal density reads the corrected singleton's
degree-two coefficient. -/
theorem Packet8NativeTrajectoryAt.density_zero_eq_correctedSource_of_P188
    {F : Weak51.Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {R : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    (r : Fin 3) (ω : Fin 2) :
    T.density 0 r ω = ∑' z : Fin 2 → ℤ × ℤ,
      T.correctedSource [(0, r)] 2
        ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω, JetMultiIndex.zero)] z := by
  exact congrArg (fun U => sourceRGRawBilinearReadout U ω ω)
    (T.initialSingleton_eq_correctedSource_of_P188 hR hT (0, r))

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshRead
import TiltedIsing.Impl.Reference.SquareChartKineticJet
import TiltedIsing.Impl.Reference.C3SeedChiralKineticOrder
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Chirality and derivative factors in the quadratic mesh -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A diagonal probe of an ordinary pair restores the chart area, the
chiral exterior sign, and the multiplier on each differentiated field. -/
theorem nativePositionSourceProbe_pairJet_area
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (ℝ × ℝ)) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let p := adaptedMode T n
    let χ := decide (w = 1)
    (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a (nativeSourceProbe c L n w w) β dirs y =
      (((s * Q.sqrtDisc : ℝ) : ℂ) *
        (nativeOrdinaryJetMultiplier (β 0).2 (dirs 0) p *
          nativeOrdinaryJetMultiplier (β 1).2 (dirs 1) p)) *
        (if β 0 = (χ, true) ∧ β 1 = (χ, false) then twoPointFourierPhase p (y 1 - y 0)
         else if β 0 = (χ, false) ∧ β 1 = (χ, true) then -twoPointFourierPhase p (y 0 - y 1)
         else 0) := by
  intro c s T Q a p χ
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hT : 0 < T := mul_pos hs hL
  let X (i : Fin 2) := packet7C3RetainedPositionProbe c L T a (β i) (y i)
  let k := irEquiv c L (⟨n, hn⟩, w)
  let K := (basis (irDim c L)).coord {phiIdx k false, phiIdx k true}
  let F := if β 0 = (χ, true) ∧ β 1 = (χ, false) then twoPointFourierPhase p (y 1 - y 0)
    else if β 0 = (χ, false) ∧ β 1 = (χ, true) then -twoPointFourierPhase p (y 0 - y 1) else 0
  have hPair : (-((T : ℂ)^4)) * K (ExteriorAlgebra.ιMulti ℂ 2 X) = a⁻¹ ^ 2 * F := by
    dsimp only [K, X, k, F, χ, p]
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    simpa only [Matrix.vecTail, Function.comp_apply, show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl]
      using packet7C3RetainedPositionProbe_quadratic_chiral c L T hT a n hn w
        (β 0) (β 1) (y 0) (y 1)
  have ha : a⁻¹ ^ 2 = (s : ℂ)^3 * (Q.sqrtDisc : ℂ) := by
    simp only [a, Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity [Q.sqrtDisc_pos] : 0 ≤ s^3 * Q.sqrtDisc)]
    push_cast
    rfl
  have hProbe (V : Alg (irDim c L)) : nativeSourceProbe c L n w w V = -((L : ℂ)^2) * K V := by
    change n ∈ irModes c L at hn
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel, dite_eq_left hn]
    simp only [pairCoeff, Module.Basis.coord_apply, K, k, mul_neg, neg_mul]
  have hScale : (T : ℂ)^2 * (-((L : ℂ)^2)) = ((s : ℂ)^2)⁻¹ * (-((T : ℂ)^4)) := by
    simp only [T, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  have hArea : (T : ℂ)^2 * nativeSourceProbe c L n w w (ExteriorAlgebra.ιMulti ℂ 2 X) =
      ((s * Q.sqrtDisc : ℝ) : ℂ) * F := by
    rw [hProbe, ← mul_assoc, hScale, mul_assoc, hPair, ha, ← mul_assoc]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  unfold nativeOrdinaryLabelledRetainedRead
  rw [nativeSquareSourceProbe_retainedPairJet_eq_mul c L T a n hn w, ← mul_left_comm]
  change _ * ((T : ℂ)^2 * nativeSourceProbe c L n w w (ExteriorAlgebra.ιMulti ℂ 2 X)) = _
  rw [hArea]
  ring

end TiltedIsing.Impl.Reference.Packet7R1

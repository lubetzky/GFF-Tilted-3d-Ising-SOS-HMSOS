-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUV
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # The restored marked UV measures read the prepared finite-window coordinate -/

public section

open MeasureTheory Metric
open scoped BigOperators NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The marked depth-zero masked coordinate is the signed series of
restored pinned UV coefficients. Each order uses the actual cutoff,
and each chirality has its own initial calibration. The finite
mode support can depend on the slot and chirality. -/
theorem finiteWindowTransferUV_preparedMarkedCoord_hasSum_restored
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (M : Fin m → ℤˣ → (ℝ × ℝ) → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (N : ℕ) (hCut : (w.M : ℤ) = (N : ℤ)+k+1)
    (hTop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top N n)
    (hTopN : 1 ≤ N) (hSide : 1 ≤ packet7InitialRadius w.D / 2 * w.L)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))} (hS : S.Nonempty)
    (hMask : ∀ Y, (basis _).coord S (nativeReceivingLowModeProjection
      (packet7InitialRadius w.D) w.L 0 Y) = (basis _).coord S Y)
    (K : Fin m → ℤˣ → Finset (ℤ × ℤ)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let o : Fin S.card ⊕ Fin m := .inl ⟨0, Finset.card_pos.mpr hS⟩
    let b (i : Fin m) (χ : ℤˣ) :=
      packet7C3WardPeriodizedFourier w.D w.L (fun k =>
        M i χ k * packet9BareProfileFourier J (fun _ => 1) i χ k)
    let Z (i : Fin m) (χ : ℤˣ) := packet7C3WardSpatialProfile T (K i χ) (b i χ)
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let V (t : Fin m → ℂ) :=
      packet9PilotAmplitudeHistory w g J (fun i e => t i * M i e.2.2
        (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0
    let z := zAt w g 0
    (∀ i χ q, q ∉ K i χ → b i χ q = 0) →
    HasSum (fun r : ℕ => (1+z)⁻¹ ^ (S.card/2) * ∑ ω : Fin m → ℤˣ,
      (((g : ℂ) / (P.discriminant : ℂ))^r *
        ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
        (m.factorial : ℂ) * ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c w.L T a S β
          (fun i => Z i (ω i)) y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_restoreCoefficient T (nativeUVC3TopCoefficient T s hT hs top 0 N r
              (fun i => decide (ω i = 1)) β o)])
      (gmt20MixedDerivative (fun t => (basis _).coord S (nativeReceivingLowModeProjection c w.L 0
        (gmt20NativeShellInput P c w.L z (logNormalized (V t)))))) := by
  classical
  intro P c s T hs hT _ o b Z a V z hSupport
  let : Fact (0 < T) := ⟨hT⟩
  have hSum := finiteWindowTransferUV_preparedMarkedCoord_hasSum w g hm J M hR hg hN hVac hS hMask
  refine hSum.congr_fun fun r => ?_
  refine congrArg ((1+z)⁻¹ ^ (S.card/2) * ·) (Finset.sum_congr rfl fun ω _ => ?_)
  let : Nonempty (Fin (r+m)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := H T hT hSide
  have hu := packet7C3WardUVOrder_eq_restoredPairings (r := r) w.D (g : ℂ) w.L w.pos k hs hk
    top N hTopN hTop ω (fun i => K i (ω i)) (fun i => b i (ω i))
    (fun i => hSupport i (ω i)) S o hv.continuous hv.even
  dsimp only at hu
  rw [hCut]
  symm
  refine hu.trans ?_
  have hCal (i : Fin m) :
      (s : ℂ) * (w.L : ℂ)^2 /
        ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity w.D (g : ℂ) (ω i)) =
      ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹ := by
    rw [packet7C3WardInitialDensity_real]
    change _ = _
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hL' : (w.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.pos.ne'
    rw [show (T : ℂ) = (s : ℂ) * (w.L : ℂ) from Complex.ofReal_mul _ _]
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
    field_simp
    rw [packet9InitialDensity, mul_comm (packet7C3OutgoingDensity w.D g 0 (ω i))]
  dsimp only [c, P, s, T] at hCal
  simp_rw [hCal]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun β _ => ?_)
  have hFull := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
    T hT s hs hv.continuous top 0 N (fun i => decide (ω i = 1)) β o
  exact congrArg (fun μ => ∫ᵛ y, packet7C3WardRetainedTest c w.L T a S β
    (fun i => Z i (ω i)) y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) hFull

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

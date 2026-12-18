-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVRestored
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction

/-! # The one-mode specialization of the signed UV word series -/

public section

open MeasureTheory Metric
open scoped BigOperators NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- For ordered singleton Fourier profiles, the restored UV test is the
transfer word with no derivative labels. Each source contributes its
own Fourier coefficient with the same sign as the receiving character. -/
theorem finiteWindowTransferUV_singletonPair_eq_word
    (w : Window) {m : ℕ}
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (β : Fin u.card → Bool × Bool) (q : Fin m → ℤ × ℤ) (b : Fin m → ℂ)
    (U : VectorMeasure ((Fin u.card ⊕ Fin m) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let J (i : Fin m) := packet7C3WardSpatialProfile T {q i} (fun _ => b i)
    (∫ᵛ y, packet7C3WardRetainedTest c w.L T a u β J y
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) =
      (∏ i, b i) * (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q U) := by
  intro c T hT a J
  let : Fact (0 < T) := hT
  have hPhase (k : ℤ × ℤ) (x : ℝ × ℝ) :
      referenceUV_densityPhase T (-k) (referenceUV_toSquareTorus T x) =
        (finiteWindowTransferCharacter T x k)⁻¹ := by
    rw [referenceUV_densityPhase_toSquareTorus, finiteWindowTransferCharacter_inv_eq_fourier]
    simp only [referenceDensityTorusDifferencePhase, packet7C3WardPeriodicMode, dot,
      Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    congr 1 <;> ring
  rw [finiteWindowTransferWord_coord, ← referenceTorus_vectorIntegral_const_mul]
  apply congrArg (fun F : (Fin u.card ⊕ Fin m → ℝ × ℝ) → ℂ =>
    ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U])
  funext y
  simp only [packet7C3WardRetainedTest, J, packet7C3WardSpatialProfile, Finset.sum_singleton,
    Finset.prod_mul_distrib, hPhase, nativeOrdinaryLabelledRetainedRead, List.map_nil,
    nativeOrdinaryOccurrenceJet_nil, Function.comp_apply]
  ring

/-- The marked physical finite-cutoff seed, restricted to one transfer
per mark, reads as the signed order series of incoming transfer words. -/
theorem finiteWindowTransferUV_preparedMarkedCoord_hasSum_words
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
    (q : Fin m → ℤ × ℤ) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let o : Fin S.card ⊕ Fin m := .inl ⟨0, Finset.card_pos.mpr hS⟩
    let b (i : Fin m) (χ : ℤˣ) :=
      packet7C3WardPeriodizedFourier w.D w.L (fun p =>
        M i χ p * packet9BareProfileFourier J (fun _ => 1) i χ p)
    let V (t : Fin m → ℂ) :=
      packet9PilotAmplitudeHistory w g J (fun i e => t i * M i e.2.2
        (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0
    let z := zAt w g 0
    (∀ i χ p, p ≠ q i → b i χ p = 0) →
    HasSum (fun r : ℕ => (1+z)⁻¹ ^ (S.card/2) * ∑ ω : Fin m → ℤˣ,
      (((g : ℂ) / (P.discriminant : ℂ))^r *
        ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
        (m.factorial : ℂ) * ∑ β, (∏ i, b i (ω i) (q i)) *
          (basis _).coord S (finiteWindowTransferWord w β (fun _ => []) q
            (nativeUVC3TopCoefficient T s hT hs top 0 N r
              (fun i => decide (ω i = 1)) β o)))
      (gmt20MixedDerivative (fun t => (basis _).coord S (nativeReceivingLowModeProjection c w.L 0
        (gmt20NativeShellInput P c w.L z (logNormalized (V t)))))) := by
  classical
  intro P c s T hs hT _ o b V z hSupport
  have H := finiteWindowTransferUV_preparedMarkedCoord_hasSum_restored
    w g hm J M hR hg hN hVac k hk top N hCut hTop hTopN hSide hS hMask
      (fun i _ => {q i}) (fun i χ p hp => hSupport i χ p (by simpa using hp))
  refine H.congr_fun fun r => ?_
  dsimp only
  refine congrArg ((1+z)⁻¹ ^ (S.card/2) * ·) (Finset.sum_congr rfl fun ω _ => ?_)
  apply congrArg (fun x : ℂ =>
    (((g : ℂ) / (P.discriminant : ℂ))^r *
      ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      (m.factorial : ℂ) * x)
  refine Finset.sum_congr rfl fun β _ => ?_
  simpa only [packet7C3WardRetainedTest, packet7C3WardSpatialProfile, Finset.sum_singleton] using
    (finiteWindowTransferUV_singletonPair_eq_word w S β q (fun i => b i (ω i) (q i))
      (nativeUVC3TopCoefficient T s hT hs top 0 N r
        (fun i => decide (ω i = 1)) β o)).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

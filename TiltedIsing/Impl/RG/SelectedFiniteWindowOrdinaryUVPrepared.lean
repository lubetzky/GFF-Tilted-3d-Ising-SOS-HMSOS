-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUV
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVRestart
import all TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient

/-! # The ordinary masked UV seed on the physical finite window -/

public section

open MeasureTheory Metric
open scoped BigOperators NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem pilotAmplitudeHistory_zero_at_uv {m : ℕ}
    (w : Window) (g : ℝ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    packet9PilotAmplitudeHistory w g J 0 0 =
      gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian g w.L w.M := by
  simp [packet9PilotAmplitudeHistory, packet9PilotUVModeWeight, gmt20NativeUVWeight]

private theorem wardUnmarked_order_sum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (r : ℕ)
    (b : Fin 0 → ℤˣ → (ℤ × ℤ) → ℂ) :
    (∑ ω : Fin 0 → ℤˣ, packet7C3WardUVOrder D g L N r ω (fun i => b i (ω i)) S) =
      wardOrdinaryOrder D g L N S r := by
  rw [wardOrdinaryOrder_eq_emptyWord, Fintype.sum_unique]
  apply congrArg₂ (fun ω f => packet7C3WardUVOrder D g L N r ω f S)
  · exact funext fun i => i.elim0
  · exact funext fun i => i.elim0

private theorem finiteWindowOrdinaryUV_logCoord_hasSum
    (w : Window) (g : ℝ) {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))} (hS : S.Nonempty) :
    HasSum (fun r : ℕ => wardOrdinaryOrder w.D g w.L w.M S r)
      ((basis _).coord S (logNormalized (gmt20NativeUVWeight (packet7C3Parameters w.D)
        packet7C3UVProfile (packet7InitialRadius w.D) packet7Gaussian g w.L w.M))) := by
  let J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := Fin.elim0
  let M : Fin 0 → ℤˣ → (ℝ × ℝ) → ℂ := Fin.elim0
  obtain ⟨_, hSum⟩ := finiteWindowTransferUV_logCoord_hasSum w g J M hR hg hN hVac hS
  let A (t : Fin 0 → ℂ) (i : Fin 0) (e : PilotEntry w) :=
    t i * M i e.2.2 ((packet7C3Parameters w.D).modeMomentum w.L e.2.1.val -
      (packet7C3Parameters w.D).modeMomentum w.L e.1.val)
  let X := gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
    (packet7InitialRadius w.D) packet7Gaussian g w.L w.M
  let read (t : Fin 0 → ℂ) := (basis _).coord S (logNormalized (packet9PilotAmplitudeHistory w g J (A t) 0))
  have hRead : read = (fun _ => (basis _).coord S (logNormalized X)) := by
    funext t
    have ha : A t = 0 := funext fun i => i.elim0
    unfold read
    rw [ha, pilotAmplitudeHistory_zero_at_uv w g J]
  let B (i : Fin 0) (χ : ℤˣ) := packet7C3WardPeriodizedFourier w.D w.L
    (fun k => M i χ k * packet9BareProfileFourier J (fun _ => 1) i χ k)
  change HasSum (fun r : ℕ => ∑ ω : Fin 0 → ℤˣ,
    packet7C3WardUVOrder w.D g w.L w.M r ω (fun i => B i (ω i)) S)
    (gmt20MixedDerivative read) at hSum
  have hEmpty : gmt20MixedDerivative read = (basis _).coord S (logNormalized X) := by
    rw [hRead, gmt20MixedDerivative, iteratedFDeriv_zero_apply]
  rw [hEmpty] at hSum
  exact hSum.congr_fun fun r => (wardUnmarked_order_sum w.D g w.L w.M S r B).symm

/-- At depth zero the ordinary masked vertex has the restored signed
UV coefficients of positive order, plus the scale-zero kinetic
subtraction. Both terms are divided by the same actual field factor. -/
theorem finiteWindowOrdinaryUV_preparedCoord_hasSum_restored
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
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
      (packet7InitialRadius w.D) w.L 0 Y) = (basis _).coord S Y) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let pin : Fin S.card ⊕ Fin 0 := .inl ⟨0, Finset.card_pos.mpr hS⟩
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let z := zAt w g 0
    let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
      (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
    HasSum (fun r : ℕ => (1+z)⁻¹ ^ (S.card/2) * if r = 0 then -(basis _).coord S K else
      (((g : ℂ) / (P.discriminant : ℂ))^r) * ∑ β, ∫ᵛ y,
        packet7C3WardRetainedTest c w.L T a S β (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T
            (nativeUVC3TopCoefficient T s hT hs top 0 N r Fin.elim0 β pin)])
      ((basis _).coord S (nativeReceivingLowModeProjection c w.L 0
        (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g J 0 0))))) := by
  classical
  intro P c s T hs hT _ pin a z K
  let : Fact (0 < T) := ⟨hT⟩
  have hSum := finiteWindowOrdinaryUV_logCoord_hasSum w g hR hg hN hVac hS
  have hK := hasSum_ite_eq (0 : ℕ) ((basis _).coord S K)
  rw [hMask, pilotAmplitudeHistory_zero_at_uv, gmt20NativeShellInput, coord_rescaleEven, map_sub]
  refine ((hSum.sub hK).mul_left ((1+z)⁻¹ ^ (S.card/2))).congr_fun fun r => ?_
  by_cases hr : r = 0
  · subst r
    simp [wardOrdinaryOrder_zero]
  · simp only [hr, ite_false, sub_zero]
    congr 1
    rw [wardOrdinaryOrder_eq_emptyWord, hCut]
    obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
    have hv := H T hT hSide
    have he := ordinaryUVOrder_eq_restored (Nat.pos_of_ne_zero hr) w.D g w.L w.pos k hs hk top N
      hTopN hTop S pin hv.continuous hv.even
    rw [he]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun β _ => ?_)
    let : Nonempty (Fin (r+0)) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
    have hFull := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
      T hT s hs hv.continuous top 0 N Fin.elim0 β pin
    exact congrArg (fun μ => ∫ᵛ y, packet7C3WardRetainedTest c w.L T a S β
      (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) hFull.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatMarkedSeedWords
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedEmptyCoordinate
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedEmptyCoordinate

/-! # The full receiving mask of the bare marked seed -/

public section

open Filter MeasureTheory Set
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The even positive coordinates of the marked UV probe determine the
whole signed receiving read. The remaining coordinates vanish by the
mode mask, field parity or the vacuum normalization. -/
theorem finiteWindowBareMarkedVertex_hasSum_of_evenCoordinates
    (w : Window) (g : ℝ) {m : ℕ} (q : Fin m → ℤ × ℤ)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (A : Fin m → PilotEntry w → ℂ)
    (V : ∀ f : {f : ℕ // Even f ∧ 0 < f}, (Fin f.val → Bool × Bool) → VM f.val m)
    (hVac : scalarPart (packet9PilotAmplitudeHistory w g J 0 0) ≠ 0) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L 0
    let X (t : Fin m → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g 0)
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) 0))
    let μ (u : Finset (Fin (4*irDim c w.L))) := gmt20MixedDerivative
      (fun t => (basis _).coord u (Q (X t)))
    (∀ u (hu : u.Nonempty) (he : Even u.card),
      (∀ Y, (basis _).coord u (Q Y) = (basis _).coord u Y) →
      (∑ β, (basis _).coord u
        (finiteWindowTransferWord w β (fun _ => []) q (V ⟨u.card,he,Finset.card_pos.mpr hu⟩ β))) = μ u) →
    ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
      (Q (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        q (finiteWindowBareMarkedVertex V p)))) (μ u) := by
  classical
  intro c Q X μ hRead u
  let b := basis (irDim c w.L)
  let z (p : SelectedScalarInputWord) := finiteWindowTransferWord w (Prod.fst ∘ p.2)
    (selectedPlaneDirections ∘ p.2) q (finiteWindowBareMarkedVertex V p)
  have hProj (Y : Alg (irDim c w.L)) : b.coord u (Q Y) =
      (∏ i ∈ u, if blockMode i ∈ lowShellModes c w.L 0 then (1:ℂ) else 0) * b.coord u Y := by
    simp only [b, Q, nativeReceivingLowModeProjection_eq, Module.Basis.coord_apply, repr_torus]
  by_cases hMask : ∀ i ∈ u, blockMode i ∈ lowShellModes c w.L 0
  · have hM (Y : Alg (irDim c w.L)) : b.coord u (Q Y) = b.coord u Y := by
      rw [hProj, Finset.prod_eq_one (fun i hi => if_pos (hMask i hi)), one_mul]
    have hZero (hCard : ∀ p : SelectedScalarInputWord, u.card ≠ p.1.val) (hμ : μ u = 0) :
        HasSum (fun p : SelectedScalarInputWord => b.coord u (Q (z p))) (μ u) := by
      rw [hμ]
      refine hasSum_zero.congr_fun fun p => ?_
      rw [hM]
      exact finiteWindowTransferWord_coord_eq_zero_of_card_ne w _ _ q _ u (hCard p)
    by_cases hu : u.Nonempty
    · by_cases he : Even u.card
      · exact finiteWindowBareMarkedVertex_hasSum_of_coordinate w q V u hu he hM (μ u)
          (hRead u hu he hM)
      · have hOdd : Odd u.card := Nat.not_even_iff_odd.mp he
        apply hZero (fun p h => he (h ▸ p.1.property.1)) _
        exact finiteWindow_preparedCoordinateJet_odd w g J A id 0 u hOdd
    · have hempty : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      subst u
      apply hZero (fun p => ne_of_lt p.1.property.2) _
      let α (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) := t i * A i e
      let V₀ (t : Fin m → ℂ) := packet9PilotAmplitudeHistory w g J (α t) 0
      have hα : AnalyticAt ℂ α 0 := AnalyticAt.pi fun i => AnalyticAt.pi fun e =>
        ((ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt _).mul analyticAt_const
      have hα0 : α 0 = 0 := by ext i e; simp [α]
      have hv0 : scalarPart (V₀ 0) ≠ 0 := by simpa only [V₀, hα0] using hVac
      have hA := packet9PilotUVModeWeight_algCoordsAnalytic w g J (fun e : PilotEntry w => e) ∅
      have hv : AnalyticAt ℂ (fun t => scalarPart (V₀ t)) 0 := by
        rw [← hα0] at hA
        exact hA.comp hα
      have hFun : (fun t => b.coord ∅ (Q (X t))) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hv.continuousAt.eventually_ne hv0] with t ht
        change scalarPart (Q (X t)) = 0
        rw [nativeReceivingLowModeProjection_scalarPart]
        exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _
          (logNormalized (V₀ t)) (scalarPart_logNormalized ht)
      change gmt20MixedDerivative (fun t => b.coord ∅ (Q (X t))) = 0
      unfold gmt20MixedDerivative
      rw [(hFun.iteratedFDeriv (𝕜 := ℂ) m).eq_of_nhds]
      exact iteratedFDeriv_zeroCoordinate id
  · push_neg at hMask
    obtain ⟨i,hi,hm⟩ := hMask
    have hOff (Y : Alg (irDim c w.L)) : b.coord u (Q Y) = 0 := by
      rw [hProj, Finset.prod_eq_zero hi (by simp [hm]), zero_mul]
    have hμ : μ u = 0 := by
      have hFun : (fun t => b.coord u (Q (X t))) = fun _ => 0 := funext fun t => hOff (X t)
      change gmt20MixedDerivative (fun t => b.coord u (Q (X t))) = 0
      rw [hFun]
      exact iteratedFDeriv_zeroCoordinate id
    rw [hμ]
    exact hasSum_zero.congr_fun fun p => hOff (z p)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

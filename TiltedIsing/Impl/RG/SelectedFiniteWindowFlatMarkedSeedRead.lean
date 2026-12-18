-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVGrouped
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedExteriorProbe
import TiltedIsing.Impl.RG.ReferenceRunFourSource

/-! # Calibrated marked UV seed on the exterior transfer probe -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- One period from the flat profile and one from the amplitude cut
cancel the inverse area in the marked UV read. At each pilot entry
the cut selects exactly its specified integer transfer. -/
theorem packet8_finiteWindow_flatTransferUV_coefficients
    (w : Window) {m : ℕ} (q : Fin m → ℤ × ℤ) (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → Bool → ℂ) (hB : ∀ i, packet8ProfileFourier B (packet8UVTransfer w.D w.L (q i)) = 1) :
    let p := packet8UVTransfer w.D w.L
    let K (i : Fin m) (χ : Bool) := a i χ • ((w.L : ℂ) • B)
    let M (i : Fin m) (_ : ℤˣ) (k : ℝ × ℝ) : ℂ := if k = p (q i) then w.L else 0
    (∀ i χ k, packet7C3WardPeriodizedFourier w.D w.L
      (fun k => M i χ k * packet9BareProfileFourier K (fun _ => 1) i χ k) k =
        if k = q i then a i (decide (χ = 1)) else 0) ∧
    (∀ i (e : PilotEntry w), M i e.2.2 ((packet7C3Parameters w.D).modeMomentum w.L e.2.1.val -
      (packet7C3Parameters w.D).modeMomentum w.L e.1.val) =
      if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) := by
  classical
  intro p K M
  let P := packet7C3Parameters w.D
  have hInj : Function.Injective p := by
    intro k l h
    have hscale : 2 * Real.pi / w.L ≠ 0 := (div_pos (by positivity) w.pos).ne'
    have he := congrArg P.chartInv h
    change P.chartInv (P.chart _) = P.chartInv (P.chart _) at he
    rw [P.chartInv_chart, P.chartInv_chart] at he
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hscale (congrArg Prod.fst he))
      (by exact_mod_cast mul_left_cancel₀ hscale (congrArg Prod.snd he))
  constructor
  · intro i χ k
    have hp : P.chart (packet7C3WardPeriodicMode w.L k) = p k := rfl
    unfold packet7C3WardPeriodizedFourier
    rw [show packet7C3Parameters w.D = P from rfl, hp]
    by_cases hk : k = q i
    · subst k
      have hb : packet8ProfileBase B (fun _ => 1) χ (p (q i)) = 1 := by
        simpa only [packet8ProfileBase, packet8ProfileFourier, inv_one, one_mul] using hB i
      change ((w.L : ℂ)^2)⁻¹ * (M i χ (p (q i)) *
        packet8ProfileBase (K i (decide (χ = 1))) (fun _ => 1) χ (p (q i))) = _
      simp only [M, K, ite_true, packet8ProfileBase_smul, hb, mul_one]
      field_simp [Complex.ofReal_ne_zero.mpr w.pos.ne']
      <;> ring
    · simp [M, hInj.eq_iff, hk]
  · intro i e
    rw [packet9_modeMomentum_sub]
    change (if p (e.2.1.val - e.1.val) = p (q i) then (w.L : ℂ) else 0) = _
    simp only [hInj.eq_iff]

/-- The calibrated marked UV table, summed setwise before testing, reads
the actual prepared flat probe on a nonempty invariant coordinate.
The chirality weights are applied to the UV rows before the signed sum. -/
theorem finiteWindowTransferUV_flatMarkedCoord_of_setwise
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (q : Fin m → ℤ × ℤ) (B : 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin m → Bool → ℂ)
    (hB : ∀ i, packet8ProfileFourier B (packet8UVTransfer w.D w.L (q i)) = 1)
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
    (V : (Fin S.card → Bool × Bool) → VM S.card m) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let hf := Finset.card_pos.mpr hS
    let K (i : Fin m) (χ : Bool) := a i χ • ((w.L : ℂ) • B)
    let b (i : Fin m) (χ : ℤˣ) := a i (decide (χ = 1))
    let row (β : Fin S.card → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
      finiteWindowMarkedUVRow w g top N hf b β i.1 i.2
    let A (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) :=
      t i * if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
    (∀ (β : Fin S.card → Bool × Bool) (r : ℕ) (ω : Fin m → ℤˣ), IsFiniteMeasure (nativeUVC3TopCoefficient T s hT hs top 0 N r
      (fun i => decide (ω i = 1)) β (.inl ⟨0,hf⟩)).variation) →
    (∀ β, (∑' i, (row β i).variation univ) ≠ ⊤) →
    (∀ β F, MeasurableSet F → HasSum (fun i => row β i F) (V β F)) →
    (∑ β, (basis _).coord S (finiteWindowTransferWord w β (fun _ => []) q (V β))) =
      gmt20MixedDerivative (fun t => (basis _).coord S (nativeReceivingLowModeProjection c w.L 0
        (gmt20NativeShellInput P c w.L (zAt w g 0)
          (logNormalized (packet9PilotAmplitudeHistory w g K (A t) 0))))) := by
  classical
  intro P c s T hs hT _ hf K b row A hFin hMass hV
  let M (i : Fin m) (_ : ℤˣ) (p : ℝ × ℝ) : ℂ :=
    if p = packet8UVTransfer w.D w.L (q i) then w.L else 0
  obtain ⟨hCoeff,hAmp⟩ := packet8_finiteWindow_flatTransferUV_coefficients w q B a hB
  obtain ⟨W,_,hW,hRead⟩ := finiteWindowTransferUV_groupedMarkedCoord_of_mass w g hm K M
    hR hg hN hVac k hk top N hCut hTop hTopN hSide hS hMask q b hCoeff hFin hMass
  have hEq : W = V := by
    funext β
    ext F hF
    exact (hW β F hF).unique (hV β F hF)
  have hInput (t : Fin m → ℂ) :
      (fun i (e : PilotEntry w) => t i * M i e.2.2
        (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) = A t := by
    funext i e
    exact congrArg (t i * ·) (hAmp i e)
  rw [hEq] at hRead
  let test (t : Fin m → ℂ) (G : Fin m → PilotEntry w → ℂ) :=
    (basis (irDim c w.L)).coord S (nativeReceivingLowModeProjection c w.L 0
      (gmt20NativeShellInput P c w.L (zAt w g 0)
        (logNormalized (packet9PilotAmplitudeHistory w g K G 0))))
  have hTest : (fun t => test t (fun i e => t i * M i e.2.2
      (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val))) = fun t => test t (A t) :=
    funext fun t => congrArg (test t) (hInput t)
  change _ = gmt20MixedDerivative (fun t => test t (A t))
  rw [← hTest]
  exact hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

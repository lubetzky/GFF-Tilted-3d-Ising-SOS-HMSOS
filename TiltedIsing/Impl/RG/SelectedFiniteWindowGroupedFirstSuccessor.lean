-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstPreparedRows
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Signed Taylor reconstruction of the grouped one-source successor -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The marked vertex and the positive retained cut at one logarithmic order. -/
abbrev FiniteWindowFirstCutIndex (r : ℕ) :=
  Σ _ : Fin (r+1), FiniteWindowGroupedCutIndex r

/-- The grouped cuts for a single ordered source give the signed Taylor
branches and restored contacts on the actual outgoing receiving mask. -/
theorem finiteWindowGroupedFirstSuccessor_hasSum_of_incoming
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    [Fact (0 < (R/2)*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (q : Fin 1 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (s : Fin 2) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (τ : ℝ) (hτ : 0 < τ) (E : ℕ → ℝ) (hE : Summable E) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
    let D := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
    let F (r : ℕ) (t : Fin 2 → ℂ) := ζ⁻¹ ^ (u.card/2) *
      b.coord u (stepLogCoefficient C (substitute (X t)) (r+1))
    let I := Σ r, FiniteWindowFirstCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.2.1 i).2)
    let ν (p : I) := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
    let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (d p)
      (K p).degree_even (K p).degree_pos (show 1 ≤ 2 by decide)
    let G := nativePositionTrimGeometryT T R hR
    let B := Σ p : I, (trim p).Branch ⊕ Unit
    let row (p : B) := finiteWindowOneMarkTrimBranch (trim p.1) G ζ (ν p.1) p.2
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ A, b.coord u (Q' A) = b.coord u A) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 1 → IsFiniteMeasure (U f n β χ).variation) →
    (∀ r (i h : Fin (r+1)) v, HasSum (fun p => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (fun _ => i) h p)))
      (b.coord v (Q (Function.update (fun _ : Fin (r+1) => X 0) i D h)))) →
    (∀ᶠ t : Fin 2 → ℂ in 𝓝 0, scalarPart (V t j) ≠ 0 ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute (X t)) n)‖)) →
    (∀ r, AnalyticOnNhd ℂ (F r) (ball 0 τ)) →
    (∀ r t, t ∈ ball 0 τ → ‖F r t‖ ≤ E r) →
    nativeJetFamilyMass (fun p => (K p).degree) T κ ρ R R d ν < ⊤ →
    nativeJetFamilyMass (fun p : B => (K p.1).degree) T κ ρ (R/2) (R/2)
      (fun p => (row p).1) (fun p => (row p).2) < ⊤ →
    HasSum (fun p : B => b.coord u (finiteWindowTransferWord w (K p.1).colors (row p).1 q (row p).2))
      (fderiv ℂ (fun t => b.coord u (Q' (gmt20NativeShellInput P c w.L (zAt w g (j+1))
        (logNormalized (V t (j+1)))))) 0 (Pi.single s 1)) := by
  intro c T P z ζ C b Q Q' V X D F I K d ν trim G B row
    hNeutral hMask hV hRows hVac hAn hBound hMass hBatch
  have hc : 0 < c := by
    have hh := packet7InitialRadius_half_pos w.D
    change 0 < c/2 at hh
    linarith
  have hMask₀ (A : Alg (irDim c w.L)) : b.coord u (Q A) = b.coord u A := by
    rw [← hMask (Q A)]
    change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
      (nativeReceivingLowModeProjection c w.L j A)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
  let (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ hR
      (K p).degree_pos (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hMass)
  have hDirs (p : I) (l : Fin (K p).degree) : (d p l).length ≤ 2 :=
    PlaneContract.selectedPlaneDirections_length_le_two
      ((p.2.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  have hPostDirs (p : B) (l : Fin (K p.1).degree) : ((row p).1 l).length ≤ 2 := by
    rcases p with ⟨p, t | t⟩
    · exact PlaneContract.receiverCap (trim p) (hDirs p) t l
    · simp [row, finiteWindowOneMarkTrimBranch]
  have hWeight (p : I) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν p).variation) < ⊤ := by
    have hp := (ENNReal.le_tsum p).trans_lt hMass
    change nativeJetMass T κ ρ R R (d p) (ν p) < ⊤ at hp
    rw [nativeJetMass] at hp
    exact ENNReal.lt_top_of_mul_ne_top_right hp.ne (by positivity)
  have hBranch (p : I) (t : (trim p).Branch) :
      IsFiniteMeasure ((trim p).measure G (ν p) t).variation :=
    NativePositionTrim.measure_isFiniteMeasure_T (trim p) t (K p).degree_pos T κ R hR hκ
      (ν p) (hWeight p)
  have hEach (r : ℕ) (i : Fin (r+1)) :
      finiteWindowGroupedCutMass w g j κ ρ R R U col (fun _ => i) < ⊤ := by
    have h : (∑' n, ∑' p : FiniteWindowFirstCutIndex n,
        nativeJetMass T κ ρ R R (d ⟨n,p⟩) (ν ⟨n,p⟩)) < ⊤ := by
      unfold nativeJetFamilyMass at hMass
      rwa [ENNReal.tsum_sigma'] at hMass
    have hr := (ENNReal.le_tsum r).trans_lt h
    unfold FiniteWindowFirstCutIndex at hr
    rw [ENNReal.tsum_sigma'] at hr
    exact (ENNReal.le_tsum i).trans_lt hr
  exact finiteWindowFirstPreparedRows_hasSum_of_logOrders w g J a j s q u hu κ ρ R hκ hρ hR
    τ hτ E hE (I := FiniteWindowFirstCutIndex) (fun p : I => (K p).degree)
    (fun p => (K p).degree_pos) (fun p => (K p).colors) d trim ν
    hMask hNeutral hVac hAn hBound hWeight hBranch hPostDirs hBatch hDirs hMass
    (fun r => finiteWindowGroupedFirstLogOrder_hasSum_of_incoming w g j r hj κ ρ R hκ.le hρ hR
      U col q J a hreg s u hu hNeutral hMask₀ hV (hRows r) (hEach r))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMixedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedPreparedRows
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Signed reconstruction in the mixed prepared successor -/

public section

open Filter MeasureTheory Metric
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The ordered pair of source vertices, the input tuple and its positive cut. -/
abbrev FiniteWindowMixedCutIndex (r : ℕ) :=
  (Σ _ : Fin (r+1) × Fin (r+1), FiniteWindowGroupedCutIndex r)

/-- The divided mixed rows reconstruct the actual outgoing jet from the
incoming grouped transfer reads. The total pretrim mass is over these
same cuts and the outgoing ratio is the ratio of the same window. -/
theorem finiteWindowGroupedMixedSuccessor_hasSum_of_incoming
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (τ : ℝ) (hτ : 0 < τ) (E : ℕ → ℝ) (hE : Summable E) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
    let L (r : ℕ) (t : Fin 2 → ℂ) := b.coord u (stepLogCoefficient C (substitute (X t)) (r+1))
    let alloc {r : ℕ} (v : Fin (r+1) × Fin (r+1)) : Fin 2 → Fin (r+1) := ![v.2,v.1]
    let K (p : Σ r, FiniteWindowMixedCutIndex r) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let d (p : Σ r, FiniteWindowMixedCutIndex r) :=
      (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.2.1 i).2)
    let ν (p : Σ r, FiniteWindowMixedCutIndex r) :=
      finiteWindowGroupedCutMeasure w g j U col (alloc p.2.1) p.2.2.1 p.2.2.2
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ A, b.coord u (Q' A) = b.coord u A) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 2 → IsFiniteMeasure (U f n β χ).variation) →
    (∀ r i l h v, HasSum (fun p => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (alloc (i,l)) h p)))
      (b.coord v (Q (finiteWindowGroupedMixedVertex (r+1) X i l h)))) →
    (∀ᶠ t : Fin 2 → ℂ in 𝓝 0, scalarPart (V t j) ≠ 0 ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute (X t)) n)‖)) →
    (∀ r, AnalyticOnNhd ℂ (L r) (ball 0 τ)) →
    (∀ r t, t ∈ ball 0 τ → ‖(1+z')⁻¹ ^ (u.card/2) * L r t‖ ≤ E r) →
    nativeJetFamilyMass (fun p => (K p).degree) T κ ρ R R d ν < ⊤ →
    HasSum (fun p => b.coord u (finiteWindowTransferWord w (K p).colors (d p) q
      ((1+z')⁻¹ ^ ((K p).degree/2) • ν p)))
      (gmt20MixedDerivative (fun t => b.coord u (Q'
        (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1))))))) := by
  intro c T P z z' C b Q Q' V X L alloc K d ν
    hNeutral hMask hV hRows hVac hAn hBound hMass
  have hc : 0 < c := by
    have hh := packet7InitialRadius_half_pos w.D
    change 0 < c/2 at hh
    linarith
  have hMask₀ (A : Alg (irDim c w.L)) : b.coord u (Q A) = b.coord u A := by
    rw [← hMask (Q A)]
    change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
      (nativeReceivingLowModeProjection c w.L j A)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
  let I := Σ r, FiniteWindowMixedCutIndex r
  letI (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR
      (K p).degree_pos (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hMass)
  have hDirs (p : I) (l : Fin (K p).degree) : (d p l).length ≤ 2 :=
    PlaneContract.selectedPlaneDirections_length_le_two
      ((p.2.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  have hEach (r : ℕ) (i l : Fin (r+1)) :
      finiteWindowGroupedCutMass w g j κ ρ R R U col (alloc (i,l)) < ⊤ := by
    have h : (∑' n, ∑' p : FiniteWindowMixedCutIndex n,
        nativeJetMass T κ ρ R R (d ⟨n,p⟩) (ν ⟨n,p⟩)) < ⊤ := by
      unfold nativeJetFamilyMass at hMass
      rwa [ENNReal.tsum_sigma'] at hMass
    have hr := (ENNReal.le_tsum r).trans_lt h
    unfold FiniteWindowMixedCutIndex at hr
    rw [ENNReal.tsum_sigma'] at hr
    exact (ENNReal.le_tsum (i,l)).trans_lt hr
  have hOrder (r : ℕ) : HasSum (fun p : FiniteWindowMixedCutIndex r =>
      b.coord u (finiteWindowTransferWord w (K ⟨r,p⟩).colors (d ⟨r,p⟩) q (ν ⟨r,p⟩)))
      (gmt20MixedDerivative (L r)) := by
    have h := finiteWindowGroupedMixedAllocation_hasSum_of_incoming w g j κ ρ R hκ hρ hR U col q
      u hu (finiteWindowGroupedMixedVertex (r+1) X) hNeutral hMask₀ hV (hRows r) (hEach r)
    have he := finiteWindowGroupedMixedVertex_logOrder_eq w g j (r+1) hj J a hreg (b.coord u)
    exact he.symm ▸ h
  exact finiteWindowMixedPreparedRows_hasSum_of_logOrders w g J a j q u hu κ ρ R hκ hρ hR
    τ hτ E hE (I := FiniteWindowMixedCutIndex) (fun p : I => (K p).degree) (fun p => (K p).colors)
    d ν hMask hVac hAn hBound hDirs hMass hOrder

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

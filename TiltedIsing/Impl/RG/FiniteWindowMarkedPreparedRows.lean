-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPreparedSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFieldDivision

/-! # The signed receiving series at the next shell -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal SchwartzMap Topology

open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The signed logarithmic orders sum to the prepared successor coordinate
in the outgoing field units. For two or more sources, every positive
even field degree uses the keep branch. -/
theorem packet9MarkedPreparedRows_hasSum_of_logOrders
    (w : Window) (g : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) (q : Fin m → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (τ : ℝ) (hτ : 0 < τ) (E : ℕ → ℝ) (hE : Summable E)
    {I : ℕ → Type} (f : (Σ r, I r) → ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VM (f i) m) [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*w.L
    let V (t : Fin m → ℂ) (k : ℕ) := packet9PilotAmplitudeHistory w g J
      (fun i e => t i * a i e) k
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let X (t : Fin m → ℂ) := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (V t j)))
    let Q := nativeReceivingLowModeProjection c w.L (j+1)
    let read := (basis _).coord u
    let L (r : ℕ) (t : Fin m → ℂ) := read (stepLogCoefficient C (X t) (r+1))
    (∀ A, read (Q A) = read A) →
    (∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (V t j) ≠ 0 ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (X t) n)‖)) →
    (∀ r, AnalyticOnNhd ℂ (L r) (ball 0 τ)) →
    (∀ r t, t ∈ ball 0 τ → ‖ζ⁻¹ ^ (u.card/2) * L r t‖ ≤ E r) →
    (∀ i l, (dirs i l).length ≤ 2) →
    nativeJetFamilyMass f T κ ρ R R dirs U < ⊤ →
    (∀ r, HasSum (fun i : I r => read (finiteWindowTransferWord w (β ⟨r,i⟩) (dirs ⟨r,i⟩) q
      (U ⟨r,i⟩))) (gmt20MixedDerivative (L r))) →
    HasSum (fun i => read (finiteWindowTransferWord w (β i) (dirs i) q
      (ζ⁻¹ ^ (f i/2) • U i)))
      (gmt20MixedDerivative (fun t =>
        read (Q (gmt20NativeShellInput P c w.L (zAt w g (j+1)) (logNormalized (V t (j+1))))))) := by
  intro c P T V z ζ C X Q read L hMask hVac hAn hBound hDirs hMass hOrders
  let scale := ζ⁻¹ ^ (u.card/2)
  let F (r : ℕ) (t : Fin m → ℂ) := scale * L r t
  let target := gmt20MixedDerivative (fun t =>
    read (Q (gmt20NativeShellInput P c w.L (zAt w g (j+1)) (logNormalized (V t (j+1))))))
  let raw (i : Σ r, I r) := read (finiteWindowTransferWord w (β i) (dirs i) q (U i))
  have hFa (r : ℕ) : AnalyticOnNhd ℂ (F r) (ball 0 τ) :=
    fun t ht => analyticAt_const.mul (hAn r t ht)
  have hMain : HasSum (fun r => gmt20MixedDerivative (F r)) target :=
    packet9MarkedPreparedCoord_hasSum_of_ballEnvelope
      w g (by omega : 0 < m) J a j u hu τ hτ E hE hMask hVac hFa hBound
  have hDeriv (r : ℕ) : gmt20MixedDerivative (F r) = scale * gmt20MixedDerivative (L r) := by
    have hSmooth : ContDiffAt ℂ m (L r) 0 :=
      (hAn r 0 (mem_ball_self hτ)).contDiffAt
    unfold gmt20MixedDerivative
    change iteratedFDeriv ℂ m (fun t => scale • L r t) 0 _ =
      scale • iteratedFDeriv ℂ m (L r) 0 _
    exact DFunLike.congr_fun (iteratedFDeriv_const_smul_apply' (a := scale) hSmooth) _
  obtain ⟨bound, hBoundSum, hReadBound⟩ :=
    finiteWindowTransferWord_coord_envelope_of_mass w f κ ρ R R hκ hρ hR u hu
      β dirs hDirs U hMass
  have hAbs : Summable raw :=
    (tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum (hReadBound q)).trans_lt hBoundSum).ne).of_norm
  have hAll : HasSum (fun i => scale * raw i) target :=
    (hMain.congr_fun fun r => (hDeriv r).symm).sigma_of_hasSum
      (fun r => (hOrders r).mul_left scale) (hAbs.mul_left scale)
  exact hAll.congr_fun fun i =>
    finiteWindowTransferWord_coord_fieldDivision w (β i) (dirs i) q ζ (U i) u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

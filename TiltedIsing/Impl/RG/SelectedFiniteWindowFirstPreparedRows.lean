-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstPreparedSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedTrimSeries

/-! # The complete one-source Taylor batch at the next receiving mask -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The one-source prepared successor reads as the full batch of
localized branches and their contact atoms. The logarithmic order
identities are applied before Taylor localization and field division. -/
theorem finiteWindowFirstPreparedRows_hasSum_of_logOrders
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j : ℕ) (s : Fin 2) (q : Fin 1 → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (κ ρ R : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    [Fact (0 < (R/2)*(packet7InitialRadius w.D / 2*w.L))]
    (τ : ℝ) (hτ : 0 < τ) (E : ℕ → ℝ) (hE : Summable E)
    {I : ℕ → Type} (f : (Σ r, I r) → ℕ) (hf : ∀ i, 0 < f i)
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 1 (dirs i))
    (U : ∀ i, VM (f i) 1) [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*w.L
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let V (t : Fin 2 → ℂ) (k : ℕ) := packet9PilotAmplitudeHistory w g J
      (fun i e => t i * a i e) k
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let X (t : Fin 2 → ℂ) := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (V t j)))
    let Q := nativeReceivingLowModeProjection c w.L (j+1)
    let read := (basis _).coord u
    let L (r : ℕ) (t : Fin 2 → ℂ) := read (stepLogCoefficient C (X t) (r+1))
    let F (r : ℕ) (t : Fin 2 → ℂ) := ζ⁻¹ ^ (u.card/2) * L r t
    let G := nativePositionTrimGeometryT T R hR
    let B := Σ i : (Σ r, I r), (trim i).Branch ⊕ Unit
    let branch (b : B) := finiteWindowOneMarkTrimBranch (trim b.1) G ζ (U b.1) b.2
    let d (b : B) := (branch b).1
    let W (b : B) := (branch b).2
    (∀ A, read (Q A) = read A) →
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ᶠ t : Fin 2 → ℂ in 𝓝 0, scalarPart (V t j) ≠ 0 ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (X t) n)‖)) →
    (∀ r, AnalyticOnNhd ℂ (F r) (ball 0 τ)) →
    (∀ r t, t ∈ ball 0 τ → ‖F r t‖ ≤ E r) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U i).variation) < ⊤) →
    (∀ i b, IsFiniteMeasure ((trim i).measure G (U i) b).variation) →
    (∀ b l, (d b l).length ≤ 2) →
    nativeJetFamilyMass (fun b : B => f b.1) T κ ρ (R/2) (R/2) d W < ⊤ →
    (∀ i l, (dirs i l).length ≤ 2) →
    nativeJetFamilyMass f T κ ρ R R dirs U < ⊤ →
    (∀ r, HasSum (fun i : I r => read (finiteWindowTransferWord w (β ⟨r,i⟩) (dirs ⟨r,i⟩) q
      (U ⟨r,i⟩))) (fderiv ℂ (L r) 0 (Pi.single s 1))) →
    HasSum (fun b : B => read (finiteWindowTransferWord w (β b.1) (d b) q (W b)))
      (fderiv ℂ (fun t =>
        read (Q (gmt20NativeShellInput P c w.L (zAt w g (j+1)) (logNormalized (V t (j+1)))))) 0
          (Pi.single s 1)) := by
  intro c P T _ V z ζ C X Q read L F G B branch d W
    hMask hNeutral hVac hAn hBound hU hBranch hd hBatch hDirs hMass hOrders
  let scale := ζ⁻¹ ^ (u.card/2)
  let direction : Fin 2 → ℂ := Pi.single s 1
  let target := fderiv ℂ (fun t =>
    read (Q (gmt20NativeShellInput P c w.L (zAt w g (j+1)) (logNormalized (V t (j+1)))))) 0 direction
  let raw (i : Σ r, I r) := read (finiteWindowTransferWord w (β i) (dirs i) q (U i))
  have hMain : HasSum (fun r => fderiv ℂ (F r) 0 direction) target :=
    finiteWindowAmplitudeFirstPreparedCoord_hasSum_of_ballEnvelope
      w g J a j direction u hu τ hτ E hE hMask hVac hAn hBound
  have hDeriv (r : ℕ) : fderiv ℂ (F r) 0 direction = scale * fderiv ℂ (L r) 0 direction := by
    change fderiv ℂ (scale • L r) 0 direction = _
    rw [fderiv_const_smul_field]
    rfl
  obtain ⟨bound, hBoundSum, hReadBound⟩ :=
    finiteWindowTransferWord_coord_envelope_of_mass w f κ ρ R R hκ.le hρ hR u hu
      β dirs hDirs U hMass
  have hAbs : Summable raw :=
    (tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum (hReadBound q)).trans_lt hBoundSum).ne).of_norm
  have hAll : HasSum (fun i => scale * raw i) target :=
    (hMain.congr_fun fun r => (hDeriv r).symm).sigma_of_hasSum
      (fun r => (hOrders r).mul_left scale) (hAbs.mul_left scale)
  exact finiteWindowOneMarkTrim_hasSum_of_raw_and_mass hf w g j κ ρ R hκ hρ hR
    β dirs trim U q u hu target hNeutral hU hBranch hd hBatch hAll

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

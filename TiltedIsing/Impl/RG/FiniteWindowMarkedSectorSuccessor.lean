-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorSeed
public import TiltedIsing.Impl.RG.FiniteWindowMarkedPreparedCutoff
import TiltedIsing.Impl.RG.FiniteWindowMarkedKeepSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Signed coordinate reads of the ordered keep successor -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The signed receiving table built from the higher-source keep cuts reads the
actual next prepared amplitude. A cutoff-independent choice of word fibres is
identified by uniqueness of the signed setwise sums. -/
theorem P267FlatPreparedJetsUpTo.keepSuccessor_hasSum_of_signedRows
    {w : Window} {g : ℝ} {j cap : ℕ} {m : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267FlatPreparedJetsUpTo w g j cap U a) (hm : 2 ≤ m) (hc : m ≤ cap)
    (hj : j < jointStop w)
    (κ ρ aIn : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (haIn : 0 < aIn)
    (col : Fin m → Fin 3) (v : ∀ q : SectorWord m, VM q.1 m)
    (e : (Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (he : (∑' p, e p) < ⊤)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hU : ∀ f n β χ, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n β χ).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let ν := packet9MarkedPreparedRawAtRatio w.D w.L j z col U
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ aIn →
    (∀ p : Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r, nativeJetMass T κ aIn R R
      ((finiteWindowGroupedCut p.2.2.1 p.2.2.2).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2))
      (ν p) ≤ e p) →
    packet9MarkedPreparedSignedRows col (zAt w g (j+1)) ν v →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z)
      (substitute (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (q : Fin m → ℤ × ℤ),
      (∀ i, packet8ProfileFourier B (P.chart (packet7C3WardPeriodicMode w.L (q i))) = 1) →
      let K (i : Fin m) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
      let A (i : Fin m) (e : PilotEntry w) := if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
      ScalarHistoryRegularity w g (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
      ∀ u, u.Nonempty →
        (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
          ∏ l, finiteWindowTransferCharacter T x (q l)) →
        (∀ X, b.coord u (Q' X) = b.coord u X) →
        HasSum (fun p : SelectedScalarInputWord => b.coord u
          (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q (v ⟨p.1.val,p.2,col⟩)))
          (gmt20MixedDerivative (fun t => b.coord u (Q' (gmt20NativeShellInput P c w.L (zAt w g (j+1))
            (logNormalized (packet9PilotAmplitudeHistory w g K (fun l e => t l * A l e) (j+1))))))) := by
  intro c T R P z ζ ν Q' b hDiv hPrice hSigned hLog B q hB K A hReg u hu hTransfer hMask
  let Q := nativeReceivingLowModeProjection c w.L j
  let X (t : Fin m → ℂ) := gmt20NativeShellInput P c w.L z
    (logNormalized (packet9PilotAmplitudeHistory w g K (fun l e => t l * A l e) j))
  let L : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun e => A i e • ContinuousLinearMap.proj i
  have hL (t : Fin m → ℂ) : L t = fun i e => t i * A i e := by
    ext i e
    exact mul_comm _ _
  have hPrepared := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g K j
    (packet9PilotAmplitudeHistory_algCoordsAnalytic w g K hReg j hj.le)
    (packet9PilotAmplitudeVacuum_ne_zero w g K hReg j hj.le)
  have hX u : AnalyticAt ℂ (fun t => b.coord u (X t)) 0 := by
    have hA := (hPrepared u).comp_of_eq (L.analyticAt 0) L.map_zero
    convert hA using 1
    ext t
    rw [Function.comp_apply, hL]
  have hRead (n : ℕ) (σ : Fin n → Fin m) (hσ : StrictMono σ) u :
      HasSum (fun p : SelectedScalarInputWord => b.coord u (Q
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ)))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0 (fun i => Pi.single (σ i) 1)) := by
    have hn : n ≤ m := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective σ hσ.injective
    letI (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val n p.2 (col ∘ σ)).variation :=
      hU _ _ _ _ p.1.property.1 p.1.property.2 hn
    exact finiteWindow_preparedTransferWord_hasSum_of_conserving w g K (fun _ _ => (w.L : ℂ))
      q σ j hj.le hReg hModes (fun p : SelectedScalarInputWord => p.1.val)
      (fun p => p.1.property.1) (fun p => p.1.property.2) (fun p => Prod.fst ∘ p.2)
      (fun p => selectedPlaneDirections ∘ p.2) (fun p => U p.1.val n p.2 (col ∘ σ))
      (h.hasSum_restricted hj.le hc B col q hB hReg n σ hσ) u
  obtain ⟨τ, hτ, E, hE, hVac, hEnv⟩ :=
    finiteWindowPreparedDividedLogOrder_ballEnvelope_of_zeroVacuumSummable w g K A j hj hReg hLog
  obtain ⟨v', hSigned', _, hOut⟩ := packet9MarkedKeepSuccessorWords_of_sectorJets
    w g j κ ρ aIn hκ hρ haIn hm U col hU e he hDiv hPrice
  have hs : packet9MarkedPreparedSignedRows col (zAt w g (j+1)) ν v' := hSigned'
  have hEq : v' = v := by
    funext y
    apply VectorMeasure.ext
    intro F hF
    exact (hs y F hF).unique (hSigned y F hF)
  subst v'
  exact (hOut q K A hX hRead hVac u hu hTransfer hMask τ hτ (E u) (hE u)
    (fun r => (hEnv r u).1) (fun r => (hEnv r u).2)).congr_fun
    (fun _ => (hMask _).symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

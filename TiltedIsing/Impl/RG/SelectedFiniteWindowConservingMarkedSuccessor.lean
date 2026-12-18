-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowConservingUnaryAllocation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedPreparedCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorIterated
import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeRestriction
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Signed successor reads on the prepared marked tables -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem hasSum_preparedRead {I A : Type*} (row : I → A)
    (read projected : A → ℂ) (derivative : ℂ)
    (hRead : ∀ x, projected x = read x)
    (hSum : HasSum (fun i => projected (row i)) derivative) :
    HasSum (fun i => read (row i)) derivative :=
  hSum.congr_fun fun i => (hRead (row i)).symm

private theorem unaryDerivative_of_restriction (f : (Fin 2 → ℂ) → ℂ)
    (d : ℂ) (h : iteratedFDeriv ℂ 1 f 0 (fun _ => Pi.single 0 1) = d) :
    fderiv ℂ f 0 (Pi.single 0 1) = d :=
  (iteratedFDeriv_one_apply (𝕜 := ℂ) (f := f) (x := 0)
    (fun _ => Pi.single (0 : Fin 2) (1 : ℂ))).symm.trans h

private theorem mixedSigned_unique (col : Fin 2 → Fin 3) (z : ℂ)
    (ν : ∀ p : Σ r, FiniteWindowMixedCutIndex r, VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree 2)
    (u v : ∀ q : SectorWord 2, VM q.1 2)
    (hu : finiteWindowMixedPreparedSignedRows col z ν u) (hv : finiteWindowMixedPreparedSignedRows col z ν v) :
    u = v := funext fun q => VectorMeasure.ext fun F hF => (hu q F hF).unique (hv q F hF)

/-- The setwise grouped two-mark table has the signed read of the
actual flat-profile successor. The incoming allocations are supplied
by the ordered sector jets of the current prepared state. -/
theorem P267ConservingSectorJetsAt.mixedSuccessor_hasSum_of_signedRows
    {w : Window} {g : ℝ} {j : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267ConservingSectorJetsAt w g j U a) (hj : j ≤ jointStop w)
    (κ ρ aIn : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (haIn : 0 < aIn)
    (col : Fin 2 → Fin 3) (v : ∀ q : SectorWord 2, VM q.1 2)
    (e : (Σ r, FiniteWindowMixedCutIndex r) → ℝ≥0∞) (he : (∑' p, e p) < ⊤)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hU : ∀ f m β χ, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β χ).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let ν := finiteWindowMixedPreparedRawAtRatio w.D w.L j z col U
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ aIn →
    (∀ p : Σ r, FiniteWindowMixedCutIndex r, nativeJetMass T κ aIn R R
      ((finiteWindowGroupedCut p.2.2.1 p.2.2.2).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2))
      (ν p) ≤ e p) →
    finiteWindowMixedPreparedSignedRows col (zAt w g (j+1)) ν v →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z)
      (substitute (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (q : Fin 2 → ℤ × ℤ),
      (∀ i, packet8ProfileFourier B (P.chart (packet7C3WardPeriodicMode w.L (q i))) = 1) →
      let K (i : Fin 2) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
      let A (i : Fin 2) (e : PilotEntry w) := if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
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
  obtain ⟨v',hSigned',_,hRead⟩ := finiteWindowGroupedMixedSuccessorWords_of_incoming_and_vacuumPrefix
    w g j κ ρ aIn hκ hρ haIn U col hU e he hDiv hPrice hLog
  have hSignedV' : finiteWindowMixedPreparedSignedRows col (zAt w g (j+1)) ν v' := hSigned'
  have heq := mixedSigned_unique col (zAt w g (j+1)) ν v' v hSignedV' hSigned
  have hVac (d : ℕ) (hd : d ≤ j) := packet9PilotAmplitudeVacuum_ne_zero w g K hReg d (hd.trans hj)
  have hIncoming (r : ℕ) := h.hasSum_allocated hj (r+1) hModes hU B col q hB hReg
  have hProjected := hRead q K A hVac hIncoming u hu hTransfer hMask
  subst v
  let rows (p : SelectedScalarInputWord) :=
    finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q (v' ⟨p.1.val,p.2,col⟩)
  exact hasSum_preparedRead rows (b.coord u) (fun x => b.coord u (Q' x)) _ hMask hProjected

open MarkedSuccessor

private theorem unaryMarkedDerivative_restrict
    (w : Window) (g : ℝ) (j : ℕ) (hj : j ≤ jointStop w)
    (a : Fin 3 → Bool → ℂ) (col : Fin 1 → Fin 3) (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (q : Fin 1 → ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let K (_ : Fin 2) (χ : Bool) := a (col 0) χ • ((w.L : ℂ) • B)
    let A (_ : Fin 2) (e : PilotEntry w) := if e.2.1.val - e.1.val = q 0 then (w.L : ℂ) else 0
    let prep := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
    let read (X) := b.coord u (Q (prep (logNormalized X)))
    ScalarHistoryRegularity w g (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
    fderiv ℂ (fun t : Fin 2 → ℂ => read (packet9PilotAmplitudeHistory w g K (fun l e => t l * A l e) j))
      0 (Pi.single 0 1) =
      gmt20MixedDerivative (fun t : Fin 1 → ℂ => read (packet9PilotAmplitudeHistory w g
        (fun i χ => a (col i) χ • ((w.L : ℂ) • B))
        (fun l e => t l * if e.2.1.val - e.1.val = q l then (w.L : ℂ) else 0) j)) := by
  intro c Q b K A prep read hReg
  classical
  let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun e => A i e • ContinuousLinearMap.proj i
  have hL (t : Fin 2 → ℂ) : L t = fun i e => t i * A i e := by ext i e; exact mul_comm _ _
  have hAna := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g K j
    (packet9PilotAmplitudeHistory_algCoordsAnalytic w g K hReg j hj)
    (packet9PilotAmplitudeVacuum_ne_zero w g K hReg j hj)
  have hComp := ((packet9PilotCoordsLinearMap Q.toLinearMap hAna) u).comp_of_eq
    (L.analyticAt 0) L.map_zero
  let f (t : Fin 2 → ℂ) := read (packet9PilotAmplitudeHistory w g K (fun l e => t l * A l e) j)
  have hf : f = fun t => read (packet9PilotAmplitudeHistory w g K (L t) j) := by
    funext t
    rw [hL]
  have hX : AnalyticAt ℂ f 0 := hf ▸ hComp
  let σ (_ : Fin 1) : Fin 2 := 0
  have hDeriv := finiteWindowPartialAmplitudeJet_eq_restricted w g j K A σ
    (fun i l _ => Subsingleton.elim i l) (fun X => b.coord u (Q X)) (by exact hX)
  have hK : K ∘ σ = fun (i : Fin 1) χ => a (col i) χ • ((w.L : ℂ) • B) := by
    funext i χ
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  have hA (i : Fin 1) (e : PilotEntry w) : A (σ i) e =
      if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0 := by
    rw [show i = 0 from Subsingleton.elim _ _]
  have hResult := unaryDerivative_of_restriction f _ hDeriv
  simpa only [hK,hA] using hResult

/-- The divided and trimmed one-mark table, including its restored
contacts, reads the actual prepared successor restricted to one slot.
The ordinary and marked inputs are read on the preceding signed state. -/
theorem P267ConservingSectorJetsAt.unarySuccessor_hasSum_of_signedRows
    {w : Window} {g : ℝ} {j : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267ConservingSectorJetsAt w g j U a) (hj : j < jointStop w)
    (κ ρ aIn : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (haIn : 0 < aIn)
    (col : Fin 1 → Fin 3) (v : ∀ q : SectorWord 1, VM q.1 1)
    (e : Cut → ℝ≥0∞) (he : (∑' p, e p) < ⊤)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hU : ∀ f m β χ, Even f → 0 < f → m ≤ 1 → IsFiniteMeasure (U f m β χ).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
    let G := selectedTorusGeometryAtRatio w.D z j w.L
    let H := nativePositionTrimGeometryT T R hR
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    ‖ζ⁻¹‖ ≤ 2 → ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ aIn →
    (∀ p, nativeJetMass T κ aIn R R ((cut p).directions (inputDirs p)) (raw G U col p) ≤ e p) →
    (∀ y F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {y} =>
      (cast (congrArg (fun q : SectorWord 1 => VM q.1 1) p.property) (row G H ζ U col p.val)) F) (v y F)) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z)
      (substitute (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (q : Fin 1 → ℤ × ℤ),
      packet8ProfileFourier B (P.chart (packet7C3WardPeriodicMode w.L (q 0))) = 1 →
      let K (_ : Fin 2) (χ : Bool) := a (col 0) χ • ((w.L : ℂ) • B)
      let A (_ : Fin 2) (e : PilotEntry w) := if e.2.1.val - e.1.val = q 0 then (w.L : ℂ) else 0
      ScalarHistoryRegularity w g (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
      ∀ u, u.Nonempty →
        (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
          ∏ l, finiteWindowTransferCharacter T x (q l)) →
        (∀ X, b.coord u (Q' X) = b.coord u X) →
        HasSum (fun p : SelectedScalarInputWord => b.coord u
          (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q (v ⟨p.1.val,p.2,col⟩)))
          (gmt20MixedDerivative (fun t : Fin 1 → ℂ => b.coord u (Q' (gmt20NativeShellInput P c w.L (zAt w g (j+1))
            (logNormalized (packet9PilotAmplitudeHistory w g
              (fun i χ => a (col i) χ • ((w.L : ℂ) • B))
              (fun l e => t l * if e.2.1.val - e.1.val = q l then (w.L : ℂ) else 0) (j+1))))))) := by
  intro c T R hR P z ζ G H Q' b hInv hDiv hPrice hSigned hLog B q hB K A hReg u hu hTransfer hMask
  classical
  have hVac (d : ℕ) (hd : d ≤ j) := packet9PilotAmplitudeVacuum_ne_zero w g K hReg d (hd.trans hj.le)
  have hRead := physicalWords_hasSum_of_signedCuts_and_vacuumPrefix w g j κ ρ aIn hκ hρ haIn U col e he v
    hInv hDiv hPrice hU hLog hSigned q u hu K A 0 hVac hTransfer hMask
    (fun r => h.hasSum_unaryAllocated hj.le (r+1) hModes hU B col q hB 0 hReg)
  have hDeriv := unaryMarkedDerivative_restrict w g (j+1) hj a col B q u hReg
  let rows (p : SelectedScalarInputWord) :=
    finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q (v ⟨p.1.val,p.2,col⟩)
  have hUnmasked := hasSum_preparedRead rows (b.coord u) (fun x => b.coord u (Q' x)) _ hMask hRead
  exact hDeriv ▸ hUnmasked

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

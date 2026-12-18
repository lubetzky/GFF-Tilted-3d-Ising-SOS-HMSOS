-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalFlatMarkedSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeRestriction
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Conserving prepared jets up to a prescribed source order -/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Signed conserving reads on the original ordered source slots, including the
empty restriction. The source cap and the word table precede the Fourier probes. -/
@[expose] noncomputable def P267FlatPreparedJetsUpTo
    (w : Window) (g : ℝ) (j cap : ℕ) (U : SelectedPlaneWords)
    (a : Fin 3 → Bool → ℂ) : Prop :=
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let Q := nativeReceivingLowModeProjection c w.L j
  let b := basis (irDim c w.L)
  let prep := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
  let K {n : ℕ} (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin n → Fin 3)
      (i : Fin n) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
  ∀ (n : ℕ), n ≤ cap → ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ))
      (col : Fin n → Fin 3) (q : Fin n → ℤ × ℤ),
      (∀ i, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
        (packet7C3WardPeriodicMode w.L (q i))) = 1) →
      ∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q l)) →
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          q (U p.1.val n p.2 col)))
        (gmt20MixedDerivative (fun t : Fin n → ℂ => b.coord u (Q (prep (logNormalized
          (packet9PilotAmplitudeHistory w g (K B col)
            (fun i e => t i * if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) j))))))

/-- Use the signed setwise UV sums in the positive marked sectors
and the compensated ordinary UV read in the empty restriction. -/
theorem P267FlatPreparedJetsUpTo.of_markedUVSetwise_and_ordinaryRead
    (w : Window) (g : ℝ) (cap : ℕ) (U : SelectedPlaneWords) (a : Fin 3 → Bool → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    (hSide : 1 ≤ packet7InitialRadius w.D/2*w.L) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L 0
    let b := basis (irDim c w.L)
    let P := packet7C3Parameters w.D
    let F := {f : ℕ // Even f ∧ 0 < f}
    (∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
      logNormalized (packet9PilotAmplitudeHistory w g J 0 0) = ordinary w g 0 w.L) →
    (∀ u, HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (U p.1.val 0 p.2 Fin.elim0))))
      (b.coord u (Q (gmt20NativeShellInput P c w.L (zAt w g 0) (ordinary w g 0 w.L))))) →
    (∀ n, 0 < n → n ≤ cap → ∀ col : Fin n → Fin 3,
      ∃ (k : ℤ) (top : NativeUVC3TopDilation) (N : ℕ)
        (V : ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val n),
        (2 : ℝ)^k ≤ c/2 ∧ (w.M : ℤ) = (N : ℤ)+k+1 ∧ 1 ≤ N ∧
        (∀ p, P.uvCutoff w.L ((N : ℤ)+k+1) p = nativeUVC3TopCutoff (c/2*w.L) top N p) ∧
        let row (f : F) (β : Fin f.val → Bool × Bool) (p : ℕ × (Fin n → ℤˣ)) :=
          finiteWindowMarkedUVRow w g top N f.property.2 (fun i χ => a (col i) (decide (χ = 1))) β p.1 p.2
        (∀ f β, (∑' p, (row f β p).variation univ) ≠ ⊤) ∧
        (∀ f β E, MeasurableSet E → HasSum (fun p => row f β p E) (V f β E)) ∧
        ∀ p : SelectedScalarInputWord, U p.1.val n p.2 col = finiteWindowBareMarkedVertex V p) →
    P267FlatPreparedJetsUpTo w g 0 cap U a := by
  intro c Q b P F hOrd hRead hSeed
  intro n hn B col q hB u hu he hPhi hQ hTransfer
  cases n with
  | zero =>
    rw [gmt20MixedDerivative, iteratedFDeriv_zero_apply]
    have hA : (fun (i : Fin 0) (e : PilotEntry w) => (0 : Fin 0 → ℂ) i *
        if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) = 0 := Subsingleton.elim _ _
    rw [hA, hOrd]
    have hq : q = Fin.elim0 := Subsingleton.elim _ _
    have hc : col = Fin.elim0 := Subsingleton.elim _ _
    subst q
    subst col
    exact (hRead u).congr_fun fun p => (hQ _).symm
  | succ n =>
    obtain ⟨k,top,N,V,hk,hCut,hTopN,hTop,hMass,hSigned,hWord⟩ := hSeed (n+1) (Nat.succ_pos n) hn col
    have h := finiteWindowTransferUV_flatMarkedVertex_hasSum_of_setwise w g (Nat.succ_pos n)
      q B (fun i χ => a (col i) χ) hB hR hg hN hVac k hk top N hCut hTop hTopN hSide V hMass hSigned u
    exact h.congr_fun fun p => by rw [hWord p, hQ]

/-- Restrict the prepared Fourier probe to any increasing list of original slots.
The restricted mixed derivative reads the same allocated word table. -/
theorem P267FlatPreparedJetsUpTo.hasSum_restricted
    {w : Window} {g : ℝ} {j cap : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267FlatPreparedJetsUpTo w g j cap U a) (hj : j ≤ jointStop w)
    {m : ℕ} (hm : m ≤ cap) (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (hB : ∀ i, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (q i))) = 1) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let K (i : Fin m) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
    let A (i : Fin m) (e : PilotEntry w) := if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
    let X (t : Fin m → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g K (fun i e => t i * A i e) j))
    ScalarHistoryRegularity w g (packet9BareProfileFourier K
      (packet9InitialDensity w.D g)) (jointStop w) →
    ∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ → ∀ u, u.Nonempty → Even u.card →
      (∀ l ∈ u, InPhiBlock l) → (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q (σ l))) →
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0 (fun l => Pi.single (σ l) 1)) := by
  intro c T Q b K A X hReg n σ hσ u hu he hPhi hQ hTransfer
  let L : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun e => A i e • ContinuousLinearMap.proj i
  have hL (t : Fin m → ℂ) : L t = fun i e => t i * A i e := by
    ext i e
    exact mul_comm _ _
  have hAna := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g K j
    (packet9PilotAmplitudeHistory_algCoordsAnalytic w g K hReg j hj)
    (packet9PilotAmplitudeVacuum_ne_zero w g K hReg j hj)
  have hComp := ((packet9PilotCoordsLinearMap Q.toLinearMap hAna) u).comp_of_eq
    (L.analyticAt 0) L.map_zero
  have hX : AnalyticAt ℂ (fun t => b.coord u (Q (X t))) 0 := by
    convert hComp using 1
    ext t
    rw [Function.comp_apply, hL]
    rfl
  have hn : n ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective σ hσ.injective
  have hJet := finiteWindowPartialAmplitudeJet_eq_restricted w g j K A σ hσ.injective
    (fun Y => b.coord u (Q Y)) hX
  exact hJet.symm ▸ h n (hn.trans hm) B (col ∘ σ) (q ∘ σ)
    (fun i => hB (σ i)) u hu he hPhi hQ hTransfer

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

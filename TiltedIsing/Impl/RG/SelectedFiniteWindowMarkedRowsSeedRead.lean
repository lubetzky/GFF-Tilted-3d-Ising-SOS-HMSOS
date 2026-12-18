-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalFlatMarkedSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeRestriction

/-! # Ordered sector reads of the joint UV seeds -/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Use the signed setwise UV sums in the positive marked sectors
and the compensated ordinary UV read in the empty restriction. -/
theorem P267ConservingSectorJetsAt.of_markedUVSetwise_and_ordinaryRead
    (w : Window) (g : ℝ) (U : SelectedPlaneWords) (a : Fin 3 → Bool → ℂ)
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
    (∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
      ScalarHistoryRegularity w g (packet9BareProfileFourier
        (fun i χ => a (col i) χ • ((w.L : ℂ) • B)) (packet9InitialDensity w.D g)) (jointStop w)) →
    (∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
      logNormalized (packet9PilotAmplitudeHistory w g J 0 0) = ordinary w g 0 w.L) →
    (∀ u, HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (U p.1.val 0 p.2 Fin.elim0))))
      (b.coord u (Q (gmt20NativeShellInput P c w.L (zAt w g 0) (ordinary w g 0 w.L))))) →
    (∀ n, 0 < n → n ≤ 2 → ∀ col : Fin n → Fin 3,
      ∃ (k : ℤ) (top : NativeUVC3TopDilation) (N : ℕ)
        (V : ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val n),
        (2 : ℝ)^k ≤ c/2 ∧ (w.M : ℤ) = (N : ℤ)+k+1 ∧ 1 ≤ N ∧
        (∀ p, P.uvCutoff w.L ((N : ℤ)+k+1) p = nativeUVC3TopCutoff (c/2*w.L) top N p) ∧
        let row (f : F) (β : Fin f.val → Bool × Bool) (p : ℕ × (Fin n → ℤˣ)) :=
          finiteWindowMarkedUVRow w g top N f.property.2 (fun i χ => a (col i) (decide (χ = 1))) β p.1 p.2
        (∀ f β, (∑' p, (row f β p).variation univ) ≠ ⊤) ∧
        (∀ f β E, MeasurableSet E → HasSum (fun p => row f β p E) (V f β E)) ∧
        ∀ p : SelectedScalarInputWord, U p.1.val n p.2 col = finiteWindowBareMarkedVertex V p) →
    P267ConservingSectorJetsAt w g 0 U a := by
  intro c Q b P F hReg hOrd hRead hSeed
  apply P267ConservingSectorJetsAt.of_restrictedFlatJets w g 0 (Nat.zero_le _) U a hReg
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

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

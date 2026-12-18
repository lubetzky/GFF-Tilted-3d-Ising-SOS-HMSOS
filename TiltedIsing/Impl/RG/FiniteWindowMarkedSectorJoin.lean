-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsUpTo
public import TiltedIsing.Impl.RG.SelectedFiniteWindowConservingSuccessorJoin
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConservingSuccessorJoin
public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointSuccessorRead
public import TiltedIsing.Impl.RG.FiniteWindowMarkedKeepPassages
import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorSuccessor

/-! # Joint signed prepared reads for all retained source sectors -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The ordinary transfer and the positive-order reads give the joint prepared
read on the same word tables, for every retained source order. -/
theorem P267FlatPreparedJetsUpTo.of_fullTransfer_and_restrictedMarks
    (w : Window) (g : ℝ) (j cap : ℕ) (hj : j < jointStop w) (a : Fin 3 → Bool → ℂ)
    (u : ℕ → ∀ q : SectorWord 0, VM q.1 0)
    (hOrd : StagedOrdinaryFullTransfer w g u)
    (v : ∀ m : Fin (cap+1), ∀ q : SectorWord m.val, VM q.1 m.val)
    (hZero : ∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      logNormalized (packet9PilotAmplitudeHistory w g J 0 j) = ordinary w g j w.L)
    (hV : v 0 = u j)
    (hMark : ∀ (m : Fin (cap+1)), 0 < m.val → finiteWindowRestrictedPreparedRead w g j a m.val (v m)) :
    P267FlatPreparedJetsUpTo w g j cap (packet9MarkedWordsFromSectors v) a := by
  classical
  intro n hn B col q hB k hk _ _ hMask hConserve
  have hn' : n < cap+1 := Nat.lt_succ_of_le hn
  cases n with
  | zero =>
    rw [gmt20MixedDerivative,iteratedFDeriv_zero_apply]
    have hA : (fun (i : Fin 0) (e : PilotEntry w) => (0 : Fin 0 → ℂ) i *
        if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) = 0 := Subsingleton.elim _ _
    rw [hA,hZero,hMask]
    have hq : q = Fin.elim0 := Subsingleton.elim _ _
    have hc : col = Fin.elim0 := Subsingleton.elim _ _
    subst q
    subst col
    let read (p : SelectedScalarInputWord) (μ : VM p.1.val 0) :=
      (basis _).coord k (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 μ)
    refine hasSum_of_same_words read (fun p => packet9MarkedWordsFromSectors v p.1.val 0 p.2 Fin.elim0)
      (fun p => u j ⟨p.1.val,p.2,Fin.elim0⟩) _ ((hOrd j hj).2 k) ?_
    intro p
    rw [packet9MarkedWordsFromSectors,dite_eq_left hn']
    exact congrFun hV ⟨p.1.val,p.2,Fin.elim0⟩
  | succ n =>
    have h := hMark ⟨n+1,hn'⟩ (Nat.succ_pos _) B col q hB k hk hConserve hMask
    let read (p : SelectedScalarInputWord) (μ : VM p.1.val (n+1)) :=
      (basis _).coord k (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q μ)
    refine hasSum_of_same_words read (fun p => packet9MarkedWordsFromSectors v p.1.val (n+1) p.2 col)
      (fun p => v ⟨n+1,hn'⟩ ⟨p.1.val,p.2,col⟩) _ h ?_
    intro p
    rw [packet9MarkedWordsFromSectors,dite_eq_left hn']

/-- Two-slot reads for the one-mark successor come from the very same
table used by the higher sectors. -/
theorem P267FlatPreparedJetsUpTo.to_two_of_regularity
    {w : Window} {g : ℝ} {j cap : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267FlatPreparedJetsUpTo w g j cap U a) (hCap : 2 ≤ cap) (hj : j ≤ jointStop w)
    (hReg : ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
      ScalarHistoryRegularity w g (packet9BareProfileFourier
        (fun i χ => a (col i) χ • ((w.L : ℂ) • B)) (packet9InitialDensity w.D g)) (jointStop w)) :
    P267ConservingSectorJetsAt w g j U a := by
  unfold P267ConservingSectorJetsAt
  intro c T Q b B col q hB
  exact h.hasSum_restricted hj hCap B col q hB (hReg B col)

/-- One successor reads the ordinary transfer, the localized unary words and
all ordered keep sectors on the common outgoing table. -/
theorem P267FlatPreparedJetsUpTo.succ_of_pricedSectorRows
    {w : Window} {g : ℝ} {j cap : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267FlatPreparedJetsUpTo w g j cap U a) (hCap : 2 ≤ cap) (hj : j+1 < jointStop w)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hInv : ‖(1+zAt w g (j+1))⁻¹‖ ≤ 9/8)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hU : ∀ f n β col, Even f → 0 < f → n ≤ cap → IsFiniteMeasure (U f n β col).variation)
    (u : ℕ → ∀ q : SectorWord 0, VM q.1 0) (hOrd : StagedOrdinaryFullTransfer w g u)
    (v : ∀ m : Fin (cap+1), ∀ q : SectorWord m.val, VM q.1 m.val) (hV : v 0 = u (j+1))
    (hZero : ∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      logNormalized (packet9PilotAmplitudeHistory w g J 0 (j+1)) = ordinary w g (j+1) w.L)
    (hReg : ∀ (m : ℕ) (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin m → Fin 3),
      ScalarHistoryRegularity w g (packet9BareProfileFourier
        (fun i χ => a (col i) χ • ((w.L : ℂ) • B)) (packet9InitialDensity w.D g)) (jointStop w))
    (vOne : (Fin 1 → Fin 3) → ∀ q : SectorWord 1, VM q.1 1)
    (vKeep : ∀ m : Fin (cap+1), (Fin m.val → Fin 3) → ∀ q : SectorWord m.val, VM q.1 m.val)
    (hVOne : ∀ q, v ⟨1,by omega⟩ q = vOne q.2.2 q)
    (hVKeep : ∀ m, 2 ≤ m.val → ∀ q, v m q = vKeep m q.2.2 q)
    (hUnary : ∀ col, finiteWindowUnarySuccessorPriced w g j κ ρ U col (vOne col))
    (hKeep : ∀ m, 2 ≤ m.val → ∀ col, packet9MarkedKeepSuccessorPriced w g j κ ρ U col (vKeep m col)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z)
      (substitute (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    P267FlatPreparedJetsUpTo w g (j+1) cap (packet9MarkedWordsFromSectors v) a := by
  intro c P z hLog
  have hDiv := MarkedSuccessor.fullDegreePrice_of_smallDisc hρ.le hInv
  have haIn : 0 < 3*ρ/4 := by positivity
  have hj' : j < jointStop w := Nat.lt_of_succ_lt hj
  have hTwo := h.to_two_of_regularity hCap hj'.le (hReg 2)
  apply P267FlatPreparedJetsUpTo.of_fullTransfer_and_restrictedMarks
    w g (j+1) cap hj a u hOrd v hZero hV
  intro m hm B col q hB K y hy hNeutral hMask
  by_cases hOne : m.val = 1
  · have he : m = ⟨1, Nat.lt_succ_of_le ((by decide : 1 ≤ 2).trans hCap)⟩ := Fin.ext hOne
    subst m
    obtain ⟨e,he,hPrice,hSigned⟩ := hUnary col
    have hs := hTwo.unarySuccessor_hasSum_of_signedRows hj' κ ρ (3*ρ/4) hκ hρ haIn
      col (vOne col) e he hModes (fun f n β χ hf hf₀ hn => hU f n β χ hf hf₀ (by omega))
      (hInv.trans (by norm_num)) hDiv hPrice hSigned hLog B q (hB 0)
      (hReg 2 B (fun _ => col 0)) y hy hNeutral hMask
    exact hs.congr_fun fun p => congrArg (fun μ : VM p.1.val 1 =>
      (basis _).coord y (finiteWindowTransferWord w (Prod.fst ∘ p.2)
        (selectedPlaneDirections ∘ p.2) q μ)) (hVOne ⟨p.1.val,p.2,col⟩)
  · have hm₂ : 2 ≤ m.val := by omega
    obtain ⟨e,he,hPrice,hSigned⟩ := hKeep m hm₂ col
    have hmc : m.val ≤ cap := Nat.le_of_lt_succ m.isLt
    have hs := h.keepSuccessor_hasSum_of_signedRows hm₂ hmc hj' κ ρ (3*ρ/4) hκ hρ haIn
      col (vKeep m col) e he hModes (fun f n β χ hf hf₀ hn => hU f n β χ hf hf₀ (hn.trans hmc))
      hDiv hPrice hSigned hLog B q hB (hReg m.val B col) y hy hNeutral hMask
    exact hs.congr_fun fun p => congrArg (fun μ : VM p.1.val m.val =>
      (basis _).coord y (finiteWindowTransferWord w (Prod.fst ∘ p.2)
        (selectedPlaneDirections ∘ p.2) q μ)) (hVKeep m hm₂ ⟨p.1.val,p.2,col⟩)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

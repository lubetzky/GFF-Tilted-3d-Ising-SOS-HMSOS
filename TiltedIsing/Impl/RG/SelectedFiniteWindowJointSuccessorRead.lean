-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowConservingSuccessorJoin
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorSectorPassage

/-! # The physical positive-depth read on the priced outgoing words -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock
open MarkedSuccessor

/-- The raw cut price and the signed setwise grouping of the divided first
Taylor branches and restored atoms, on the chosen outgoing table. -/
@[expose] noncomputable def finiteWindowUnarySuccessorPriced
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (v : ∀ q : SectorWord 1, VM q.1 1) : Prop :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
  let H := nativePositionTrimGeometryT T R hR
  let ζ := 1 + zAt w g (j+1)
  ∃ e : Cut → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
    (∀ p, nativeJetMass T κ (3*ρ/4) R R ((cut p).directions (inputDirs p)) (raw G U col p) ≤ e p) ∧
    ∀ y F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {y} =>
      (cast (congrArg (fun q : SectorWord 1 => VM q.1 1) p.property) (row G H ζ U col p.val)) F) (v y F)

/-- The raw cut price and the signed setwise grouping on the ordered
two-mark successor, with both marks carried through the keep branch. -/
@[expose] noncomputable def finiteWindowMixedSuccessorPriced
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (v : ∀ q : SectorWord 2, VM q.1 2) : Prop :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  let I := Σ r : ℕ, FiniteWindowMixedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
  let ν (p : I) : VM (K p).degree 2 :=
    finiteWindowMixedPreparedRawAtRatio w.D w.L j (zAt w g j) col U p
  ∃ e : I → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
    (∀ p : I, nativeJetMass (f := (K p).degree) (m := 2) T κ (3*ρ/4) R R (dirs p) (ν p) ≤ e p) ∧
    finiteWindowMixedPreparedSignedRows col (zAt w g (j+1)) ν v

private theorem hasSum_on_wordColour {m : ℕ}
    (col : Fin m → Fin 3) (v V : ∀ q : SectorWord m, VM q.1 m)
    (h : ∀ q, q.2.2 = col → V q = v q)
    (read : ∀ p : SelectedScalarInputWord, VM p.1.val m → ℂ) (d : ℂ)
    (hs : HasSum (fun p => read p (v ⟨p.1.val,p.2,col⟩)) d) :
    HasSum (fun p => read p (V ⟨p.1.val,p.2,col⟩)) d :=
  hs.congr_fun fun p => congrArg (read p) (h ⟨p.1.val,p.2,col⟩ rfl)

/-- At a cutoff with the signed incoming allocation reads, the priced
ordinary, unary and mixed successor tables jointly read the actual
prepared amplitude on every ordered restriction. -/
theorem P267ConservingSectorJetsAt.succ_of_pricedSectorRows
    {w : Window} {g : ℝ} {j : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267ConservingSectorJetsAt w g j U a) (hj : j+1 < jointStop w)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hInv : ‖(1+zAt w g (j+1))⁻¹‖ ≤ 9/8)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hU : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation)
    (u : ℕ → ∀ q : SectorWord 0, VM q.1 0) (hOrd : StagedOrdinaryFullTransfer w g u)
    (v : ∀ m : Fin 3, ∀ q : SectorWord m.val, VM q.1 m.val) (hV : v 0 = u (j+1))
    (hZero : ∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      logNormalized (packet9PilotAmplitudeHistory w g J 0 (j+1)) = ordinary w g (j+1) w.L)
    (hReg : ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
      ScalarHistoryRegularity w g (packet9BareProfileFourier
        (fun i χ => a (col i) χ • ((w.L : ℂ) • B)) (packet9InitialDensity w.D g)) (jointStop w))
    (vOne : (Fin 1 → Fin 3) → ∀ q : SectorWord 1, VM q.1 1)
    (vTwo : (Fin 2 → Fin 3) → ∀ q : SectorWord 2, VM q.1 2)
    (hVOne : ∀ q, v 1 q = vOne q.2.2 q) (hVTwo : ∀ q, v 2 q = vTwo q.2.2 q)
    (hUnary : ∀ col, finiteWindowUnarySuccessorPriced w g j κ ρ U col (vOne col))
    (hMixed : ∀ col, finiteWindowMixedSuccessorPriced w g j κ ρ U col (vTwo col)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z)
      (substitute (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    P267ConservingSectorJetsAt w g (j+1) (finiteWindowWordsFromSectors v) a := by
  intro c P z hLog
  have hDiv := fullDegreePrice_of_smallDisc hρ.le hInv
  have haIn : 0 < 3*ρ/4 := by positivity
  apply P267ConservingSectorJetsAt.of_fullTransfer_and_restrictedMarks w g (j+1) hj a u hOrd v hZero hReg hV
  intro m hm
  have hm' : m = 1 ∨ m = 2 := by
    have hb := m.isLt
    rcases m with ⟨n,hn⟩
    change 0 < n at hm
    have h : n = 1 ∨ n = 2 := by omega
    exact h.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases hm' with rfl | rfl
  · intro B col q hB K y hy hNeutral hMask
    obtain ⟨e,he,hPrice,hSigned⟩ := hUnary col
    have hB₀ := hB (0 : Fin 1)
    have hreg := hReg B (fun _ => col (0 : Fin 1))
    have hs := h.unarySuccessor_hasSum_of_signedRows (Nat.lt_of_succ_lt hj) κ ρ (3*ρ/4) hκ hρ haIn
      col (vOne col) e he hModes (fun f m β χ hf hf₀ hm => hU f m β χ hf hf₀ (hm.trans (by decide)))
      (hInv.trans (by norm_num)) hDiv hPrice hSigned hLog B q hB₀ hreg y hy hNeutral hMask
    let read (p : SelectedScalarInputWord) (μ : VM p.1.val 1) :=
      (basis (irDim c w.L)).coord y (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q μ)
    exact hasSum_on_wordColour col (vOne col) (v 1) (fun x hx => by rw [hVOne, hx]) read _ hs
  · intro B col q hB K y hy hNeutral hMask
    obtain ⟨e,he,hPrice,hSigned⟩ := hMixed col
    have hs := h.mixedSuccessor_hasSum_of_signedRows (Nat.le_of_lt (Nat.lt_of_succ_lt hj)) κ ρ (3*ρ/4) hκ hρ haIn
      col (vTwo col) e he hModes hU hDiv hPrice hSigned hLog B q hB (hReg B col) y hy hNeutral hMask
    let read (p : SelectedScalarInputWord) (μ : VM p.1.val 2) :=
      (basis (irDim c w.L)).coord y (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q μ)
    exact hasSum_on_wordColour col (vTwo col) (v 2) (fun x hx => by rw [hVTwo, hx]) read _ hs

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

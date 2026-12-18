-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPreparedRows
public import TiltedIsing.Impl.RG.FiniteWindowMarkedRetainedOrder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPricedTrimFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import TiltedIsing.Impl.RG.FiniteWindowMarkedKeepPeriod
import Mathlib.Tactic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedTransfer
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.RecursiveShellReadout

/-! # The actual mixed successor on its signed word fibres -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- One actual mixed prepared successor groups independently of the
transfers being read. Its output is supported on the same canonical
word fibres that inherit the common price of the raw cuts. All
rows of source order at least two use the keep branch. -/
theorem packet9MarkedKeepSuccessorWords_of_sectorJets
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ a : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha : 0 < a)
    {m : ℕ} (hm : 2 ≤ m) (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (hV : ∀ f n β χ, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n β χ).variation)
    (e : (Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (he : (∑' k, e k) < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let I := Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.2.1 k.2.2.2
    let dirs (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.2.1 i).2)
    let hd (k : I) (l : Fin (K k).degree) : (dirs k l).length ≤ 2 :=
      selectedPlaneDirections_length_le_two
        ((k.2.2.1 ((K k).pick (.inr (.inr l))).1).2 ((K k).pick (.inr (.inr l))).2)
    let ν (k : I) := finiteWindowGroupedCutMeasure w g j U col k.2.1 k.2.2.1 k.2.2.2
    let row (k : I) := ζ⁻¹^((K k).degree/2) • ν k
    let word (k : I) : SelectedScalarInputWord :=
      ⟨⟨(K k).degree,(K k).degree_even,(K k).degree_pos⟩,
        fun l => ((K k).colors l, receiverJet (dirs k l) (hd k l))⟩
    let p (k : I) : SectorWord m := ⟨(word k).1.val, (word k).2, col⟩
    let E (k : I) := (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e k
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a →
    (∀ k, nativeJetMass T κ a R R (dirs k) (ν k) ≤ e k) →
    ∃ v : ∀ y : SectorWord m, VM y.1 m,
      (∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord m => VM q.1 m)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F)) ∧
      (∀ y, nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ y.2.1) (v y) ≤
        ∑' k : p ⁻¹' {y}, E k.val) ∧
      ∀ (q : Fin m → ℤ × ℤ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (a' : Fin m → PilotEntry w → ℂ),
        let V (t : Fin m → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a' i e)
        let X (t : Fin m → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
        (∀ u, AnalyticAt ℂ (fun t => b.coord u (X t)) 0) →
        (∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ → ∀ u,
          HasSum (fun p : SelectedScalarInputWord => b.coord u (Q
            (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
              (q ∘ σ) (U p.1.val n p.2 (col ∘ σ)))))
            (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0
              (fun l => Pi.single (σ l) 1))) →
        (∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (V t j) ≠ 0 ∧
          Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute (X t)) n)‖)) →
        ∀ (u : Finset (Fin (4*irDim c w.L))), u.Nonempty →
          (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
            ∏ l, finiteWindowTransferCharacter T x (q l)) →
          (∀ A, b.coord u (Q' A) = b.coord u A) →
          ∀ (τ : ℝ) (_ : 0 < τ) (B : ℕ → ℝ), Summable B →
          (∀ r, AnalyticOnNhd ℂ
            (fun t => b.coord u (stepLogCoefficient C (substitute (X t)) (r+1))) (ball 0 τ)) →
          (∀ r t, t ∈ ball 0 τ → ‖ζ⁻¹^(u.card/2) *
            b.coord u (stepLogCoefficient C (substitute (X t)) (r+1))‖ ≤ B r) →
          HasSum (fun y : SelectedScalarInputWord => b.coord u (Q'
            (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) q
              (v ⟨y.1.val,y.2,col⟩))))
            (gmt20MixedDerivative (fun t => b.coord u (Q'
              (gmt20NativeShellInput P c w.L (zAt w g (j+1)) (logNormalized (V t (j+1))))))) := by
  classical
  intro c T R P z ζ C b Q Q' hR hT I K dirs hd ν row word p E hDiv hRow
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hIn : nativeJetFamilyMass (fun k : I => (K k).degree) T κ a R R dirs ν < ⊤ :=
    (ENNReal.tsum_le_tsum hRow).trans_lt he
  letI (k : I) : IsFiniteMeasure (ν k).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
      (K k).degree_pos (dirs k) (ν k) ((ENNReal.le_tsum k).trans_lt hIn)
  have hPerm (k : I) (l : Fin (K k).degree) :
      (selectedPlaneDirections ((word k).2 l)).Perm (dirs k l) :=
    List.perm_iff_count.mpr (receiverJet_counts _ _ _)
  have hOrder (k : I) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (p k).2.1) = ordinaryJetOrder (dirs k) :=
    Finset.sum_congr rfl fun l _ => (hPerm k l).length_eq
  have hOut (k : I) : nativeJetMass T κ ρ (R/2) (R/2) (dirs k) (row k) ≤ E k := by
    have hIrrelevant := packet9MarkedKeep_dimension (dirs k)
      (K k).degree_even (K k).degree_pos hm
    exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (K k).degree_pos (K k).degree_even
      (.keep hIrrelevant) () T κ ρ R a hR hκ hρ.le ζ hDiv (ν k) (e k) (hRow k)
  have hE : (∑' k, E k) < ⊤ := by
    change (∑' k : I, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e k) < ⊤
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by finiteness) he
  have hOut' (k : I) : nativeJetMass T κ ρ (R/2) (R/2)
      (selectedPlaneDirections ∘ (p k).2.1) (row k) ≤ E k := by
    simp only [nativeJetMass, hOrder]
    exact hOut k
  have hOutMass : nativeJetFamilyMass (fun k => (p k).1) T κ ρ (R/2) (R/2)
      (fun k => selectedPlaneDirections ∘ (p k).2.1) row < ⊤ :=
    (ENNReal.tsum_le_tsum hOut').trans_lt hE
  obtain ⟨v,hSigned,hMass⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ (R/2) (R/2)
    hκ.le hρ (half_pos hR) p (fun k => (K k).degree_pos) (fun k => selectedPlaneDirections ∘ (p k).2.1)
    row (fun _ => rfl) hOutMass
  refine ⟨v,hSigned,?_,?_⟩
  · intro y
    by_cases hy : 0 < y.1
    · exact finiteWindowPreparedFibre_mass_le_of_rowEnvelope T κ ρ (R/2) (R/2)
        hκ.le hρ (half_pos hR) p (fun k => selectedPlaneDirections ∘ (p k).2.1)
        row (fun _ => rfl) v E hE hOut' hSigned y hy
    · haveI : IsEmpty (p ⁻¹' ({y} : Set (SectorWord m))) :=
        ⟨fun k => hy ((show p k.val = y from k.property) ▸ (K k.val).degree_pos)⟩
      have hZero : v y = 0 := by
        ext F hF
        rw [← (hSigned y F hF).tsum_eq, tsum_empty, VectorMeasure.zero_apply]
      simp [hZero, nativeJetMass]
  · intro q J a' V X hX hInRead hVac u hu hNeutral hMask τ hτ B hB hAnalytic hBound
    let test (y : SectorWord m) (H : VM y.1 m) :=
      b.coord u (Q' (finiteWindowTransferWord w (Prod.fst ∘ y.2.1)
        (selectedPlaneDirections ∘ y.2.1) q H))
    have hTests (k : I) : test (p k) (row k) =
        b.coord u (finiteWindowTransferWord w (K k).colors (dirs k) q (row k)) := by
      unfold test
      rw [hMask]
      exact congrArg (b.coord u)
        (finiteWindowTransferWord_eq_of_directionPerm w (K k).colors _ _ (hPerm k) q (row k))
    obtain ⟨hGroup,_⟩ := finiteWindowGroupedTransfer_hasSum_of_mass w (j+1) κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) p (fun k => (K k).degree_pos) row v q u hOutMass hMass hSigned
    have hIncomingMask (A : Alg (irDim c w.L)) : b.coord u (Q A) = b.coord u A := by
      have hc : 0 < c := by
        have h := packet7InitialRadius_half_pos w.D
        change 0 < c / 2 at h
        linarith
      rw [← hMask (Q A)]
      change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
        (nativeReceivingLowModeProjection c w.L j A)) = _
      rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
    have hCutMass (r : ℕ) (alloc : Fin m → Fin (r + 1)) :
        finiteWindowGroupedCutMass w g j κ a R R U col alloc < ⊤ := by
      change (∑' k : I, nativeJetMass T κ a R R (dirs k) (ν k)) < ⊤ at hIn
      rw [ENNReal.tsum_sigma'] at hIn
      have harity := (ENNReal.le_tsum r).trans_lt hIn
      rw [ENNReal.tsum_prod'] at harity
      exact (ENNReal.le_tsum alloc).trans_lt harity
    have hOrders (r : ℕ) :
        HasSum (fun k : (Fin m → Fin (r + 1)) × FiniteWindowGroupedCutIndex r =>
          b.coord u (finiteWindowTransferWord w (K ⟨r,k⟩).colors (dirs ⟨r,k⟩) q (ν ⟨r,k⟩)))
          (gmt20MixedDerivative fun t => b.coord u (stepLogCoefficient C (substitute (X t)) (r+1))) := by
      exact packet9MarkedRetainedOrder_hasSum_of_sectorJets w g j r κ a R hκ.le ha hR
        U col q X u hu hX hInRead hNeutral hIncomingMask hV (hCutMass r)
    have hActual := packet9MarkedPreparedRows_hasSum_of_logOrders w g hm J a' j q u hu
      κ a R hκ.le ha hR τ hτ B hB (fun k : I => (K k).degree) (fun k => (K k).colors)
      dirs ν hMask hVac hAnalytic hBound hd hIn hOrders
    have hValue := (hActual.congr_fun (fun k => hTests k)).tsum_eq
    have hGroup' := hValue ▸ hGroup
    exact groupedReceiving_hasSum_on_vertexIndex col word row v hSigned test
      (fun y => by
        unfold test
        rw [finiteWindowTransferWord_zero]
        simp) _ hGroup'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedLogPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPricedTrimFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedTransfer
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.RecursiveShellReadout

/-! # The actual mixed successor on its signed word fibres -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- One actual mixed prepared successor groups independently of the
transfers being read. Its output is supported on the same canonical
word fibres that inherit the common price of the raw cuts. All
positive two-mark rows use the keep branch. -/
theorem finiteWindowGroupedMixedSuccessorWords_of_incoming_and_vacuumPrefix
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ a : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha : 0 < a)
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3)
    (hV : ∀ f n β χ, Even f → 0 < f → n ≤ 2 → IsFiniteMeasure (U f n β χ).variation)
    (e : (Σ r, FiniteWindowMixedCutIndex r) → ℝ≥0∞) (he : (∑' k, e k) < ⊤) :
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
    let I := Σ r, FiniteWindowMixedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.2.1 k.2.2.2
    let dirs (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.2.1 i).2)
    let hd (k : I) (l : Fin (K k).degree) : (dirs k l).length ≤ 2 :=
      selectedPlaneDirections_length_le_two
        ((k.2.2.1 ((K k).pick (.inr (.inr l))).1).2 ((K k).pick (.inr (.inr l))).2)
    let ν (k : I) := finiteWindowGroupedCutMeasure w g j U col ![k.2.1.2,k.2.1.1] k.2.2.1 k.2.2.2
    let row (k : I) := ζ⁻¹^((K k).degree/2) • ν k
    let word (k : I) : SelectedScalarInputWord :=
      ⟨⟨(K k).degree,(K k).degree_even,(K k).degree_pos⟩,
        fun l => ((K k).colors l, receiverJet (dirs k l) (hd k l))⟩
    let p (k : I) : SectorWord 2 := ⟨(word k).1.val, (word k).2, col⟩
    let E (k : I) := (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e k
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a →
    (∀ k, nativeJetMass T κ a R R (dirs k) (ν k) ≤ e k) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute
      (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    ∃ v : ∀ y : SectorWord 2, VM y.1 2,
      (∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 2 => VM q.1 2)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F)) ∧
      (∀ y, nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ y.2.1) (v y) ≤
        ∑' k : p ⁻¹' {y}, E k.val) ∧
      ∀ (q : Fin 2 → ℤ × ℤ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (a' : Fin 2 → PilotEntry w → ℂ),
        let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a' i e)
        let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
        (∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0) →
        (∀ r (i l h : Fin (r+1)) u, HasSum (fun p => b.coord u (Q
          (finiteWindowAllocatedTransferWord w U col q (![l,i] : Fin 2 → Fin (r+1)) h p)))
          (b.coord u (Q (finiteWindowGroupedMixedVertex (r+1) X i l h)))) →
        ∀ (u : Finset (Fin (4*irDim c w.L))), u.Nonempty →
          (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
            ∏ l, finiteWindowTransferCharacter T x (q l)) →
          (∀ A, b.coord u (Q' A) = b.coord u A) →
          HasSum (fun y : SelectedScalarInputWord => b.coord u (Q'
            (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) q
              (v ⟨y.1.val,y.2,col⟩))))
            (gmt20MixedDerivative (fun t => b.coord u (Q'
              (gmt20NativeShellInput P c w.L (zAt w g (j+1)) (logNormalized (V t (j+1))))))) := by
  classical
  intro c T R P z ζ C b Q Q' hR hT I K dirs hd ν row word p E hDiv hRow hLog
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
    have hIrrelevant : 3 ≤ (K k).degree/2 + (ordinaryJetOrder (dirs k) + 2) := by
      have hp := (K k).degree_pos
      obtain ⟨n,hn⟩ := (K k).degree_even
      omega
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
    · haveI : IsEmpty (p ⁻¹' ({y} : Set (SectorWord 2))) :=
        ⟨fun k => hy ((show p k.val = y from k.property) ▸ (K k.val).degree_pos)⟩
      have hZero : v y = 0 := by
        ext F hF
        rw [← (hSigned y F hF).tsum_eq, tsum_empty, VectorMeasure.zero_apply]
      simp [hZero, nativeJetMass]
  · intro q J a' V X hVac hInRead u hu hNeutral hMask
    let test (y : SectorWord 2) (H : VM y.1 2) :=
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
    have hActual := finiteWindowGroupedMixedSuccessor_hasSum_of_incoming_and_vacuumPrefix
      w g j κ a R hκ.le ha hR U col q J a' hVac u hu hNeutral hMask hV hInRead hLog hIn
    have hValue := (hActual.congr_fun (fun k => hTests k)).tsum_eq
    have hGroup' := hValue ▸ hGroup
    exact groupedReceiving_hasSum_on_vertexIndex col word row v hSigned test
      (fun y => by
        unfold test
        rw [finiteWindowTransferWord_zero]
        simp) _ hGroup'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

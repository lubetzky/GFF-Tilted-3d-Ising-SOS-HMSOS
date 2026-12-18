-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorRows
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedTransfer
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.SelectedFiniteWindowOneMarkBatchMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstLogPrefix
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice

/-! # Setwise construction and signed reads of the physical one-mark successor -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The physical successor is grouped before testing. On a conserving
coordinate its signed sum is the prepared read of the original cut batch,
with all local contributions restored as aggregate contact atoms. -/
theorem exists_physicalWords_of_signedCuts
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ a : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha : 0 < a)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (e : Row → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let H := nativePositionTrimGeometryT T R hR
    let ζ := 1 + zAt w g (j+1)
    let ν := row G H ζ U col
    let Q := nativeReceivingLowModeProjection c w.L (j+1)
    (∀ p, nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ (label col p).2.1) (ν p) ≤ e p) →
    nativeJetFamilyMass (fun p : Cut => (cut p).degree) T κ a R R
      (fun p => (cut p).directions (inputDirs p)) (raw G U col) < ⊤ →
    ∃ v : ∀ y : SectorWord 1, VM y.1 1,
      (∀ y F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
          (show label col p.val = y from p.property)) (ν p.val)) F) (v y F)) ∧
      (∀ y, 0 < y.1 → nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ y.2.1) (v y) ≤
        ∑' p : label col ⁻¹' {y}, e p.val) ∧
      ∀ q (u : Finset (Fin (4*irDim c w.L))) (Z : ℂ),
        (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
          ∏ l, finiteWindowTransferCharacter T x (q l)) →
        (∀ A, (basis _).coord u (Q A) = (basis _).coord u A) →
        (HasSum (fun p : Σ p : Cut, (trim p).Branch ⊕ Unit =>
          let V := finiteWindowOneMarkTrimBranch (trim p.1) H ζ (raw G U col p.1) p.2
          (basis _).coord u (finiteWindowTransferWord w (cut p.1).colors V.1 q V.2)) Z) →
        HasSum (fun y : SelectedScalarInputWord => (basis _).coord u (Q
          (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) q
            (v ⟨y.1.val,y.2,col⟩)))) Z := by
  intro c T R hR hT G H ζ ν Q hPrice hRaw
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hMass : nativeJetFamilyMass (fun p => (label col p).1) T κ ρ (R/2) (R/2)
      (fun p => selectedPlaneDirections ∘ (label col p).2.1) ν < ⊤ :=
    (ENNReal.tsum_le_tsum hPrice).trans_lt he
  obtain ⟨v,hSigned,hBound⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ (R/2) (R/2)
    hκ.le hρ (half_pos hR) (label col) (fun p => (word p).1.property.2)
    (fun p => selectedPlaneDirections ∘ (label col p).2.1) ν (fun _ => rfl) hMass
  refine ⟨v,hSigned,finiteWindowPreparedFibre_mass_le_of_rowEnvelope T κ ρ (R/2) (R/2)
    hκ.le hρ (half_pos hR) (label col) _ ν (fun _ => rfl) v e he hPrice hSigned,?_⟩
  intro q u Z hNeutral hKeep hRead
  let test (y : SectorWord 1) (V : VM y.1 1) :=
    (basis (irDim c w.L)).coord u (Q (finiteWindowTransferWord w (Prod.fst ∘ y.2.1)
      (selectedPlaneDirections ∘ y.2.1) q V))
  have hAgg := finiteWindowGroupedMarkedTrim_hasSum_of_aggregateContacts w g j κ a hκ ha U col q u Z
    hNeutral hRaw hRead
  have hBatch : HasSum (fun p => test (label col p) (ν p)) Z := by
    refine hAgg.congr_fun fun p => ?_
    rw [show test (label col p) (ν p) =
        (basis _).coord u (finiteWindowTransferWord w (colors p) (dirs p) q (ν p)) by
      unfold test
      rw [hKeep]
      exact congrArg ((basis _).coord u) (finiteWindowTransferWord_eq_of_directionPerm
        w (colors p) _ _ (directionPerm p) q (ν p))]
    cases p <;> rfl
  have hGrouped := (finiteWindowGroupedTransfer_hasSum_of_mass w (j+1) κ ρ (R/2) (R/2)
    hκ.le hρ (half_pos hR) (label col) (fun p => (word p).1.property.2)
    ν v q u hMass hBound hSigned).1
  change HasSum (fun y => test y (v y)) (∑' p, test (label col p) (ν p)) at hGrouped
  rw [hBatch.tsum_eq] at hGrouped
  exact groupedReceiving_hasSum_on_vertexIndex col word ν v hSigned test (fun y => by
    unfold test
    rw [finiteWindowTransferWord_zero, map_zero, map_zero]) Z hGrouped

/-- On the physical finite window, the grouped one-mark successor
represents the actual prepared amplitude derivative on every conserving
outgoing coordinate. The table is chosen before the tested coordinate,
transfer, profile and source amplitude. -/
theorem exists_physicalWords_of_incoming_and_vacuumPrefix
    (w : Window) (g : ℝ) (j : ℕ)
    (κ ρ aIn : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (haIn : 0 < aIn)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (e : Row → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let H := nativePositionTrimGeometryT T R hR
    let ζ := 1 + zAt w g (j+1)
    let ν := row G H ζ U col
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    ‖ζ⁻¹‖ ≤ 2 →
    (∀ p, nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ (label col p).2.1) (ν p) ≤ e p) →
    nativeJetFamilyMass (fun p : Cut => (cut p).degree) T κ aIn R R
      (fun p => (cut p).directions (inputDirs p)) (raw G U col) < ⊤ →
    (∀ f n β χ, Even f → 0 < f → n ≤ 1 → IsFiniteMeasure (U f n β χ).variation) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute
      (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    ∃ v : ∀ y : SectorWord 1, VM y.1 1,
      (∀ y F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
          (show label col p.val = y from p.property)) (ν p.val)) F) (v y F)) ∧
      (∀ y, 0 < y.1 → nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ y.2.1) (v y) ≤
        ∑' p : label col ⁻¹' {y}, e p.val) ∧
      ∀ (q : Fin 1 → ℤ × ℤ) (u : Finset (Fin (4*irDim c w.L))), u.Nonempty →
      ∀ (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
        (s : Fin 2),
        (∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0) →
        let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e)
        let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
        let D := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
        (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
          ∏ l, finiteWindowTransferCharacter T x (q l)) →
        (∀ A, b.coord u (Q' A) = b.coord u A) →
        (∀ r (i h : Fin (r+1)) v, HasSum (fun p => b.coord v
          (Q (finiteWindowAllocatedTransferWord w U col q (fun _ => i) h p)))
          (b.coord v (Q (Function.update (fun _ : Fin (r+1) => X 0) i D h)))) →
        HasSum (fun y : SelectedScalarInputWord => b.coord u (Q'
          (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) q
            (v ⟨y.1.val,y.2,col⟩))))
          (fderiv ℂ (fun t => b.coord u (Q' (gmt20NativeShellInput P c w.L (zAt w g (j+1))
            (logNormalized (V t (j+1)))))) 0 (Pi.single s 1)) := by
  intro c T R hR hT G H ζ ν Q Q' b P z C hInv hPrice hIn hV hLog
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let a := aIn * Real.sqrt (‖ζ⁻¹‖/2)
  have ha₀ : 0 ≤ a := mul_nonneg haIn.le (Real.sqrt_nonneg _)
  have ha : a ≤ aIn := by
    have hSqrt : Real.sqrt (‖ζ⁻¹‖/2) ≤ 1 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    exact (mul_le_mul_of_nonneg_left hSqrt haIn.le).trans_eq (mul_one _)
  have hEffective : nativeJetFamilyMass (fun p : Cut => (cut p).degree) T κ a R R
      (fun p => (cut p).directions (inputDirs p)) (raw G U col) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun p => nativeJetMass_le_of_degreeWeight
      T κ a aIn R R hR ha₀ ha ((cut p).directions (inputDirs p)) (raw G U col p)).trans_lt hIn
  have hFinite (p : Cut) : IsFiniteMeasure (raw G U col p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ aIn R R hκ.le haIn hR
      (cut p).degree_pos ((cut p).directions (inputDirs p)) (raw G U col p)
      ((ENNReal.le_tsum p).trans_lt hIn)
  have hBatch := (finiteWindowOneMarkBatch_mass_le_of_engineering w g κ aIn j hκ haIn.le
      (fun p : Cut => (cut p).degree) (fun p => (cut p).degree_pos) (fun p => (cut p).degree_even)
      (fun p => (cut p).directions (inputDirs p)) (raw G U col) hFinite).trans_lt
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, by norm_num⟩) hEffective)
  obtain ⟨v,hv,hvMass,hReads⟩ := exists_physicalWords_of_signedCuts w g j κ ρ aIn hκ hρ haIn U col e he hPrice hIn
  refine ⟨v,hv,hvMass,?_⟩
  intro q u hu J A s hVac V X D hNeutral hKeep hRows
  exact hReads q u _ hNeutral hKeep
    (finiteWindowGroupedFirstSuccessor_hasSum_of_incoming_and_vacuumPrefix w g j κ aIn R hκ haIn hR
      U col q J A hVac s u hu hNeutral hKeep hV hRows hLog hIn hBatch)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor

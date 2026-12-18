-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCutRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySuccessorSeries
import TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.ReceivingParity

/-! # Masked auxiliary coordinates on the grouped retained cuts -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- The signed grouped cuts read one logarithmic order of a prepared algebra input. -/
theorem finiteWindowOrdinary_logOrder_hasSum_of_groupedCuts_atRatio
    (w : Window) (B : ℝ) (hB : 0 < B) (j r : ℕ) (z : ℂ)
    (X : Alg (irDim (packet7InitialRadius w.D) B))
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    let cut (k : FiniteWindowGroupedCutIndex r) :=
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
      let K := finiteWindowGroupedCut k.1 k.2
      let ν := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k
      b.coord u (finiteWindowTransferWord aux K.colors
        (K.directions (fun i => selectedPlaneDirections ∘ (k.1 i).2)) Fin.elim0 ν)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ V, b.coord u (Q' V) = b.coord u V) →
    (∀ v, HasSum (fun y => b.coord v (Q (Y y))) (b.coord v (Q X))) →
    Summable cut →
    HasSum cut (b.coord u (stepLogCoefficient C (substitute X) (r+1))) := by
  classical
  intro c P T aux Q Q' b C Y cut hNeutral hMask hY hAbs
  let hT : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
  let S (p : Fin (r+1) → SelectedScalarInputWord) :=
    ((r+1).factorial : ℂ)⁻¹ * b.coord u
      (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Y (p i))))))
  have hOrder : HasSum S (b.coord u (stepLogCoefficient C (substitute X) (r+1))) :=
    finiteWindowOrdinary_logOrder_hasSum_of_maskedRows_atRatio w.D B j r z X Y u
      hMask (fun v => (hY v).summable.norm) hY
  have hCuts (p : Fin (r+1) → SelectedScalarInputWord) :
      (∑' s : FiniteWindowPositiveCut p, cut ⟨p,s⟩) = S p := by
    let hFin (i : Fin (r+1)) : IsFiniteMeasure (U (p i).1.val 0 (p i).2 Fin.elim0).variation :=
      hU (p i)
    rw [tsum_fintype]
    have hq : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
    unfold S Y
    simp only [hq, finiteWindowTransferWord_zeroTransfer_eq_paired]
    have h := auxiliaryOrdinaryTuple_coord_eq_retainedCuts_atRatio aux z j
      (fun i => (p i).1.property.1) (fun i => Prod.fst ∘ (p i).2)
      (fun i => selectedPlaneDirections ∘ (p i).2)
      (fun i => U (p i).1.val 0 (p i).2 Fin.elim0) u hu hNeutral
    simpa only [hq, finiteWindowTransferWord_zeroTransfer_eq_paired, cut,
      finiteWindowGroupedOrdinaryCutAt, finiteWindowGroupedCut] using h
  rw [← hOrder.tsum_eq]
  exact auxiliaryCutSigma_hasSum cut hAbs S hCuts

/-- Every supported ordinary coordinate has the auxiliary logarithmic
order as its signed retained-cut sum. The cut uses the auxiliary period
and the incoming ratio from the physical window. -/
theorem finiteWindowOrdinary_logOrder_hasSum_of_auxiliaryGroupedCuts
    (w : Window) (g B : ℝ) (hB : 0 < B) (j r : ℕ)
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let C := P.shellCovariance c B j z
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    let cut (k : FiniteWindowGroupedCutIndex r) :=
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
      let K := finiteWindowGroupedCut k.1 k.2
      let ν := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k
      b.coord u (finiteWindowTransferWord aux K.colors
        (K.directions (fun i => selectedPlaneDirections ∘ (k.1 i).2)) Fin.elim0 ν)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ V, b.coord u (Q' V) = b.coord u V) →
    (∀ v, HasSum (fun y => b.coord v (Q (Y y))) (b.coord v (Q X))) →
    Summable cut →
    HasSum cut (b.coord u (stepLogCoefficient C (substitute X) (r+1))) := by
  intro c P T aux z Q Q' b X C Y cut
  exact finiteWindowOrdinary_logOrder_hasSum_of_groupedCuts_atRatio w B hB j r z X U hU u hu

/-- The signed grouped cut series evaluates the normalized shell at its prescribed ratio. -/
theorem finiteWindowOrdinary_rawCoord_hasSum_of_groupedCuts_atRatio
    (w : Window) (B : ℝ) (hB : 0 < B) (j : ℕ) (z : ℂ)
    (X : Alg (irDim (packet7InitialRadius w.D) B))
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    let cut (k : Σ r, FiniteWindowGroupedCutIndex r) :=
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
      let K := finiteWindowGroupedCut k.2.1 k.2.2
      let ν := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
      b.coord u (finiteWindowTransferWord aux K.colors
        (K.directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)) Fin.elim0 ν)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ V, b.coord u (Q' V) = b.coord u V) →
    (∀ v, HasSum (fun y => b.coord v (Q (Y y))) (b.coord v (Q X))) →
    scalarPart (substitute X) = 0 →
    parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    Summable cut →
    HasSum cut (b.coord u (logNormalized (partialWick C (expTrunc (substitute X))))) := by
  intro c P T aux Q Q' b C Y cut hNeutral hMask hY hScalar hEven hVac hAbs
  obtain ⟨_, hLog⟩ := stepLog_coord_hasSum_of_vacuumLog C hScalar hEven hVac
  apply (hLog u hu).sigma_of_hasSum _ hAbs
  intro r
  exact finiteWindowOrdinary_logOrder_hasSum_of_groupedCuts_atRatio w B hB j r z X U hU u hu
    hNeutral hMask hY (hAbs.sigma_factor r)

/-- The signed auxiliary cut series reads the actual next ordinary
potential before field division and kinetic subtraction. -/
theorem finiteWindowOrdinary_rawCoord_hasSum_of_auxiliaryGroupedCuts
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let C := P.shellCovariance c B j z
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    let cut (k : Σ r, FiniteWindowGroupedCutIndex r) :=
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
      let K := finiteWindowGroupedCut k.2.1 k.2.2
      let ν := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
      b.coord u (finiteWindowTransferWord aux K.colors
        (K.directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)) Fin.elim0 ν)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ V, b.coord u (Q' V) = b.coord u V) →
    (∀ v, HasSum (fun y => b.coord v (Q (Y y))) (b.coord v (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    Summable cut →
    HasSum cut (b.coord u (ordinary w g (j+1) B)) := by
  intro c P T aux z Q Q' b X C Y cut hNeutral hMask hY hScalar hVac hAbs
  have hX : scalarPart (substitute X) = 0 := by
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c B z _ hScalar
  have hEven : parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) := by
    have h := packet9ReferenceSubstitute_even
      (packet9ReferenceShellInput_even w.D B z (finiteWindowOrdinary_even w g B j))
    change parityMap _ (substitute X) = substitute X at h
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, h]
  exact finiteWindowOrdinary_rawCoord_hasSum_of_groupedCuts_atRatio w B hB j z X U hU u hu
    hNeutral hMask hY hX hEven hVac hAbs

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

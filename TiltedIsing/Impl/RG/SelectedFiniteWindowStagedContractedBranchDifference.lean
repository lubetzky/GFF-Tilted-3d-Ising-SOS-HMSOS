-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUntrimmedSymbol
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedOrdinaryDifference
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedOrdinaryDifference
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout

/-! # The normalized grouped contracted branches on the ordinary shell labels -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3 Packet7R1

/-- In a fixed log order, the grouped contracted cuts and the ordinary
Wick labels index the same normalized Taylor-branch differences. -/
theorem finiteWindowGroupedContractedPlaneBranchDifference_eq_wickOrder
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j r : ℕ) (κ ρ : ℝ)
    (U V : SelectedPlaneWords) :
    let R := ((2 : ℝ)^j)⁻¹
    let labels := finiteWindowSelectedOrdinaryWordLabels
    let contacts := nativePositionLocalWordLabels
    let new := nativePositionShellWordLabels labels contacts
    let rows (Y : SelectedPlaneWords) :=
      nativePositionShellCoefficients labels contacts (nativePositionShellGeometryPAtRatio D j z)
        nativePositionTrimGeometryP (1+z) ζ (finiteWindowSelectedOrdinaryWordRows Y)
        (nativePositionContactAtoms contacts (fun _ _ => 0))
    (∑' p : Fin (r+1) → SelectedScalarInputWord,
      ∑' b : {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs},
        let K := finiteWindowGroupedCut p b.val
        let tr := K.trim (fun i => selectedPlaneDirections ∘ (p i).2) (nativePositionSourceDegree_le 0)
        ∑' t : tr.Branch,
          let ν (Y : SelectedPlaneWords) :=
            finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) Y ⟨p,b.val⟩
          nativePositionPlaneLabelMass κ ρ (R/2) (tr.directions t)
            (ζ⁻¹^(K.degree/2) • tr.measure nativePositionTrimGeometryP (ν U) t -
              ζ⁻¹^(K.degree/2) • tr.measure nativePositionTrimGeometryP (ν V) t)) =
    ∑' p : NativePositionShellTuple (fun _ => SelectedScalarInputWord) 0 r,
      ∑' b : NativePositionWickBranch labels 0 p,
        let l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0 :=
          .wick r p b.1.val b.1.property b.2
        nativePositionPlaneLabelMass κ ρ (R/2) (new.directions 0 l)
          (rows U 0 l - rows V 0 l) := by
  intro R labels contacts new rows
  apply tsum_congr
  intro p
  let e : {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs} ≃
      {K : NativePositionRetainedSubset (fun i => (p i).1.val)
        (fun i => Prod.fst ∘ (p i).2) // 0 < K.pairs} :=
    Equiv.subtypeEquiv (nativePositionRetainedSubsetSlotsEquiv
      (fun i => (p i).1.property.1) (fun i => Prod.fst ∘ (p i).2)) (fun _ => Iff.rfl)
  rw [ENNReal.tsum_sigma']
  let F (K : {K : NativePositionRetainedSubset (fun i => (p i).1.val)
      (fun i => Prod.fst ∘ (p i).2) // 0 < K.pairs}) : ℝ≥0∞ :=
    ∑' t : (K.val.trim (fun i => selectedPlaneDirections ∘ (p i).2)
      (nativePositionSourceDegree_le 0)).Branch,
      let l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0 :=
        .wick r p K.val K.property t
      nativePositionPlaneLabelMass κ ρ (R/2) (new.directions 0 l)
        (rows U 0 l - rows V 0 l)
  trans ∑' b, F (e b)
  swap
  · exact e.tsum_eq F
  unfold F
  apply tsum_congr
  intro b
  apply tsum_congr
  intro t
  let K := (e b).val
  let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ (p i).2
  let G := nativePositionShellGeometryPAtRatio D j z
  let a : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
  let μ (Y : SelectedPlaneWords) (i : Fin (r+1)) := Y (p i).1.val 0 (p i).2 Fin.elim0
  have hCoefficient (Y : SelectedPlaneWords)
      (sector : Fin (r+1) → Fin 2) (hSector : sector = fun _ => 0)
      (keep : Fin 0 → Σ i, Fin (sector i).val) :
      K.coefficient G 0 dirs keep
        (fun i => finiteWindowSelectedOrdinaryWordRows Y (sector i) (p i)) (fun _ => 1) a =
      K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ i : Fin (r+1), Fin 0) (μ Y) (fun _ => 1) a := by
    subst sector
    rw [Subsingleton.elim keep Fin.elim0]
    rfl
  have hSector : (nativePositionTupleSector 0 : Fin (r+1) → Fin 2) = fun _ => 0 :=
    funext nativePositionTupleSector_zero
  have hScale : (fun i : Fin (r+1) =>
      if nativePositionTupleSector 0 i = 0 then (1 : ℂ) else (1+z)⁻¹) = fun _ => 1 := by
    funext i
    rw [nativePositionTupleSector_zero, ite_eq_left rfl]
  have hRow (Y : SelectedPlaneWords) :
      rows Y 0 (.wick r p K (e b).property t) =
        ζ⁻¹^(K.degree/2) • (K.trim dirs (nativePositionSourceDegree_le 0)).measure
          nativePositionTrimGeometryP (finiteWindowGroupedOrdinaryCutAt G Y ⟨p,b.val⟩) t := by
    let tr := K.trim dirs (nativePositionSourceDegree_le 0)
    let pack (v : VM K.degree 0) := ζ⁻¹^(K.degree/2) • tr.measure nativePositionTrimGeometryP v t
    have hC := hCoefficient Y (nativePositionTupleSector 0) hSector (@nativePositionTupleSource 0 r)
    have hGrouped : finiteWindowGroupedOrdinaryCutAt G Y ⟨p,b.val⟩ =
        K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ i : Fin (r+1), Fin 0) (μ Y) (fun _ => 1) a := by
      simp only [finiteWindowGroupedOrdinaryCutAt, a, Nat.cast_add, Nat.cast_one]
      rfl
    have hShell : rows Y 0 (.wick r p K (e b).property t) =
        pack (K.coefficient G 0 dirs (@nativePositionTupleSource 0 r)
          (fun i => finiteWindowSelectedOrdinaryWordRows Y (nativePositionTupleSector 0 i) (p i))
          (fun _ => 1) a) := by
      simp only [rows, nativePositionShellCoefficients, ite_true,
        NativePositionRetainedSubset.trimmedCoefficient, hScale]
      rfl
    exact hShell.trans (congrArg pack (hC.trans hGrouped.symm))
  let l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0 :=
    .wick r p K (e b).property t
  exact congrArg₂
    (fun X Y => nativePositionPlaneLabelMass κ ρ (R/2) (new.directions 0 l) (X - Y))
    (hRow U).symm (hRow V).symm

/-- The contracted grouped branch variation uses the unary reserve and the
rooted connected price at the same outgoing divisor. -/
theorem finiteWindowGroupedContractedPlaneBranchDifference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z ζ : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ U V : SelectedPlaneWords,
        let word (Y : SelectedPlaneWords) (p : SelectedScalarInputWord) := Y p.1.val 0 p.2 Fin.elim0
        (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word U p).variation) < ⊤) →
        (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p).variation) < ⊤) →
        let mass (p : SelectedScalarInputWord) := nativePositionPlaneLabelMass κ ρ R
          (selectedPlaneDirections ∘ p.2)
        let E := ∑' p, max (mass p (word U p)) (mass p (word V p))
        let Δ := ∑' p, mass p (word U p - word V p)
        ENNReal.ofReal θ * E ≤ 1/2 →
        (∑' r : ℕ, ∑' p : Fin (r+1) → SelectedScalarInputWord,
          ∑' b : {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs},
            let K := finiteWindowGroupedCut p b.val
            let tr := K.trim (fun i => selectedPlaneDirections ∘ (p i).2) (nativePositionSourceDegree_le 0)
            ∑' t : tr.Branch,
              let ν (Y : SelectedPlaneWords) :=
                finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) Y ⟨p,b.val⟩
              nativePositionPlaneLabelMass κ ρ (R/2) (tr.directions t)
                (ζ⁻¹^(K.degree/2) • tr.measure nativePositionTrimGeometryP (ν U) t -
                  ζ⁻¹^(K.degree/2) • tr.measure nativePositionTrimGeometryP (ν V) t)) ≤
          (ENNReal.ofReal (2560*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) +
            4480 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E) * Δ := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := prescribedPlaneUnaryDifference_le.{0,0} P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneOrdinaryConnectedSeries_differenceMassAtRatio_le P
  let Γ := max Γu Γc
  refine ⟨θ, Γ, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j z ζ D R hNative hz hDiv κ ρ hκ hcap hρΓ U V word hU hV mass E Δ hE
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (hΓu.trans (le_max_left ..))))).trans_le hρΓ
  have hRoot : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3/4)]
    linarith
  have hUnaryReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + ρ/4 ≤ ρ := by
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  have hΓρ : Γ ≤ (ρ/4)^2 := by
    have hS : Real.sqrt Γ ≤ ρ/4 := by
      linarith [Real.sqrt_nonneg Γ]
    rw [← Real.sq_sqrt (show 0 ≤ Γ from zero_le_one.trans (hΓu.trans (le_max_left ..)))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hS 2
  have hConnReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γc ≤ ρ := by
    have hc := Real.sqrt_le_sqrt (show Γc ≤ Γ from le_max_right ..)
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  let labels := finiteWindowSelectedOrdinaryWordLabels
  let contacts := nativePositionLocalWordLabels
  let zero : ∀ n, NativePositionLocalLabel n → ℂ := fun _ _ => 0
  let row := finiteWindowSelectedOrdinaryWordRows
  have hDirs (n : Fin 2) (p : SelectedScalarInputWord) (k : Fin p.1.val) :
      (labels.directions n p k).length ≤ 2 := selectedPlaneDirections_length_le_two _
  have hWord (Y : SelectedPlaneWords)
      (hY : ∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word Y p).variation) < ⊤)
      (n : Fin 2) (p : SelectedScalarInputWord) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(row Y n p).variation) < ⊤ := by
    fin_cases n
    · exact hY p
    · change (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(0 : VM p.1.val 1).variation) < ⊤
      simp
  have hUnary' := hUnary i g j z ζ hNative hz κ hκ (hcap.trans (min_le_left ..)) labels contacts 0
    (row U) (row V) zero zero ρ ρ hρ.le hρ hUnaryReserve ((le_max_left Γu Γc).trans hΓρ)
    (hDirs 0) (hWord U hU 0) (hWord V hV 0)
  have hConnected' := hConnected i g j z ζ hNative hz κ hκ (hcap.trans (min_le_right ..))
    labels (row U) (row V) ρ ρ hρ.le hDirs hConnReserve (hWord U hU) (hWord V hV) hE
  have hUnaryFactor : ENNReal.ofReal (2560*Γu/ρ^2 * nativePositionPlaneTrimConstant κ) ≤
      ENNReal.ofReal (2560*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [show Γu ≤ Γ from le_max_left ..]) (sq_nonneg ρ))
      (nativePositionPlaneTrimConstant_nonneg κ)
  refine (tsum_congr (fun r => finiteWindowGroupedContractedPlaneBranchDifference_eq_wickOrder
    D z ζ j r κ ρ U V)).le.trans ?_
  rw [tsum_eq_zero_add' ENNReal.summable, add_mul]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul' hUnaryFactor le_rfl)
    have hPrice : nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
        (fun l => row U 0 l - row V 0 l) = Δ := rfl
    simp only [ite_eq_left rfl, ite_true, one_pow, one_smul] at hUnary'
    exact hUnary'.trans_eq (congrArg (_ * ·) hPrice)
  · refine (nativePositionPlaneCoefficients_connected_differenceMassAtRatio_le labels contacts D j z ζ κ ρ
      (row U) (row V) zero zero).trans ?_
    exact hConnected'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

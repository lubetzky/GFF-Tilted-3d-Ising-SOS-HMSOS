-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryInductionStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredContactBudget
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumGuard
import TiltedIsing.Impl.Reference.PositionTorusCarryBudget
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Full-cut preparation of an untrimmed ordinary seed -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- At either evaluation period, full cut mass pays the Taylor branches
and the signed restored atoms of the first preparation. The running
ratio belongs to the same fixed physical window throughout. -/
theorem rowsAt_succ_with_fibres_of_fullCutMass
    (w : Window) (hL : 1 ≤ w.L) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (u : ∀ q : SectorWord 0, VM q.1 0)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (u ⟨y.1.val,y.2,Fin.elim0⟩).variation) :
    let U := finiteWindowOrdinaryAsPlaneWords u
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let Q := nativeReceivingLowModeProjection c B j
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors ζ (ν k) l
    let A (l : NativePositionLocalLabel 0) := (∑' k, contact l k) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let M := nativeJetFamilyMass (fun k => (K k).degree) T κ ρ R R d ν
    let bIrr := 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * M
    let bLoc := (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞) *
      (max 1 (72 * ‖ζ⁻¹‖ₑ + 24 * ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ) * M +
        ENNReal.ofReal (ρ^2) * (‖ζ⁻¹‖ₑ * ‖z'‖ₑ))
    (∀ u, HasSum (fun y : SelectedScalarInputWord => b.coord u (Q
      (finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0)))) (b.coord u (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    M < ⊤ → ‖ζ⁻¹‖ ≤ 2 →
    (∃ v, RowsAt w g κ ρ (j+1) B hB bIrr bLoc v ∧
      StagedOrdinaryAuxiliaryStep w g B hB j u v) ∧
      scalarPart (step w B j z (ordinary w g j B)) ≠ 0 ∧
      scalarPart (ordinary w g (j+1) B) = 0 := by
  intro U c T R hR hT hTinst hRTinst hHalfInst aux P z z' ζ X Q b C I K d ν trim G contact A labels
    M bIrr bLoc hRead hScalar hLog hM hDiv
  letI := hTinst
  letI := hRTinst
  letI := hHalfInst
  have hFinite (k : I) : IsFiniteMeasure (ν k).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ hR
      (K k).degree_pos (d k) (ν k) ((ENNReal.le_tsum k).trans_lt hM)
  have hIrr : bIrr < ⊤ := by
    dsimp only [bIrr]
    finiteness
  have hLoc : bLoc < ⊤ := by
    dsimp only [bLoc]
    finiteness
  have hBranch := nativePositionTorusCarry_trimmedMass_le trim (fun k => (K k).degree_pos)
    (fun k => (K k).degree_even) T κ ρ R hκ hρ.le hR 1 ζ
    (by simpa only [mul_one] using hDiv) ν hFinite
  simp only [one_pow, one_smul] at hBranch
  have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hContact := (nativePositionRestoredContactBatch_weighted_half_le 0
    (fun k => (K k).degree) d trim (fun k => (K k).colors) ν T κ ρ R
    hR hR1 hκ hρ z' hM).2
  have hAtomic : nativeJetFamilyMass (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2)
      (labels.directions 0) (fun l => VectorMeasure.dirac 0 (A l)) ≤ bLoc := by
    unfold nativeJetFamilyMass
    rw [tsum_fintype]
    refine le_trans ?_ hContact
    apply Finset.sum_le_sum
    intro l _
    let : Nonempty (Fin (labels.degree 0 l) ⊕ Fin 0) := ⟨.inl ⟨0,labels.positive 0 l⟩⟩
    rw [nativeJetMass_dirac_contact (by infer_instance)]
    unfold nativeJetContactWeight
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl
  obtain ⟨v,hRows,hFibre⟩ :=
    rowsAt_succ_of_cutMass_and_contacts w hL g B hB j κ ρ ρ hκ hρ hρ U hU
      bIrr bLoc hIrr hLoc hRead hScalar hLog hM hBranch hAtomic
  exact ⟨⟨v,hRows,hFibre⟩,finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g B j hScalar hLog⟩

/-- Full-cut preparation with just the masked rows and vacuum conclusions. -/
theorem rowsAt_succ_of_fullCutMass
    (w : Window) (hL : 1 ≤ w.L) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (U : SelectedPlaneWords)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let Q := nativeReceivingLowModeProjection c B j
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors ζ (ν k) l
    let A (l : NativePositionLocalLabel 0) := (∑' k, contact l k) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let M := nativeJetFamilyMass (fun k => (K k).degree) T κ ρ R R d ν
    let bIrr := 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * M
    let bLoc := (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞) *
      (max 1 (72 * ‖ζ⁻¹‖ₑ + 24 * ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ) * M +
        ENNReal.ofReal (ρ^2) * (‖ζ⁻¹‖ₑ * ‖z'‖ₑ))
    (∀ u, HasSum (fun y : SelectedScalarInputWord => b.coord u (Q
      (finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0)))) (b.coord u (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    M < ⊤ → ‖ζ⁻¹‖ ≤ 2 →
    (∃ v, RowsAt w g κ ρ (j+1) B hB bIrr bLoc v) ∧
      scalarPart (step w B j z (ordinary w g j B)) ≠ 0 ∧
      scalarPart (ordinary w g (j+1) B) = 0 := by
  intro c T R hR hT hTinst hRTinst hHalfInst aux P z z' ζ X Q b C I K d ν trim G contact A labels
    M bIrr bLoc hRead hScalar hLog hM hDiv
  let u (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
  obtain ⟨⟨v,hv⟩,hVac,hZero⟩ := rowsAt_succ_with_fibres_of_fullCutMass w hL g B hB j κ ρ hκ hρ u hU
    hRead hScalar hLog hM hDiv
  exact ⟨⟨v,hv.1⟩,hVac,hZero⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

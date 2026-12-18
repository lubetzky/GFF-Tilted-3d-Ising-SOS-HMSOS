-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
import TiltedIsing.Impl.RG.SelectedFiniteWindowLabelledVacuumLog
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumGuard
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass

/-! # Ordinary vacuum guards on the common prepared table -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A small grouped table with a masked signed read supplies the vacuum
logarithm on the same prepared algebra input and incoming ratio. -/
theorem finiteWindowOrdinaryVacuumLog_of_weightedMass_and_maskedRead_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (κ ρ S : ℝ)
        (hS : 0 < S) (j : ℕ) (cap : ℝ≥0∞)
        (v : ∀ y : SectorWord 0, VM y.1 0),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let R := ((2 : ℝ)^j)⁻¹
        let T := c/2*S
        let mask := nativeReceivingLowModeProjection c S j
        let aux : Window := ⟨D,S,hS,0⟩
        ∀ (z : ℂ) (X : Alg (irDim c S)),
        0 ≤ κ → 16*Real.sqrt Γ ≤ ρ → 1 ≤ ((2 : ℝ)^j)⁻¹*S → ‖z‖ ≤ 1/2 →
        cap < ⊤ → ENNReal.ofReal θ*(cap) ≤ 2⁻¹ →
        nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) T κ ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ cap →
        (∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u (mask
          (finiteWindowTransferWord aux (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
            Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord u (mask X))) →
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c S j z) (substitute X) n)‖) := by
  obtain ⟨Γ,θ,hΓ,hθ,H⟩ := selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio P
  refine ⟨Γ,θ,hΓ,hθ,?_⟩
  intro i κ ρ S hS j cap v D c Q R T mask aux z X hκ hρ hSide hz hBA hSmall hFullMass hRead
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hS
  have hRT : 0 < ((2 : ℝ)^j)⁻¹*(packet7InitialRadius D/2*S) := mul_pos hR hT
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨hRT⟩
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0:ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  let ix (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have hix : Function.Injective ix := by
    rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨f',hf'⟩,β'⟩ h
    have hff : f = f' := congrArg Sigma.fst h
    subst f'
    have hβ : β = β' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    subst β'
    rfl
  let mass (q : SectorWord 0) :=
    nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) (v q)
  have hMass : (∑' q, mass q) ≤ cap := by
    simpa only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT), nativeJetFamilyMass, mass] using hFullMass
  let dirs (p : SelectedScalarInputWord) := selectedPlaneDirections ∘ p.2
  let row (p : SelectedScalarInputWord) := v (ix p)
  let (p : SelectedScalarInputWord) : IsFiniteMeasure (row p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρpos hR p.1.property.2
      (dirs p) (row p) (((ENNReal.le_tsum (ix p)).trans hMass).trans_lt hBA)
  have hRaw : (∑' p, ordinaryJetMass T κ ρ R R (dirs p) (row p)) ≤ cap := by
    simp only [← nativeJetMass_zeroSources]
    exact (ENNReal.tsum_comp_le_tsum_of_injective hix mass).trans hMass
  have hTransfer : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
  dsimp only [aux,mask] at hRead
  simp only [hTransfer,finiteWindowTransferWord_zeroTransfer_eq_paired] at hRead
  have hLog := H i z j hS X hz hSide κ ρ hκ hρ
    (fun p : SelectedScalarInputWord => p.1.val) (fun p => p.1.property.2)
    (fun p => p.1.property.1) (fun p => Prod.fst ∘ p.2) dirs
    (fun p k => selectedPlaneDirections_length_le_two (p.2 k)) row
    (hRaw.trans_lt hBA) ((mul_le_mul' le_rfl hRaw).trans hSmall)
    (fun u => (hRead u).summable.norm) hRead
  exact hLog

/-- Small prepared row mass gives the scalar-log summability at the
evaluation period and propagates the ordinary scalar guard there. -/
theorem finiteWindowOrdinaryVacuumLog_of_weightedMass_and_maskedRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ ρ L S : ℝ)
        (hL : 0 < L) (hS : 0 < S) (M j : ℕ) (B A : ℝ≥0∞)
        (v : ∀ y : SectorWord 0, VM y.1 0),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,M⟩
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let z := zAt w g j
        let X := gmt20NativeShellInput Q c S z (ordinary w g j S)
        let R := ((2 : ℝ)^j)⁻¹
        let T := c/2*S
        let mask := nativeReceivingLowModeProjection c S j
        let aux : Window := ⟨D,S,hS,M⟩
        0 ≤ κ → 16*Real.sqrt Γ ≤ ρ → 1 ≤ ((2 : ℝ)^j)⁻¹*S → ‖z‖ ≤ 1/2 →
        B+A < ⊤ → ENNReal.ofReal θ*(B+A) ≤ 2⁻¹ →
        nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) T κ ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ B+A →
        (∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u (mask
          (finiteWindowTransferWord aux (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
            Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord u (mask X))) →
        scalarPart (ordinary w g j S) = 0 →
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c S j z) (substitute X) n)‖) ∧
        scalarPart (step w S j z (ordinary w g j S)) ≠ 0 ∧
        scalarPart (ordinary w g (j+1) S) = 0 := by
  obtain ⟨Γ,θ,hΓ,hθ,H⟩ := finiteWindowOrdinaryVacuumLog_of_weightedMass_and_maskedRead_atRatio P
  refine ⟨Γ,θ,hΓ,hθ,?_⟩
  intro i g κ ρ L S hL hS M j B A v D w c Q z X R T mask aux hκ hρ hSide hz hBA hSmall hFullMass hRead hScalar
  have hLog := H i κ ρ S hS j (B+A) v z X hκ hρ hSide hz hBA hSmall hFullMass hRead
  exact ⟨hLog,finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g S j hScalar hLog⟩

/-- Small prepared rows give the scalar-log and vacuum guards at their
evaluation period. -/
theorem rowsAt_vacuumLog_of_small_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ ρ L S : ℝ)
        (hL : 0 < L) (hS : 0 < S) (M j : ℕ) (B A : ℝ≥0∞)
        (v : ∀ y : SectorWord 0, VM y.1 0),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,M⟩
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let z := zAt w g j
        let X := gmt20NativeShellInput Q c S z (ordinary w g j S)
        0 ≤ κ → 16*Real.sqrt Γ ≤ ρ → 1 ≤ ((2 : ℝ)^j)⁻¹*S → ‖z‖ ≤ 1/2 →
        B+A < ⊤ → ENNReal.ofReal θ*(B+A) ≤ 2⁻¹ →
        RowsAt w g κ ρ j S hS B A v →
        scalarPart (ordinary w g j S) = 0 →
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c S j z) (substitute X) n)‖) ∧
        scalarPart (step w S j z (ordinary w g j S)) ≠ 0 ∧
        scalarPart (ordinary w g (j+1) S) = 0 := by
  obtain ⟨Γ,θ,hΓ,hθ,H⟩ := finiteWindowOrdinaryVacuumLog_of_weightedMass_and_maskedRead P
  refine ⟨Γ,θ,hΓ,hθ,?_⟩
  intro i g κ ρ L S hL hS M j B A v D w c Q z X hκ hρ hSide hz hBA hSmall hv hScalar
  exact H i g κ ρ L S hL hS M j B A v hκ hρ hSide hz hBA hSmall hv.1 hv.2.2.2.2 hScalar

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

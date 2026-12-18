-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPreparedPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedVacuumLog
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel

/-! # Vacuum logarithm summability on the ordinary prepared table -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The signed ordinary prepared input and its own mass pay the vacuum
logarithm used in its successor, at the actual incoming ratio. -/
theorem selectedFiniteWindowPreparedVacuumLog_summable_of_ordinaryPreparedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        {L : ℝ} (hL : 0 < L) (N : ℕ) (κ ρ : ℝ)
        (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (B A : ℝ≥0∞)
        (v : ∀ y : SectorWord 0, VM y.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let c := packet7InitialRadius w.D
      let Q := packet7C3Parameters w.D
      let z := zAt w g j
      let R := ((2 : ℝ)^j)⁻¹
      let X := gmt20NativeShellInput Q c L z (logNormalized (packet9PilotAmplitudeHistory w g J 0 j))
      0 ≤ κ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ → ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      B < ⊤ → A < ⊤ → ENNReal.ofReal θ * (B+A) ≤ (2 : ℝ≥0∞)⁻¹ →
      FiniteWindowOrdinaryPreparedRows w g J κ ρ j B A v →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z) (substitute X) n)‖) := by
  obtain ⟨Γ, θ, hΓ, hθ, H⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_labelledInput P
  refine ⟨Γ,θ,hΓ,hθ,?_⟩
  intro i g j L hL N κ ρ J B A v w c Q z R X hκ hρ hρΓ hz hSize hB hA hSmall hv
  have hJ : J = Fin.elim0 := Subsingleton.elim _ _
  subst J
  let T := c/2*L
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hL
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRT : 0 < R*T := mul_pos hR hT
  haveI : Fact (0 < T) := ⟨hT⟩
  haveI : Fact (0 < R*T) := ⟨hRT⟩
  let ix (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  let mass (y : SectorWord 0) := nativeJetMass T κ ρ R R
    (selectedPlaneDirections ∘ y.2.1) (v y)
  have hM : (∑' y, mass y) ≤ B+A := by
    have hRT' : 0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius w.D / 2 * w.L) := hRT
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT', nativeJetFamilyMass, mass] using hv.1
  have hMFin := hM.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hA⟩)
  have hix : Function.Injective ix := by
    rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨f',hf'⟩,β'⟩ he
    have hff : f = f' := congrArg Sigma.fst he
    subst f'
    have hβ : β = β' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    subst β'
    rfl
  let d (p : SelectedScalarInputWord) := selectedPlaneDirections ∘ p.2
  let row (p : SelectedScalarInputWord) := v (ix p)
  haveI (p : SelectedScalarInputWord) : IsFiniteMeasure (row p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR p.1.property.2
      (d p) (row p) ((ENNReal.le_tsum (ix p)).trans_lt hMFin)
  have hRaw : (∑' p, ordinaryJetMass T κ ρ R R (d p) (row p)) ≤ B+A := by
    simp only [← nativeJetMass_zeroSources]
    exact (ENNReal.tsum_comp_le_tsum_of_injective hix mass).trans hM
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  have hPair (p : SelectedScalarInputWord) :
      nativeOrdinaryPairedJetWord c L T a (Prod.fst ∘ p.2) (d p) (row p) =
        finiteWindowTransferWord w (Prod.fst ∘ p.2) (d p) Fin.elim0 (row p) := by
    have hzero : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
    rw [hzero, finiteWindowTransferWord_zeroTransfer_eq_paired]
    rfl
  have hRead (u : Finset (Fin (4*irDim c L))) :
      HasSum (fun p => (basis _).coord u (nativeReceivingLowModeProjection c L j
        (nativeOrdinaryPairedJetWord c L T a (Prod.fst ∘ p.2) (d p) (row p))))
        ((basis _).coord u (nativeReceivingLowModeProjection c L j X)) := by
    simpa only [hPair] using hv.2.2.2.2 u
  exact H i g j hL N hz hSize κ ρ hκ hρΓ (fun p : SelectedScalarInputWord => p.1.val)
    (fun p => p.1.property.2) (fun p => p.1.property.1) (fun p => Prod.fst ∘ p.2) d
    (fun p k => selectedPlaneDirections_length_le_two (p.2 k)) row
    (hRaw.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hA⟩))
    ((mul_le_mul' le_rfl hRaw).trans hSmall) (fun u => (hRead u).summable.norm) hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

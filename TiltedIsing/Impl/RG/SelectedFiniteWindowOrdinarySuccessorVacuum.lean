-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedVacuumLog
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # The zero-source vacuum log from the physical ordinary table -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem hasSum_masked_paired_of_full {I A : Type*} (read masked : A → ℂ)
    (rows paired : I → A) (X Y : A) (r : ℂ) (hMask : ∀ v, masked v = r * read v)
    (hPair : ∀ p, paired p = rows p) (hX : X = Y)
    (hSum : HasSum (fun p => read (rows p)) (read Y)) :
    HasSum (fun p => masked (paired p)) (masked X) := by
  simp only [hMask,hPair,hX]
  exact hSum.mul_left r

/-- The vacuum series at the incoming ratio is summable under the
physical ordinary word price. Its signed input is the very table used
by the physical transfer. -/
theorem selectedFiniteWindowPreparedVacuumLog_summable_of_ordinarySuccessorTable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (κ κ' ρ : ℝ), 0 ≤ κ' → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := Fin.elim0
      ∀ O : FiniteWindowOrdinarySuccessorTable D g κ κ' ρ j,
      ENNReal.ofReal θ * (∑' p, envelopeActivity ρ 1 j O.price p) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        ‖zAt w g j‖ ≤ 1/2 ∧
        logNormalized (packet9PilotAmplitudeHistory w g J 0 j) = ordinary w g j L) →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let z := zAt w g j
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput Q c L z
            (logNormalized (packet9PilotAmplitudeHistory w g J 0 j)))) n)‖) := by
  classical
  obtain ⟨Γ,θ,hΓ,hθ,H⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_labelledInput P
  refine ⟨Γ,θ,hΓ,hθ,?_⟩
  intro i g j κ κ' ρ hκ' hρ hρΓ D c Q J O hSmall hZero
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := stagedScale_pos j
  have hSize : ∀ᶠ L : ℝ in atTop, 1 ≤ R*L :=
    (tendsto_id.const_mul_atTop hR).eventually_ge_atTop 1
  filter_upwards [O.physical_rows,hZero,hSize,packet8_fixedShell_eventually_lt_jointStop D j] with L hL hZ hSize hJ hpos
  filter_upwards [(hL hpos).2.1,hZ hpos] with N hN hZ
  let w : Window := ⟨D,L,hpos,N⟩
  let T := c/2*L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hpos⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let u := O.cutoff w j
  let d (p : SelectedScalarInputWord) := selectedPlaneDirections ∘ p.2
  let idx (p : SelectedScalarInputWord) : PlaneInputIndex := ⟨p.1.val,0,p.2,Fin.elim0⟩
  let row (p : SelectedScalarInputWord) := u ⟨p.1.val,p.2,Fin.elim0⟩
  have hix : Function.Injective idx := by
    rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨f',hf'⟩,β'⟩ he
    have hf₁ : f = f' := congrArg Sigma.fst he
    subst f'
    have hβ : β = β' := congrArg (fun x => x.2.1) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    subst β'
    rfl
  let mass (p : SelectedScalarInputWord) := ordinaryJetMass T κ' ρ R R (d p) (row p)
  have hPrice (p : SelectedScalarInputWord) : mass p ≤ envelopeActivity ρ 1 j O.price (idx p) := by
    let he := p.1.property.1
    let hf := p.1.property.2
    have hCoef := torusReceivingActivity_eq_nativeJetMass T κ' ρ j (finiteWindowOrdinaryAsPlaneWords u)
      p.2 (Fin.elim0 : Fin 0 → Fin 3) he hf (by decide : 0 ≤ 2)
    have hEq : mass p = envelopeActivity ρ 1 j (torusReceivingWordMass T κ' j (finiteWindowOrdinaryAsPlaneWords u))
        (idx p) := by
      simpa only [Nat.factorial_zero,Nat.cast_one,inv_one,ENNReal.ofReal_one,one_mul,
        nativeJetMass_zeroSources,finiteWindowOrdinaryAsPlaneWords] using hCoef.symm
    rw [hEq]
    have hBound := hN.2 ⟨p.1.val,p.2,Fin.elim0⟩ he hf
    change torusReceivingWordMass T κ' j (finiteWindowOrdinaryAsPlaneWords u) (idx p) ≤ O.price (idx p) at hBound
    obtain ⟨⟨f,hf'⟩,β⟩ := p
    simp only [envelopeActivity,idx,ite_eq_left (show Even f ∧ 0 < f ∧ 0 ≤ 2 from ⟨hf'.1,hf'.2,by decide⟩)]
    exact mul_le_mul' le_rfl hBound
  have hMass : (∑' p, mass p) ≤ ∑' p, envelopeActivity ρ 1 j O.price p :=
    (ENNReal.tsum_le_tsum hPrice).trans (ENNReal.tsum_comp_le_tsum_of_injective hix _)
  have hMF := hMass.trans_lt O.activity_lt_top
  haveI (p : SelectedScalarInputWord) : IsFiniteMeasure (row p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ' ρ R R hκ' hρ hR p.1.property.2
      (d p) (row p) (by
        rw [nativeJetMass_zeroSources]
        exact ((ENNReal.le_tsum (f := mass) p).trans_lt hMF))
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  let X := gmt20NativeShellInput Q c L (zAt w g j) (logNormalized (packet9PilotAmplitudeHistory w g J 0 j))
  let Q' := nativeReceivingLowModeProjection c L j
  have hPair (p : SelectedScalarInputWord) :
      nativeOrdinaryPairedJetWord c L T a (Prod.fst ∘ p.2) (d p) (row p) =
        finiteWindowTransferWord w (Prod.fst ∘ p.2) (d p) Fin.elim0 (row p) := by
    rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
      finiteWindowTransferWord_zeroTransfer_eq_paired]
    rfl
  have hRead (k : Finset (Fin (4*irDim c L))) : HasSum (fun p => (basis _).coord k (Q'
      (nativeOrdinaryPairedJetWord c L T a (Prod.fst ∘ p.2) (d p) (row p)))) ((basis _).coord k (Q' X)) := by
    obtain ⟨r,_,hMask⟩ := coord_receivingProjection c L j k
    let rows (p : SelectedScalarInputWord) :=
      finiteWindowTransferWord w (Prod.fst ∘ p.2) (d p) Fin.elim0 (row p)
    let paired (p : SelectedScalarInputWord) :=
      nativeOrdinaryPairedJetWord c L T a (Prod.fst ∘ p.2) (d p) (row p)
    have hX : X = gmt20NativeShellInput Q c L (zAt w g j) (ordinary w g j L) :=
      congrArg (gmt20NativeShellInput Q c L (zAt w g j)) hZ.2
    exact hasSum_masked_paired_of_full ((basis _).coord k) (fun v => (basis _).coord k (Q' v))
      rows paired X _ r hMask hPair hX ((hN.1 j (hJ hpos N)).2 k)
  exact H i g j hpos N hZ.1 hSize κ' ρ hκ' hρΓ (fun p : SelectedScalarInputWord => p.1.val)
    (fun p => p.1.property.2) (fun p => p.1.property.1) (fun p => Prod.fst ∘ p.2) d
    (fun p l => selectedPlaneDirections_length_le_two (p.2 l)) row hMF
    ((mul_le_mul' le_rfl hMass).trans hSmall) (fun k => (hRead k).summable.norm) hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

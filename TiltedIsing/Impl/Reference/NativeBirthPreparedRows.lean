-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeBirthActivity
public import TiltedIsing.Impl.Reference.NativeColumnBoundedStep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeBirthTransport
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.PositionShellStepReads
import Mathlib.Tactic

/-! # Signed and centered rows of the selected local birth -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeUnitBirth_inputCoords
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)] {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
    (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Q := nativeReceivingLowModeProjection c L k
    let labels := nativeSeedLabels ord (decide (w = 1))
    let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g k)
    let X := nativePositionTorusTrackTarget D g 1 0 k L 0
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
      HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
        (ord.colors 0 l) (ord.directions 0 l) (U₀ l))) (read (Q X))) →
    ∀ (m : Fin 2) v, HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord
      c L T a (labels.colors m l) (labels.directions m l) (U m l))))
      ((basis _).coord v (Q (if m = 0 then X else nativeSourceUnit D g w L k))) := by
  intro c T a Q labels U X hOrd m v
  fin_cases m
  · exact hasSum_maskedCoord_of_maskedReads c L k _ _ hOrd v
  · change HasSum (fun l : PUnit => (basis _).coord v (Q (nativeSuccessorPairedJetWord c L T a
        (labels.colors 1 l) (labels.directions 1 l) (U 1 l))))
      ((basis _).coord v (Q (nativeSourceUnit D g w L k)))
    rw [← nativeSourceUnitAtomWord_eq D g w hL k]
    exact hasSum_unique _

private theorem nativeUnitBirth_atomMass_lt_top
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (k : ℕ) (T κ ρ R : ℝ)
    (hR : 0 < R) [Fact (0 < R*T)] {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
    (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let labels := nativeSeedLabels ord (decide (w = 1))
    let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g k)
    nativeJetFamilyMass (labels.degree 1) T κ ρ R R (labels.directions 1) (U 1) < ⊤ := by
  intro labels U
  change (∑' l : PUnit, nativeJetMass T κ ρ R R (labels.directions 1 l) (U 1 l)) < ⊤
  rw [tsum_eq_single PUnit.unit (fun l hl => (hl (Subsingleton.elim l PUnit.unit)).elim)]
  rw [show nativeJetMass T κ ρ R R (labels.directions 1 PUnit.unit) (U 1 PUnit.unit) =
    ENNReal.ofReal (ρ^2) * ‖nativeSourceUnitAtomAmplitude D g k‖ₑ from
    nativeJetMass_markedPairAtom _ _ _ _ _ hR _]
  finiteness

/-- The actual local unit gives both the centered receiving rows and
the direct-carry-subtracted readout, with an activity-linear bound. -/
theorem selectedNativeUnitBirth_preparedRows_of_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧ 0 < δ ∧
    ∀ κ ρ e : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      0 ≤ e → θ*e ≤ 1/2 →
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ (L : ℝ) (hL : 0 < L),
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
      let T := c/2*L
      1 ≤ T → 1 < R*T →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi/T ≤ (1/1000)*(R/2) →
      ∀ {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
        (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l k, (ord.directions 0 l k).length ≤ 2) →
      let E := nativeJetFamilyMass (ord.degree 0) T κ ρ R R (ord.directions 0) U₀
      E ≤ ENNReal.ofReal e →
      let X := nativePositionTorusTrackTarget D g 1 0 j L 0
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      let Q := nativeReceivingLowModeProjection c L j
      let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
          (ord.colors 0 l) (ord.directions 0 l) (U₀ l))) (read (Q X))) →
      let labels := nativeSeedLabels ord (decide (w = 1))
      let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let unit := nativeSourceUnit D g w L j
      let Y := nativeReceivingRemainder D g w L j unit
      let rows := nativePositionColumnRowsT labels D g w j L U unit
      let Q' := nativeReceivingLowModeProjection c L (j+1)
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q' z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
          (new.colors 1 l) (new.directions 1 l) (rows 1 l))) (read (Q' Y))) ∧
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1)
        ≤ ENNReal.ofReal M * E ∧
      ‖nativeBirthColumn D g w L j j‖ₑ ≤ ENNReal.ofReal M * E := by
  obtain ⟨θs, Γs, κs, ds, hθs, hΓs, hκs, hds, hShell⟩ :=
    selectedPositionColumn_boundedStep_of_finiteMass P
  obtain ⟨θb, Γb, κb, hθb, hΓb, hκb, hBirth⟩ :=
    selectedNativeUnitBirth_mass_and_readout_le_of_activity P
  obtain ⟨dt, hdt, hBirthTurn⟩ := selectedBirthIterate_quarterTurn P
  let θ := max θs θb
  let Γ := max Γs Γb
  refine ⟨θ, Γ, min κs κb, min ds dt, hθs.trans_le (le_max_left ..),
    le_trans hΓs (le_max_left ..), lt_min hκs hκb, lt_min hds hdt, ?_⟩
  intro κ ρ e hκ hcap hρ hρΓ he hθe
  have hWeight (G : ℝ) (hG : G ≤ Γ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
  have hSmall (t : ℝ) (ht : t ≤ θ) := (mul_le_mul_of_nonneg_right ht he).trans hθe
  obtain ⟨_, _, _, _, hStep⟩ := hShell κ ρ e hκ (hcap.trans (min_le_left ..)) hρ
    (hWeight Γs (le_max_left ..)) he (hSmall θs (le_max_left ..))
  obtain ⟨M, hM, hBirthStep⟩ := hBirth κ ρ hκ (hcap.trans (min_le_right ..)) hρ
    (hWeight Γb (le_max_right ..))
  refine ⟨M, hM, ?_⟩
  intro i g w j D c R hg hz hz' L hL _ _ _ T hSide hRT hModes hπ I ord U₀
    hDirs₀ E hM₀ X hUV hVac hLog Q a hOrd labels U new unit Y rows Q'
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hDirs := nativeSeedLabels_directions_length_le ord (decide (w = 1)) hDirs₀
  have hCoords := nativeUnitBirth_inputCoords D g w j hL ord U₀ hOrd
  have hMarkFin := nativeUnitBirth_atomMass_lt_top D g w j T κ ρ R hR ord U₀
  have hEq : nativeBirthIterate D g w L (j+1) j = Y := by
    simp only [nativeBirthIterate, sourceRemainderEvolution_self, LinearMap.id_apply, Y, unit]
  have hCharge : nativeChargeMap c L Y = Y := by
    rw [← hEq]
    exact nativeChargeMap_birthIterate D g w L (j+1) j
  have hTurn : packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y =
      (Complex.I * ((w : ℤ) : ℂ)) • Y := by
    rw [← hEq]
    exact hBirthTurn i g (hg.trans_le (min_le_right ..)) w L hL hSide (j+1) j
  obtain ⟨hRows, _, _, hRaw, hCorner, _⟩ := @hStep i g w j (hg.trans_le (min_le_left ..)) hz hz'
    L hL inferInstance inferInstance inferInstance hSide hRT hModes hπ
    _ labels U unit hDirs (Or.inr fun _ _ => ⟨_, rfl⟩) hM₀ hMarkFin
    (parityMap_nativeSourceUnit D g w L j) (nativeOrdinaryTranslate_nativeSourceUnit D g w L j T)
    hUV hVac hLog hCoords hCharge hTurn
  let A := (24/25 : ℝ)*ρ
  let Ework := nativeJetFamilyMass (ord.degree 0) T κ A R R (ord.directions 0) U₀
  have hE : Ework ≤ E := by
    have hW : A * Real.sqrt ‖(1 : ℂ)‖ ≤ ρ := by simp only [A, norm_one, Real.sqrt_one, mul_one]; linarith
    simpa only [one_pow, one_smul] using nativePosition_scaledInputFamilyMass_le_of_degreeReserve
      (ord.degree 0) (ord.even 0) (ord.directions 0) T κ R A ρ (by dsimp [A]; positivity) 1 hW U₀
  have hActivity : ENNReal.ofReal θb * Ework ≤ 1/2 := by
    refine (mul_le_mul' le_rfl (hE.trans hM₀)).trans ?_
    rw [← ENNReal.ofReal_mul hθb.le]
    exact (ENNReal.ofReal_le_ofReal (hSmall θb (le_max_right ..))).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num)
  obtain ⟨hMass, hDiagonal⟩ := @hBirthStep i g w j hz hz' L hL
    inferInstance inferInstance inferInstance hRT hModes hπ _ ord U₀ hDirs₀
    ((hE.trans hM₀).trans_lt ENNReal.ofReal_lt_top) hActivity hCharge hTurn hRaw hCorner
  exact ⟨hRows, hMass.trans (mul_le_mul' le_rfl hE), hDiagonal.trans (mul_le_mul' le_rfl hE)⟩

end TiltedIsing.Impl.Reference.Packet7R1

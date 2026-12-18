-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnBoundedStep
import TiltedIsing.Impl.Reference.NativeColumnSeedLabels
import TiltedIsing.Impl.Reference.PositionShellStepReads
import Mathlib.Tactic

/-! # Finite-step preservation of the native marked receiving rows -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Signed marked words representing the actual receiving projection of
a finite-volume marked input, with a finite mass. At positive depth its
relevant labels are coincidence atoms. -/
@[expose] def NativeMarkedReceivingRep (D : AdaptedInfraredCutoffData) (κ ρ : ℝ)
    (j : ℕ) (L : ℝ) (x : Alg (irDim (packet7InitialRadius D) L)) (m : ℝ≥0∞) : Prop :=
  let c := packet7InitialRadius D
  let T := c/2*L
  let R := ((2 : ℝ)^j)⁻¹
  let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  ∃ (J : Fin 2 → Type) (marked : NativePositionWordLabels J)
    (U : ∀ v : J 1, VectorMeasure ((Fin (marked.degree 1 v) ⊕ Fin 1) → ℝ × ℝ) ℂ),
    (∀ v q, (marked.directions 1 v q).length ≤ 2) ∧
    (j = 0 ∨ ∀ v, ¬ NativePositionIrrelevantLabel marked 1 v →
      ∃ γ, U v = VectorMeasure.dirac 0 γ) ∧
    let mass := nativeJetFamilyMassAt (marked.degree 1) T κ ρ R R (marked.directions 1) U
    mass < ⊤ ∧ mass ≤ m ∧
    ∀ (h : 0 < T) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      haveI : Fact (0 < T) := ⟨h⟩
      let Q := nativeReceivingLowModeProjection c L j
      (∀ z, read (Q z) = read z) →
      HasSum (fun v => read (nativeSuccessorPairedJetWord c L T a
        (marked.colors 1 v) (marked.directions 1 v) (U v))) (read (Q x))

/-- The ordinary shell budget lets a finite represented marked input
advance to the centered native successor. Positive depths use the sharp
source-path rate when the two activity reserves hold. -/
theorem selectedNativeMarkedReceivingRep_step_of_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧ 0 < δ ∧
    ∀ κ ρ e : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      0 ≤ e → θ*e ≤ 1/2 →
      512*Γ/(((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 →
      64*nativePositionTorusTrimCost κ*θ*e ≤ 3/100 →
    ∃ C B : ℝ≥0∞, C < ⊤ ∧ B < ⊤ ∧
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
      nativeJetFamilyMass (ord.degree 0) T κ ρ R R (ord.directions 0) U₀ ≤ ENNReal.ofReal e →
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
      ∀ (x : Alg (irDim c L)) (m : ℝ≥0∞), NativeMarkedReceivingRep D κ ρ j L x m →
      parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
      let y := nativeReceivingRemainder D g w L j x
      nativeChargeMap c L y = y →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL y = (Complex.I * ((w : ℤ) : ℂ)) • y →
      NativeMarkedReceivingRep D κ ρ (j+1) L y
        ((if j = 0 then C else ENNReal.ofReal (decay (3/4)))*m) ∧
      ‖nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)‖ₑ ≤ B*m := by
  obtain ⟨θ, Γ, cap, δ, hθ, hΓ, hcap, hδ, hShell⟩ := selectedPositionColumn_boundedStep_of_finiteMass P
  refine ⟨θ, Γ, cap, δ, hθ, hΓ, hcap, hδ, ?_⟩
  intro κ ρ e hκ hcap' hρ hρΓ he hθe hUnary hConn
  obtain ⟨C, B, hC, hB, hStep⟩ := hShell κ ρ e hκ hcap' hρ hρΓ he hθe
  refine ⟨C, B, hC, hB, ?_⟩
  intro i g w j D c R hg hz hz' L hL _ _ _ T hSide hRT hModes hπ I ord U₀
    hDirs₀ hM₀ X hUV hVac hLog Q a hOrd x m hRep hx hTrans y hCharge hTurn
  obtain ⟨J, marked, U₁, hDirs₁, hAtom, hFin, hM₁, hRows₁⟩ := hRep
  let labels := nativeColumnLabels ord marked
  let U := nativeColumnWords ord marked U₀ U₁
  have hDirs (m : Fin 2) : ∀ l q, (labels.directions m l q).length ≤ 2 := by
    fin_cases m
    · exact hDirs₀
    · exact hDirs₁
  have hp := (Fact.out : 0 < R*T)
  rw [nativeJetFamilyMassAt, dite_eq_left hp] at hFin hM₁
  have hCoords (m : Fin 2) v : HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord
        c L T a (labels.colors m l) (labels.directions m l) (U m l))))
      ((basis _).coord v (Q (if m = 0 then X else x))) := by
    fin_cases m
    · exact hasSum_maskedCoord_of_maskedReads c L j _ _ hOrd v
    · exact hasSum_maskedCoord_of_maskedReads c L j _ _ (hRows₁ (Fact.out : 0 < T)) v
  obtain ⟨hRows, hMass, hProbe, _, _, hSharp⟩ := @hStep i g w j hg hz hz'
    L hL inferInstance inferInstance inferInstance hSide hRT hModes hπ
    _ labels U x hDirs hAtom hM₀ hFin hx hTrans hUV hVac hLog hCoords hCharge hTurn
  let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let rows := nativePositionColumnRowsT labels D g w j L U x
  have hNext : ((2 : ℝ)^(j+1))⁻¹ = R / 2 := by simp only [R, pow_succ, mul_inv_rev]; ring
  refine ⟨⟨_, new, rows 1, nativePositionShellWordLabels_directions_length_le_two labels
    nativePositionLocalWordLabels hDirs nativePositionLocalWordLabels_directions_length_le_two 1,
    Or.inr (nativePositionColumnRowsT_dirac_of_relevant labels D g w j L U x), ?_, ?_, ?_⟩,
    hProbe.trans (mul_le_mul' le_rfl hM₁)⟩
  · rw [hNext, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R/2)*T)]
    exact hMass.trans_lt (ENNReal.mul_lt_top hC hFin)
  · rw [hNext, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R/2)*T)]
    split_ifs with hj
    · exact hMass.trans (mul_le_mul' le_rfl hM₁)
    · exact (hSharp (Nat.pos_of_ne_zero hj) hUnary hConn).trans (mul_le_mul' le_rfl hM₁)
  · intro h read Q' hMask
    exact hRows read hMask

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthRows
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthRead
import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthSymmetry
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

set_option backward.isDefEq.respectTransparency false in
/-- On the signed birth family's plane labels, a finite retained-label
price gives the torus read on the next mask. Opposite transfers preserve
translation invariance of the actual mixed step. -/
theorem selectedEarlierJoinMovingBirth_masked_hasSum_of_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (j : ℕ) (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let w : Window := ⟨D,L,hL,0⟩
    let Q := nativeReceivingLowModeProjection c L
    let V := p8Exponent D g L j
    let d := (nativeDivisor D g j)⁻¹
    let C := nativeReceivingCovariance D g L j
    1 ≤ T → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    nativeReceivingVacuum D g L j ≠ 0 → scalarPart (substitute V) = 0 →
    Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) n‖) →
    ∀ {I : (r : ℕ) → Fin (r+2) → Type}
      (v : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
      (U : ∀ r k a, VM (v r k a).degree (earlierJoinBirthArity r k)) (κ ρ : ℝ),
    0 ≤ κ → 0 < ρ → ∀ (X Y : Alg (irDim c L)) (q : Fin 2 → ℤ × ℤ),
    parityMap _ X = X → parityMap _ Y = Y →
    (∀ z, nativeOrdinaryTranslate c L T z X = finiteWindowTransferCharacter T z (q 0) • X) →
    (∀ z, nativeOrdinaryTranslate c L T z Y = finiteWindowTransferCharacter T z (q 1) • Y) →
    (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
    let words r k a := {v r k a with measure := U r k a}
    let birth := earlierJoinPlaneBirthFamily D g j v
    let A := earlierJoinMovingBirthMeasure D g j L v U
    let J := (nativeReceivingPairStep D g L j Y (X,0)).2
    let inputs (r : ℕ) : Fin (r+2) → Alg (irDim c L) := Fin.addCases (m := r) (n := 2) (fun _ => V)
      (fun k => if k = 0 then rescaleEven d X else rescaleEven d Y)
    (∀ r k, nativeEarlierJoinFamilyMass (words r k) T κ ρ R < ⊤) →
    ∀ E : birth.1 → ℝ≥0∞, (∑' a, E a) < ⊤ →
    (∀ a, nativeJetMass T κ ρ (R/2) (R/2) (birth.2 a).dirs (A a) ≤ E a) →
    (∀ r k u, HasSum (fun a => (basis _).coord u
      (Q j (earlierJoinEval w (fun l => q ((earlierJoinBirthSlots r).symm ⟨k,l⟩)) (words r k a))))
      ((basis _).coord u (Q j (inputs r k)))) →
    parityMap _ J = J ∧ (∀ z, nativeOrdinaryTranslate c L T z J = J) ∧
    ∀ u, HasSum (fun a => (basis _).coord u
      (Q (j+1) (earlierJoinEval w q {birth.2 a with measure := A a})))
      ((basis _).coord u (Q (j+1) J)) := by
  obtain ⟨δ, hδ, hSymm⟩ := selectedEarlierJoinBirth_symmetry P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg j L hL D c T R w Q V d C hSide hz hVac hZero hLog
    I v U κ ρ hκ hρ X Y q hX hY hXq hYq hq words birth A J inputs hIn E hE hOut hRows
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let hRT : Fact (0 < (R/2)*T) := ⟨mul_pos (by dsimp [R]; positivity) Fact.out⟩
  let : Fact (0 < (R/2)*T) := hRT
  have hEq := earlierJoinBirthFamily_eq_movingBirthMeasures D g j L (I := I) v U
  obtain ⟨hJe, hJq, hSupp⟩ := hSymm i g hg j L hL hSide X Y q hX hY hXq hYq hq
  refine ⟨hJe, hJq, ?_⟩
  have hFinite : nativeEarlierJoinFamilyMass (earlierJoinBirthFamily D g L j words).2 T κ ρ (R/2) < ⊤ := by
    rw [hEq]
    simp only [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left hRT.out,
      nativeJetFamilyMass]
    exact (ENNReal.tsum_le_tsum hOut).trans_lt hE
  have h := selectedEarlierJoinBirthFamily_masked_hasSum_of_rows P i g j hz hL (I := I)
    words q κ ρ hκ hρ X Y hX hY hVac hZero hLog hIn hFinite hRows hSupp
  change ∀ u, HasSum (fun a => (basis _).coord u (Q (j+1)
    (earlierJoinEval w q ((earlierJoinBirthFamily D g L j words).2 a))))
    ((basis _).coord u (Q (j+1) J)) at h
  rw [hEq] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthSlots
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinGroupedBirthRows
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthMaskedRead
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The grouped retained-label estimate for one ordinary table and one
divided singleton table. The two marked vertices use the same price. -/
theorem selectedEarlierJoinGroupedBirthLimits_of_slotWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ θ ρMin : ℝ, 0 < κ₀ ∧ 0 < θ ∧ 0 < ρMin ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := c/2*L.val
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ρMin ≤ ρ →
      ∀ {I : Type} (word : ∀ m : Fin 2, I → NativeEarlierJoinWord m.val)
        (moving : Side → ∀ (m : Fin 2) a, VM (word m a).degree m.val) (E : Fin 2 → I → ℝ≥0∞),
      (∀ m, (∑' a, E m a) < ⊤) → ENNReal.ofReal θ * (∑' a, E 0 a) ≤ 1/4 →
      (∀ m a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word m a).measure.variation) < ⊤ ∧
        Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L
          (moving L m a - (word m a).measure)) l (𝓝 0)) →
      (∀ᶠ L in l,
        let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∀ m a, nativeJetMass (T L) κ (2*ρ) R R (word m a).dirs (moving L m a) ≤ E m a) →
      let V (r : ℕ) (k : Fin (r+2)) (a : I) : NativeEarlierJoinWord (earlierJoinBirthArity r k) :=
        word (wardEarlierJoinBirthSlotKind r k) a
      let U (L : Side) (r : ℕ) (k : Fin (r+2)) (a : I) := moving L (wardEarlierJoinBirthSlotKind r k) a
      let K (r : ℕ) (p : Fin (r+2) → I) :=
        NativePositionRetainedSubset (fun k => (V r k (p k)).degree) (fun k => (V r k (p k)).colors)
      let H := Σ r p, K r p
      let A (L : Side) (a : H) : VM a.2.2.degree 2 :=
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        earlierJoinBirthCoefficient D g L.val j 0 (fun k => (V a.1 k (a.2.1 k)).dirs)
          (earlierJoinBirthSlots a.1) (fun k => U L a.1 k (a.2.1 k)) (fun _ => 1) a.2.2
      let plane (a : H) : VM a.2.2.degree 2 :=
        earlierJoinPlaneBirthCoefficient D g j (fun k => (V a.1 k (a.2.1 k)).dirs)
          (fun k => (V a.1 k (a.2.1 k)).measure) a.2.2
      let J₀ := Σ r : ℕ, Fin (r+2) → I
      let label : (Σ p : J₀, K p.1 p.2) ≃ H := @Equiv.sigmaAssoc ℕ (fun r => Fin (r+2) → I) K
      let mass (L : Side) (a : H) :=
        earlierJoinBirthOutgoingJetMass D κ ρ (R/2) (half_pos hR)
          L (a.2.2.directions (fun k => (V a.1 k (a.2.1 k)).dirs)) (A L a)
      ∃ (Prc : H → ℝ≥0∞) (F : J₀ → ℝ≥0∞), (∑' a, Prc a) < ⊤ ∧ (∑' p, F p) < ⊤ ∧
        (∀ᶠ L in l, ∀ a, mass L a ≤ Prc a) ∧
        (∀ a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ (R/2) (half_pos hR) L
          (A L a - plane a)) l (𝓝 0)) ∧
        (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂(plane a).variation) < ⊤) ∧
        (∀ᶠ L in l, ∀ p, (∑' k : K p.1 p.2, mass L (label ⟨p,k⟩)) ≤ F p) := by
  obtain ⟨κ₀, θ, ρMin, hκ₀, hθ, hρMin, hLimits⟩ := selectedEarlierJoinGroupedBirthLimits_of_inputWords P
  refine ⟨κ₀,θ,ρMin,hκ₀,hθ,hρMin,?_⟩
  intro i g j D c R hR Side l T hz κ ρ hκ hCap hρ I word moving E hE hSmall
    hCompare hWords V U K H A plane J₀ label mass
  let total (m : Fin 2) := ∑' a, E m a
  let B r k := total (wardEarlierJoinBirthSlotKind r k)
  exact @hLimits i g j hz κ ρ hκ hCap hρ (fun _ _ => I) V U
    (fun r k => E (wardEarlierJoinBirthSlotKind r k)) B (total 1 * total 1) (total 0)
    (ENNReal.mul_lt_top (hE 1) (hE 1)) (fun _ _ => le_rfl)
    (fun r k => hE (wardEarlierJoinBirthSlotKind r k))
    (fun r => (wardEarlierJoinBirthSlot_budget_prod total r).le) hSmall
    (fun r k a => (hCompare (wardEarlierJoinBirthSlotKind r k) a).1)
    (fun r k a => (hCompare (wardEarlierJoinBirthSlotKind r k) a).2)
    (hWords.mono fun L hL r k a => hL (wardEarlierJoinBirthSlotKind r k) a)

/-- Two marked reads and one ordinary read on the incoming mask give
the mixed birth read on the successor mask, on the signed plane labels. -/
theorem selectedEarlierJoinMovingBirth_masked_hasSum_of_slotRows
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
    let V₀ := p8Exponent D g L j
    let d := (nativeDivisor D g j)⁻¹
    let C := nativeReceivingCovariance D g L j
    1 ≤ T → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    nativeReceivingVacuum D g L j ≠ 0 → scalarPart (substitute V₀) = 0 →
    Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V₀)) n‖) →
    ∀ {I : Type} (V : ∀ m : Fin 2, I → NativeEarlierJoinWord m.val)
      (U : ∀ (m : Fin 2) a, VM (V m a).degree m.val) (κ ρ : ℝ),
    0 ≤ κ → 0 < ρ → ∀ (X Y : Alg (irDim c L)) (n : ℤ × ℤ),
    parityMap _ X = X → parityMap _ Y = Y →
    (∀ z, nativeOrdinaryTranslate c L T z X = finiteWindowTransferCharacter T z (-n) • X) →
    (∀ z, nativeOrdinaryTranslate c L T z Y = finiteWindowTransferCharacter T z n • Y) →
    let row (m : Fin 2) (a : I) : NativeEarlierJoinWord m.val := {V m a with measure := U m a}
    let v (r : ℕ) (k : Fin (r+2)) (a : I) : NativeEarlierJoinWord (earlierJoinBirthArity r k) :=
      V (wardEarlierJoinBirthSlotKind r k) a
    let birth := earlierJoinPlaneBirthFamily D g j v
    let A := earlierJoinMovingBirthMeasure D g j L v (fun r k => U (wardEarlierJoinBirthSlotKind r k))
    let J := (nativeReceivingPairStep D g L j Y (X,0)).2
    (∀ m, nativeEarlierJoinFamilyMass (row m) T κ ρ R < ⊤) →
    ∀ E : birth.1 → ℝ≥0∞, (∑' a, E a) < ⊤ →
    (∀ a, nativeJetMass T κ ρ (R/2) (R/2) (birth.2 a).dirs (A a) ≤ E a) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (row 0 a))))
      ((basis _).coord u (Q j V₀))) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w (fun _ => -n) (row 1 a))))
      ((basis _).coord u (Q j (rescaleEven d X)))) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w (fun _ => n) (row 1 a))))
      ((basis _).coord u (Q j (rescaleEven d Y)))) →
    parityMap _ J = J ∧ (∀ z, nativeOrdinaryTranslate c L T z J = J) ∧
    ∀ u, HasSum (fun a => (basis _).coord u (Q (j+1)
      (earlierJoinEval w (fun k => if k = 0 then -n else n) {birth.2 a with measure := A a})))
      ((basis _).coord u (Q (j+1) J)) := by
  obtain ⟨δ, hδ, hRead⟩ := selectedEarlierJoinMovingBirth_masked_hasSum_of_rows P
  refine ⟨δ,hδ,?_⟩
  intro i g hg j L hL D c T R w Q V₀ d C hT hz hVac hZero hLog I V U κ ρ hκ hρ X Y n
    hx hy hxq hyq row v birth A J hMass E hE hOut hOrd hX hY
  exact hRead i g hg j L hL hT hz hVac hZero hLog (I := fun _ _ => I) v
    (fun r k => U (wardEarlierJoinBirthSlotKind r k)) κ ρ hκ hρ X Y (fun k => if k = 0 then -n else n)
    hx hy hxq hyq (fun z => oppositeBirthCharacters_prod_eq_one T z n)
    (fun r k => hMass (wardEarlierJoinBirthSlotKind r k)) E hE hOut
    (wardEarlierJoinBirthSlotRows_masked_hasSum_of_reads w j g d row X Y n hOrd hX hY)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

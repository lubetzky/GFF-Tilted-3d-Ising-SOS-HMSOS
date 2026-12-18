-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredRead
public import TiltedIsing.Impl.Reference.NativeColumnSuccessor

/-! # The full selected native receiving step on incoming marked words -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The centered native step and the prescribed outgoing contact
give the full signed words on the same selected chart and disc. -/
theorem routeB_selectedNativeRestoredSuccessor_of_incoming
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := c/2*L
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : ℝ → NativePositionWords labels) (V : NativePositionPlaneWords labels κ ρ R),
        let x (L : ℝ) := nativeCalibratedInsertion D g w L j
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (V 0).val).toReal < 1/(4*θ) →
      (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - (V m).val)) atTop (𝓝 0)) →
      (∀ᶠ L in atTop, ∀ hL : 0 < L,
        let X := nativePositionTorusTrackTarget D g 1 0 j L 0
        let y := nativeReceivingRemainder D g w L j (x L)
        let Q := nativeReceivingLowModeProjection c L j
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
        (j = 0 ∨ ∀ l, ¬ NativePositionIrrelevantLabel labels 1 l →
          ∃ z, U L 1 l = VectorMeasure.dirac 0 z) ∧
        parityMap _ (x L) = x L ∧ (∀ z, nativeOrdinaryTranslate c L (T L) z (x L) = x L) ∧
        nativeChargeMap c L y = y ∧
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL y = (Complex.I * ((w : ℤ) : ℂ)) • y ∧
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute X) n)‖) ∧
        ∀ (m : Fin 2) v, HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors m l) (labels.directions m l) (U L m l))))
          ((basis _).coord v (Q (if m = 0 then X else x L)))) →
      let A := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let B := nativeSeedLabels A (decide (w = 1))
      let next := nativePositionSumWordLabels A B
      let plane := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j
        (fun m => (V m).val) (fun _ _ => 0)
      let atom (q : ℂ) := nativeSeedWords A (decide (w = 1)) 0
        (q * nativeSourceUnitAtomAmplitude D g (j+1))
      let Y : NativePositionWords next :=
        nativePositionSumWords plane (atom (packet7C3ComplexDensity D g (j+1) w))
      ∃ u : ℝ → ∀ l, VectorMeasure ((Fin (next.degree 1 l) ⊕ Fin (1 : Fin 2).val) → ℝ × ℝ) ℂ,
        (∀ l k, (next.directions 1 l k).length ≤ 2) ∧
        nativeJetPlaneFamilyMass (next.degree 1) κ ρ (R/2) (R/2) (next.directions 1) (Y 1) < ⊤ ∧
        Tendsto (fun L => nativeJetFamilyMassAt (next.degree 1) (T L) κ ρ (R/2) (R/2)
          (next.directions 1) (u L - Y 1)) atTop (𝓝 0) ∧
        ∀ᶠ L in atTop, ∀ hL : 0 < L,
          let Q := nativeReceivingLowModeProjection c L (j+1)
          let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
          haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
          (∀ l, ¬ NativePositionIrrelevantLabel next 1 l → ∃ z, u L l = VectorMeasure.dirac 0 z) ∧
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
          HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
            (next.colors 1 l) (next.directions 1 l) (u L l)))
            (read (Q (nativeCalibratedInsertion D g w L (j+1)))) := by
  obtain ⟨S, hS, hDensity⟩ :=
    selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hP
  obtain ⟨d, hd, hDen⟩ := hDensity P hP
  obtain ⟨θ, Γ, cap, δ, hθ, hΓ, hcap, hδ, hStep⟩ :=
    selectedPositionColumn_successor_of_incoming P
  refine ⟨θ, Γ, cap, min δ d, hθ, hΓ, hcap, lt_min hδ hd, ?_⟩
  intro i g w j D c R T hg hz hz' κ ρ hκ hκcap hρ I labels U V x hDirs hOrd hCmp hIn
  intro A B next plane atom Y
  have hq := hDen i g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_right _ _))) w (j+1)
  obtain ⟨_, _, u, hPlane, hCmp', hRead⟩ := hStep i g w j (hg.trans_le (min_le_left _ _))
    hz hz' κ ρ hκ hκcap hρ labels U V x hDirs hOrd hCmp hIn
  let extend (v : ∀ l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1,
      VectorMeasure ((Fin (A.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ) : NativePositionWords A := by
    refine Fin.cases (motive := fun m => ∀ l,
      VectorMeasure ((Fin (A.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) 0 ?_
    intro k
    obtain rfl : k = 0 := Fin.eq_zero k
    exact v
  let u' (L : ℝ) := nativePositionSumWords (extend (u L)) (atom (nativeFiniteDensity D g w L (j+1))) 1
  have hMass := routeB_nativeRestoredMass_of_centered_and_density A D g w j κ ρ (R/2)
    (fun L => extend (u L)) plane hPlane hCmp' hq
  refine ⟨u', ?_, hMass.1, hMass.2, ?_⟩
  · rintro (l | l) k
    · exact nativePositionShellWordLabels_directions_length_le_two labels nativePositionLocalWordLabels
        hDirs nativePositionLocalWordLabels_directions_length_le_two 1 l k
    · exact Nat.zero_le _
  · refine hRead.mono fun L hL hp => ?_
    dsimp only
    letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hp⟩
    obtain ⟨hLocal, hReads⟩ := hL hp
    refine ⟨?_, fun read hMask => ?_⟩
    · rintro (l | l) hl
      · exact hLocal l hl
      · exact ⟨_, rfl⟩
    · exact routeB_nativeRestoredWords_hasSum_of_centered A D g w j hp (extend (u L))
        read hMask (hReads read hMask)

end TiltedIsing.Impl.Reference.Packet7R1

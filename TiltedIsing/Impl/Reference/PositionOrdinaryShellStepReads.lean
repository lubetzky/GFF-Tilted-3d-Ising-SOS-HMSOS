-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellStepReads
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Ordinary receiving readout at the successor -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordinary shell has its actual outgoing masked readout given
the incoming ordinary readout and the finite row and vacuum budgets.
This applies to the ordinary seed whose marked sector is empty. -/
theorem selectedPositionTorusOrdinaryShellRows_succ_maskedReads
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ), ‖g‖ < δ →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a₀ A : ℝ), 0 < a₀ → 0 < A → a₀ + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let T := c/2*L
      let spatial (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass T κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ (ρ : ℝ), 0 < ρ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L U
      nativeJetFamilyMass (new.degree 0) T κ ρ (R/2) (R/2) (new.directions 0) (rows 0) < ⊤ →
      let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
      let X := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
      let Q := nativeReceivingLowModeProjection c L j
      let b := basis (irDim c L)
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      1 ≤ T →
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j + 1, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q X))) →
      let Q' := nativeReceivingLowModeProjection c L (j+1)
      let X' := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g (j+1))
        (V (j+1) L)
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 0 l)
          (new.directions 0 l) (rows 0 l))) (read (Q' X')) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSector⟩ := selectedPositionTorusShellRows_ordinary_hasSum_shellInput M
  obtain ⟨δ, hδ, hTr⟩ := selectedNativeTargets_coord_eq_zero_of_nonneutral M
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g j hg D c R a hz L hL _ _ _ κ hκ hcap I labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    T spatial hU d price hE hSmall ρ hρ new rows hOut0 V X Q b Y hSide hUV hIRs hVac
    hYs hY Q' X'
  have hc : 0 < c := packet7Radius_pos D
  have hR : 0 < R := by positivity
  have hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0 := fun k hk => hIRs k (by omega)
  have hVacj : nativeReceivingVacuum D g L j ≠ 0 := hIRs j (by omega)
  have hWords (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0)
      (u : Finset (Fin (4*irDim c L))) (hu : u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
        ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1) :
      b.coord u (nativeSuccessorPairedJetWord c L T a (new.colors 0 l) (new.directions 0 l)
        (rows 0 l)) = 0 := by
    let := isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) (new.positive 0 l) (new.directions 0 l) (rows 0 l)
      ((ENNReal.le_tsum l).trans_lt hOut0)
    exact nativeSuccessorPairedJetWord_coord_eq_zero_of_unsupported c L T a u (new.even 0 l)
      (new.positive 0 l) _ _ _ hu
  have hTrD := hTr i g hg L hL hSide T
  refine hasSum_succMaskedRead_of_supportedCoordinates c L T hc j _ X' hWords ?_ ?_
  · rintro u (rfl | hPhi | hN)
    · exact scalarPart_gmt20NativeShellInput_succ D g _ L j hVacj
    · exact coord_gmt20NativeShellInput_succ_eq_zero_of_not_all_phi D g _ L j u hPhi
    · by_cases hPhi : ∀ k ∈ u, InPhiBlock k
      · exact (hTrD u hPhi hN).1 (j+1) _
      · exact coord_gmt20NativeShellInput_succ_eq_zero_of_not_all_phi D g _ L j u hPhi
  · exact hSector i g j hz hL κ hκ hcap labels U a₀ A ha₀ hA hRes hGram hRes'
      hDirs hU hE hSmall ρ hρ hOut0 hUV hIR hVac hYs hY

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeCharacter
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingShell
public import TiltedIsing.Impl.RG.DensityTransferCenteredRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.PositionShellStepReads
import Mathlib.Tactic

/-! # Receiving-mask completion of a moving marked shell -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Complete the conserving shell read on the outgoing mask. Empty
coordinates vanish by positive field degree and nonconserving ones
by the translation character of the actual transfer. -/
theorem selectedNativeTransferShell_maskedHasSum_of_conserving
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (j : ℕ) (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    ∀ [Fact (0 < T)] [Fact (0 < ((2 : ℝ)^j)⁻¹*T)],
    1 ≤ T →
    ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    ∀ [∀ l, IsFiniteMeasure (rows 1 l).variation] (n : ℤ × ℤ)
      (x : Alg (irDim c L)),
    let F l := finiteWindowTransferWord w (new.colors 1 l) (new.directions 1 l) (fun _ => n) (rows 1 l)
    let y := nativeReceivingTransfer D g L j x
    (∀ z, nativeOrdinaryTranslate c L T z x = finiteWindowTransferCharacter T z n • x) →
    (∀ l u, (¬∀ k ∈ u, InPhiBlock k) → (basis _).coord u (F l) = 0) →
    (∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
      (∀ k ∈ u, InPhiBlock k) →
      (∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) =
        finiteWindowTransferCharacter T z n) →
      (∀ Z, (basis _).coord u (Q Z) = (basis _).coord u Z) →
      HasSum (fun l => (basis _).coord u (F l)) ((basis _).coord u y)) →
    ∀ u, HasSum (fun l => (basis _).coord u (Q' (F l))) ((basis _).coord u (Q' y)) := by
  obtain ⟨δ, hδ, hNonconserving⟩ := selectedNativeReceivingTransfer_hasSum_of_nonconserving P
  refine ⟨δ, hδ, ?_⟩
  classical
  intro i g hg j L hL D c T _ _ hSide I labels U w Q Q' new rows _ n x F y hChar hPhi hMain
  intro v
  apply hasSum_maskedCoord_of_maskedReads c L (j+1) F y
  apply hasSum_maskedRead_of_maskedCoordinates c L (j+1) F y
  intro u hu
  have hQ (Z : Alg (irDim c L)) : (basis _).coord u (Q Z) = (basis _).coord u Z := by
    rw [← hu, nativeReceivingLowModeProjection_succ_apply c L (packet7InitialRadius_pos D) j Z, hu]
  by_cases hEmpty : u = ∅
  · subst u
    have hZero (l) : (basis _).coord ∅ (F l) = 0 := by
      apply finiteWindowTransferWord_coord_eq_zero_of_card_ne
      simpa only [Finset.card_empty] using (new.positive 1 l).ne
    have hY : (basis _).coord ∅ y = 0 := scalarPart_nativeReceivingTransfer D g L j x
    change HasSum (fun l => (basis _).coord ∅ (F l)) ((basis _).coord ∅ y)
    rw [hY]
    exact hasSum_zero.congr_fun hZero
  by_cases hAll : ∀ k ∈ u, InPhiBlock k
  · by_cases hConserve : ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) =
        finiteWindowTransferCharacter T z n
    · exact hMain u (Finset.nonempty_iff_ne_empty.mpr hEmpty) hAll hConserve hQ
    · exact hNonconserving i g hg L hL hSide j n x hChar u hAll (not_forall.mp hConserve)
        (new.degree 1) (new.even 1) (new.colors 1) (new.directions 1) (rows 1)
  · have hY : (basis _).coord u y = 0 :=
      coord_nativeReceivingTransfer_eq_zero_of_not_all_phi D g L j x u hAll
    rw [hY]
    exact hasSum_zero.congr_fun fun l => hPhi l u hAll

/-- The selected activity read gives every coordinate of the masked
moving shell, with the same finite outgoing mass at each transfer. -/
theorem selectedNativeTransferShell_maskedHasSum_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    ‖g‖ < δ → ∀ (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    (L : ℝ) (hL : 0 < L),
    ∀ [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    (κ ρ a₀ A₀ : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ → 0 < a₀ → 0 < A₀ →
    a₀ + A₀/4 ≤ A₀ → Γ ≤ (A₀/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A₀ →
    ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
    (∀ m v l, (labels.directions m v l).length ≤ 2) →
    ∀ (n : ℤ × ℤ),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    let C := nativeReceivingCovariance D g L j
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    let Y (m : Fin 2) (v : I m) :=
      finiteWindowTransferWord w (labels.colors m v) (labels.directions m v) (fun _ => n) (U m v)
    let S := ((2 : ℝ)^j)⁻¹
    let spatial (m : Fin 2) (v : I m)
        (μ : VectorMeasure ((Fin (labels.degree m v) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
      ∫⁻ y, referenceUV_torusSteinerWeight (S*T) κ (S • y) ∂μ.variation
    let price (m : Fin 2) (v : I m) :=
      let d : ℂ := if m = 0 then 1 else (nativeDivisor D g j)⁻¹
      nativeJetMass T κ A₀ S S (labels.directions m v) (d^(labels.degree m v/2) • U m v)
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let F (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      finiteWindowTransferWord w (new.colors 1 l) (new.directions 1 l) (fun _ => n) (rows 1 l)
    ∀ (x : Alg (irDim c L)), parityMap _ x = x → 1 ≤ T →
    (∀ z, nativeOrdinaryTranslate c L T z x = finiteWindowTransferCharacter T z n • x) →
    (∀ l u, (¬∀ k ∈ u, InPhiBlock k) → (basis _).coord u (F l) = 0) →
    (∀ m v, HasSum (fun l => (basis _).coord v (Q (Y m l)))
      ((basis _).coord v (Q (if m = 0 then A else x)))) →
    (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
    Summable (fun t => ‖scalarPart (stepLogCoefficient C (substitute A) t)‖) →
    nativeJetFamilyMass (new.degree 1) T κ ρ R R (new.directions 1) (rows 1) < ⊤ →
    (∀ m v, spatial m v (U m v) < ⊤) →
    (∀ m, (∑' v, price m v) < ⊤) →
    ENNReal.ofReal θ * (∑' v, price 0 v) ≤ 1/2 →
    ∀ u, HasSum (fun l => (basis _).coord u (Q' (F l)))
      ((basis _).coord u (Q' (nativeReceivingTransfer D g L j x))) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hActivity⟩ := selectedNativeTransferShell_hasSum_of_activity P
  obtain ⟨δ, hδ, hMask⟩ := selectedNativeTransferShell_maskedHasSum_of_conserving P
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g j hg hz L hL _ _ _ κ ρ a₀ A₀ hκ hCap hρ ha₀ hA₀ hUnary hGram hConnected
    I labels U hDirs n D c T w Q Q' C V A Y S spatial price R new rows F x hx hSide hChar hPhi
    hRows hUV hIR hVac hOut hSpatial hPrice hSmall
  let finiteRows (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :
      IsFiniteMeasure (rows 1 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ
      (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
      (new.positive 1 l) (new.directions 1 l) (rows 1 l) ((ENNReal.le_tsum l).trans_lt hOut)
  refine hMask i g hg j L hL hSide labels U n x hChar hPhi ?_
  intro u hu _ hConserve hQ
  exact hActivity i g j hz L hL κ ρ a₀ A₀ hκ hCap hρ ha₀ hA₀ hUnary hGram hConnected
    labels U hDirs n u hu x hx hConserve hQ hRows hUV hIR hVac hOut hSpatial hPrice hSmall

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

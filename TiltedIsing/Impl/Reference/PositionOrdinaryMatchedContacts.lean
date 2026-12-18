-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionMatchedQuarticVolume
public import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
public import TiltedIsing.Impl.Reference.PositionOrdinaryLocalLimits
import TiltedIsing.Impl.Reference.PositionQuadraticContactVolume
import TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import TiltedIsing.Impl.Reference.PositionOrdinarySector
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Ordinary contact identification in the guarded receiving step -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On a guarded incoming comparison, the signed kinetic and quartic
limits give the next native local readouts and identify every ordinary
plane contact, using charge and orientation for the noncanonical labels. -/
theorem selectedPositionOrdinaryTrack_contacts_of_neutralComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let labels := (nativePositionTrackLabels base j).2
      let U := nativePositionTorusTrack base D g 0 u
      let Y := nativePositionPlaneTrack base D g 1 0 v
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ l, PlaneFlavourNeutral D (labels.colors 0 l) ∨ Y j 0 l = 0) →
      (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L j
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 j L 0)))) →
      (∀ᶠ L in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y j 0) ≤
        ENNReal.ofReal (1/(8*θ)) →
      LocalValuesConverge c (gmt20NativePotential (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g (j+1)) ∧
      ∀ lab : NativePositionLocalLabel 0,
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
          nativePositionKineticContacts D g (j+1) 0 lab =
          nativePositionPrescribedContacts D g 1 (j+1) 0 lab := by
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hShell⟩ :=
    selectedPositionOrdinaryTrack_contacts_and_comparison_succ_of_ordinaryComparison P
  obtain ⟨θk, Γk, _, κk, δk, hθk, hΓk, _, hκk, hδk, hKinetic⟩ :=
    selectedPositionTorusRun_kinetic_of_ordinaryComparison P
  obtain ⟨θd, Γd, κd, δd, hθd, hΓd, hκd, hδd, hDiag⟩ :=
    selectedPositionQuadratic_contacts_of_receivingRows_and_kineticLimit P
  obtain ⟨θq, Γq, κq, δq, hθq, hΓq, hκq, hδq, hQuartic⟩ :=
    selectedPositionQuartic_volume_of_ordinaryComparison P
  obtain ⟨κh, hκh, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  obtain ⟨δl, hδl, hLocals⟩ := selectedNativeLocalValuesConverge_of_kinetic_and_quartic P
  let θ := θs + θk + θd + θq
  let Γ := Γs + Γk + Γd + Γq
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hΓ : 1 ≤ Γ := by dsimp [Γ]; linarith
  refine ⟨θ, Γ, min κs (min κk (min κd (min κq κh))), min δk (min δd (min δq δl)), hθ, hΓ,
    lt_min hκs (lt_min hκk (lt_min hκd (lt_min hκq hκh))),
    lt_min hδk (lt_min hδd (lt_min hδq hδl)), ?_⟩
  intro i g j base u v D c T R labels U Y hg hz hz' κ ρ hκ hCap hρ hDirs hNeutral hRows hVac hCmp hMass
  have hκs' : κ ≤ κs := le_trans hCap (by simp)
  have hκk' : κ ≤ κk := le_trans hCap (by simp)
  have hκd' : κ ≤ κd := le_trans hCap (by simp)
  have hκq' : κ ≤ κq := le_trans hCap (by simp)
  have hκh' : κ ≤ κh := le_trans hCap (by simp)
  have hδk' : ‖g‖ < δk := hg.trans_le (by simp)
  have hδd' : ‖g‖ < δd := hg.trans_le (by simp)
  have hδq' : ‖g‖ < δq := hg.trans_le (by simp)
  have hδl' : ‖g‖ < δl := hg.trans_le (by simp)
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have reserve {G : ℝ} (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  let M := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y j 0)
  have hBudget {t : ℝ} (ht : 0 < t) (hle : t ≤ θ) : M ≤ ENNReal.ofReal (1/(8*t)) :=
    hMass.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have hFin : M < ⊤ := hMass.trans_lt ENNReal.ofReal_lt_top
  have hSmall : M.toReal < 1/(4*θs) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (hBudget hθs (by dsimp [θ]; linarith))).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hHalf : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hζ : nativeDivisor D g (j+1) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
    exact hz'.trans_lt (by norm_num)
  have hRaw := (hShell i g 1 j base u v hDirs hHalf hζ
    ((nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans (by norm_num))
    ((nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hz').trans (by norm_num))
    κ ρ hκ hκs' (reserve (by dsimp [Γ]; linarith)) hFin hSmall hCmp).1
  have hQ := hQuartic i g j base u v hδq' hz hz' κ ρ hκ hκq'
    (reserve (by dsimp [Γ]; linarith)) hDirs hRows hVac hCmp
    (hBudget hθq (by dsimp [θ]; linarith))
  let A (L : ℝ) : NativePositionWords labels := Fin.cases (U j L 0) (fun _ _ => 0)
  let B : NativePositionWords labels := Fin.cases (Y j 0) (fun _ _ => 0)
  have hTrackDirs := nativePositionTrackLabels_directions_length_le_two base hDirs j
  have hK := (hKinetic i g j hδk' hHalf κ ρ hκ hκk'
    (reserve (by dsimp [Γ]; linarith)) labels A B hTrackDirs
    (by
      filter_upwards [hRows] with L hL hT read hRead
      simpa only [A, Fin.cases_zero, nativePositionTorusTrackRow, nativePositionTorusTrackTarget,
        ite_eq_left rfl, ite_true, Nat.zero_add] using hL hT read hRead) hVac hCmp
    (hBudget hθk (by dsimp [θ]; linarith))).1
  refine ⟨hLocals i g hδl' (j+1) hK hQ.1, ?_⟩
  let e := ENNReal.ofReal (1/(8*θ))
  have hPrices := nativeJetFamilyMassAt_price_eventually_le_of_comparison
    (labels.degree 0) (labels.even 0) (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩)
    (labels.directions 0) T κ ρ ρ R hκ.le hρpos.le le_rfl (fun L => U j L 0) (Y j 0)
    hCmp e (ENNReal.ofReal_pos.mpr (by positivity))
  have hMassA : ∀ᶠ L in atTop, ENNReal.ofReal θd * nativeJetFamilyMassAt (labels.degree 0)
      (T L) κ ρ R R (labels.directions 0) (A L 0) ≤ 1/2 := by
    filter_upwards [hPrices] with L hL
    change ENNReal.ofReal θd * nativeJetFamilyMassAt (labels.degree 0)
      (T L) κ ρ R R (labels.directions 0) (U j L 0) ≤ 1/2
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by dsimp [θ]; linarith : θd ≤ θ))
      (hL.trans (add_le_add hMass le_rfl))).trans ?_
    dsimp only [e]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hθ.le,
      show θ * (1/(8*θ) + 1/(8*θ)) = 1/4 by field_simp; norm_num]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hDiagT := hDiag i g j hδd' hHalf κ ρ hκ hκd'
    (reserve (by dsimp [Γ]; linarith)) labels A hTrackDirs
    (by
      filter_upwards [hRows] with L hL hT read hRead
      simpa only [A, Fin.cases_zero, nativePositionTorusTrackRow, nativePositionTorusTrackTarget,
        ite_eq_left rfl, ite_true, Nat.zero_add] using hL hT read hRead) hVac hMassA
    (Eventually.of_forall fun L _ l => by rw [show A L 1 l = 0 from rfl]; simp) hK
  let slots (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
      Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
  let _ (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) := slots m l
  have hWeight (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(B m l).variation) < ⊤ := by
    fin_cases m
    · have hSplit := hFin
      change nativeJetPlaneFamilyMass _ κ ρ R R _ _ < ⊤ at hSplit
      rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant] at hSplit
      exact nativePositionPlane_integral_lt_top_of_mass labels κ ρ R hρpos
        (inv_pos.mpr (pow_pos zero_lt_two _)) 0 (Y j) hSplit l
    · change (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(0 : VectorMeasure _ ℂ).variation) < ⊤
      simp
  let hFinite (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
      IsFiniteMeasure (B m l).variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le _).trans_lt
      (hWeight m l)
  have hContact := @nativePositionPlaneOrdinaryContacts_eq_prescribed_of_diagonal_and_quartic _
    labels D g 1 j hHalf B hFinite hNeutral (by
      intro r p K _ _
      let _ (a : Fin (r+1)) := hFinite _ (p a)
      exact hHistory i g j hHalf κ hκ.le hκh' K 0 (fun a => labels.directions _ (p a))
        (fun a => hTrackDirs _ (p a)) (fun a => slots _ (p a)) (fun a => B _ (p a)) _
        (fun a => hWeight _ (p a)))
  have hPlane := nativePositionShellTaylorContacts_zero_congr labels
    (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) B (Y j) rfl
  intro lab
  rw [← hPlane lab]
  refine hContact ?_ ?_ lab
  · intro χ axis
    let w : ℤˣ := if χ then 1 else -1
    have hw : decide (w = 1) = χ := by cases χ <;> simp [w]
    have hD := hDiagT w axis
    simp only [hw] at hD
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors χ, axis.map fun a => (1,a))
    have hRawD := (hRaw lab).sub_const (nativePositionKineticContacts D g (j+1) 0 lab)
    have : (comap (Subtype.val : {L : ℝ // 0 < L} → ℝ) atTop).NeBot := comap_val_atTop_neBot
    change nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) B 0 lab -
      nativePositionKineticContacts D g (j+1) 0 lab = nativePositionPrescribedContacts D g 1 (j+1) 0 lab
    rw [hPlane lab]
    apply tendsto_nhds_unique hRawD
    refine hD.congr fun L => ?_
    congr 1
  · let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    change nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) B 0 lab -
      nativePositionKineticContacts D g (j+1) 0 lab = nativePositionPrescribedContacts D g 1 (j+1) 0 lab
    rw [hPlane lab]
    rw [show nativePositionKineticContacts D g (j+1) 0 lab = 0 from rfl, sub_zero]
    exact hQ.2.1

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import TiltedIsing.Impl.Reference.PlanePureQuarticSymbol

/-! # Canonical seed of a prescribed pure plane prefix -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The pure seed puts the prescribed initial quartic on the same ordered
label as the pure native seed, in physical position units. -/
@[expose] noncomputable def nativePositionPlanePrescribedQuarticSeed
    (D : AdaptedInfraredCutoffData) (q : ℂ) : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2 := by
  classical
  refine Fin.cases (motive := fun m => ∀ l : nativePositionOrdinaryTrackSeedLabels.1 m,
    VectorMeasure ((Fin (nativePositionOrdinaryTrackSeedLabels.2.degree m l) ⊕ Fin m.val) →
      ℝ × ℝ) ℂ) ?_ (fun _ l => PEmpty.elim l)
  intro l
  exact if h : l = nativePositionPureQuarticSeedLabel then by
    subst l
    exact VectorMeasure.dirac 0
      (q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2)
  else 0

/-- The atom of the prescribed pure seed has the canonical quartic symbol. -/
theorem nativePositionPlanePrescribedQuarticSeed_symbolInv (D : AdaptedInfraredCutoffData) (q : ℂ) :
    let labels := nativePositionOrdinaryTrackSeedLabels.2
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0)
      (nativePositionPlanePrescribedQuarticSeed D q 0) 0
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
      (jetLocalQuartic D.shell.p (q)) := by
  classical
  intro labels d β p _ _
  let l₀ := nativePositionPureQuarticSeedLabel
  let K := jetLocalQuartic D.shell.p q
  let U : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    nativePositionPlanePrescribedQuarticSeed D q 0
  let F (l : NativeCenteredZeroIndex) := (packet7C3SeedPhysicalFactor D (d+2) : ℂ) *
    planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => []) U
      (d+2) l β p
  change HasSum F (K.symbol (d+1) β p)
  have hAt : F l₀ = K.symbol (d+1) β p := by
    by_cases hd : d = 2
    · subst d
      have hU : U l₀ = VectorMeasure.dirac 0 (q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2) := by
        change nativePositionPlanePrescribedQuarticSeed D q 0 nativePositionPureQuarticSeedLabel = _
        simp only [nativePositionPlanePrescribedQuarticSeed, Fin.cases_zero]
        split_ifs with h
        · rfl
        · exact (h rfl).elim
      have hdeg : nativeCenteredZeroDegree l₀ = 4 := rfl
      unfold F planeLabelTerm
      simp only [dite_eq_left hdeg, hU]
      exact planeLocalQuarticAtom_weighted_symbol D q β p
    · have hd' : nativeCenteredZeroDegree l₀ ≠ d + 2 := by
        change 4 ≠ d + 2
        omega
      have hz : K.symbol (d + 1) β p = 0 := by
        apply JetKernel.onsite_symbol_of_degree_ne
        omega
      simp [F, planeLabelTerm, hd', hz]
  rw [← hAt]
  refine hasSum_single l₀ fun l hl => ?_
  have hU : U l = 0 := by
    change nativePositionPlanePrescribedQuarticSeed D q 0 l = 0
    simp only [nativePositionPlanePrescribedQuarticSeed, Fin.cases_zero]
    split_ifs with h
    · exact (hl h).elim
    · rfl
  simp only [F, planeLabelTerm_of_zero D _ _ _ _ _ _ hU, mul_zero]

/-- The prescribed pure track starts with zero irrelevant kernel and its
supplied quartic, independently of the later supplied field ratios. -/
theorem nativePositionPlanePrescribedQuarticSeed_flowInput_symbolInv
    (D : AdaptedInfraredCutoffData) (q : ℕ → ℂ) (G : JetKernelIntegration D.shell.p)
    (z : ℕ → ℂ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let labels := nativePositionOrdinaryTrackSeedLabels.2
    let H : JetKernelPrescribedHistory :=
      ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0)
      (nativePositionPlanePrescribedQuarticSeed D (q 0) 0) 0
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
      (G.flowInput D.shell H (JetKernel.zero D.shell.p) 0) := by
  intro labels H
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hz : (JetKernel.zero D.shell.p).IsIrrelevant := by
    simp [JetKernel.IsIrrelevant, JetKernel.IsReduced, JetKernel.zero]
  have hK : G.flowInput D.shell H (JetKernel.zero D.shell.p) 0 =
      jetLocalQuartic D.shell.p (q 0) := by
    rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, hz.trim_eq]
    apply JetKernel.ext_value
    funext n a x
    simp [H, JetKernel.localize, JetKernel.finSum, JetKernel.add, JetKernel.zero,
      jetLocalQuadratic, JetKernel.onsite]
  rw [hK]
  exact nativePositionPlanePrescribedQuarticSeed_symbolInv D (q 0)

/-- The prescribed quartic is restored as one ordinary contact in
receiving units. All other contacts of the pure track are zero. -/
@[expose] noncomputable def nativePositionPrescribedQuarticContacts
    (D : AdaptedInfraredCutoffData) (q : ℂ) : ∀ m, NativePositionLocalLabel m → ℂ := by
  classical
  refine Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ) ?_ (fun _ _ => 0)
  intro l
  rcases l with x | β
  · exact 0
  · exact if β = nativePositionLocalQuarticColors then
      q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2 else 0

/-- The one restored quartic atom represents the prescribed local part
at that receiving depth. -/
theorem nativePositionPrescribedQuarticContacts_symbolInv
    (D : AdaptedInfraredCutoffData) (q : ℂ) (j : ℕ) :
    let labels := nativePositionLocalWordLabels
    let U := nativePositionContactAtoms labels (nativePositionPrescribedQuarticContacts D q)
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0) (U 0) j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
      (jetLocalQuartic D.shell.p q) := by
  classical
  intro labels U d β p _ _
  have hContact (l : NativePositionLocalLabel 0) :
      U 0 l = VectorMeasure.dirac 0 (nativePositionPrescribedQuarticContacts D q 0 l) := rfl
  let l₀ : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
  let K := jetLocalQuartic D.shell.p q
  let F (l : NativePositionLocalLabel 0) := (packet7C3SeedPhysicalFactor D (d+2) : ℂ) *
    planeLabelTerm D (labels.degree 0) (labels.colors 0) (labels.directions 0) (U 0)
      (d+2) l β p
  change HasSum F (K.symbol (d+1) β p)
  have hAt : F l₀ = K.symbol (d+1) β p := by
    by_cases hd : d = 2
    · subst d
      have hU : U 0 l₀ = VectorMeasure.dirac 0 (q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2) := by
        let a := q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2
        rw [hContact l₀]
        change VectorMeasure.dirac 0
          (if nativePositionLocalQuarticColors = nativePositionLocalQuarticColors then a else 0) = _
        rw [ite_eq_left rfl]
      have hdeg : labels.degree 0 l₀ = 4 := rfl
      unfold F planeLabelTerm
      simp only [dite_eq_left hdeg, hU]
      exact planeLocalQuarticAtom_weighted_symbol D q β p
    · have hd' : labels.degree 0 l₀ ≠ d + 2 := by
        change 4 ≠ d + 2
        omega
      have hz : K.symbol (d + 1) β p = 0 := by
        apply JetKernel.onsite_symbol_of_degree_ne
        omega
      simp [F, planeLabelTerm, hd', hz]
  rw [← hAt]
  refine hasSum_single l₀ fun l hl => ?_
  have hU : U 0 l = 0 := by
    rcases l with l | l
    · rw [hContact (.inl l)]
      exact VectorMeasure.dirac_zero
    · have h : l ≠ nativePositionLocalQuarticColors := by
        intro heq
        exact hl (congrArg Sum.inr heq)
      rw [hContact (.inr l)]
      change VectorMeasure.dirac 0 (if l = nativePositionLocalQuarticColors then
        q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2 else 0) = _
      rw [ite_eq_right h, VectorMeasure.dirac_zero]
  simp only [F, planeLabelTerm_of_zero D _ _ _ _ _ _ hU, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1

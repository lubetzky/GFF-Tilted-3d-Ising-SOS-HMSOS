-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlanePureSeed
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import TiltedIsing.Impl.Reference.PlaneTrimLabel
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalReality
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-! # The sampled symbol of a local quartic plane atom -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem quarticColourOrder (D : AdaptedInfraredCutoffData) :
    ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧
      ∀ i, planeColourOfLabel D (τ i) = nativePositionLocalQuarticColors i := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have he : Equiv.Perm.sign e = 1 := by
    simp [e, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  by_cases h : 0 < (referenceLatticeAdaptedMatrix D).det
  · refine ⟨e, he, ?_⟩
    intro i
    fin_cases i <;>
      norm_num [e, Equiv.Perm.mul_apply, Equiv.swap_apply_def, planeColourOfLabel,
        packet7C3NativeModeChirality, packet7C3NativeModeColour, infraredLabelFlavor,
        referenceLatticeOrientedFlavor, nativePositionLocalQuarticColors, h]
  · refine ⟨criticalQuarticExchange * e, by simp [criticalQuarticExchange_sign, he], ?_⟩
    intro i
    fin_cases i <;>
      norm_num [e, criticalQuarticExchange, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        planeColourOfLabel, packet7C3NativeModeChirality, packet7C3NativeModeColour,
        infraredLabelFlavor, referenceLatticeOrientedFlavor, referenceLatticeFlavorSwap,
        nativePositionLocalQuarticColors, h]

private theorem planeLatticeLeaf_onsite_quartic (D : AdaptedInfraredCutoffData) (a : ℂ)
    (β : Fin 4 → Fin 4) (p : Fin 4 → ℝ × ℝ) :
    planeLatticeLeaf (r := 0) (f := fun _ => 4) (v := 0) D
      (VectorMeasure.dirac 0 a) (fun _ => []) β p = a := by
  unfold planeLatticeLeaf
  rw [planeLeafSymbolTerm_noDirs _ _ _ (by simp [ordinaryJetOrder])]
  simp [planeLeafReadout, VectorMeasure.integral_dirac, planeLeafPhase, planeLinePairing_apply,
    ContinuousLinearMap.mul_apply']

/-- The signed symbol of the prescribed local quartic atom in physical
units is the sampled on-site quartic symbol for all external labels. -/
theorem planeLocalQuarticAtom_weighted_symbol (D : AdaptedInfraredCutoffData) (q : ℂ)
    (β : Fin 4 → Fin 4) (p : Fin 4 → ℝ × ℝ) :
    let a := q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2
    (packet7C3SeedPhysicalFactor D 4 : ℂ) *
      planeLabelTerm D (fun _ : Unit => 4) (fun _ => nativePositionLocalQuarticColors)
        (fun _ _ => []) (fun _ => VectorMeasure.dirac 0 a) 4 () β p =
      (jetLocalQuartic D.shell.p q).symbol 3 β p := by
  classical
  intro a
  obtain ⟨τ, hτ, ht⟩ := quarticColourOrder D
  have hscale : (packet7C3SeedPhysicalFactor D 4 : ℂ) * a = q := by
    rw [packet7C3SeedPhysicalFactor_four, ← (packet7C3Parameters D).sqrtDisc_sq, Complex.ofReal_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (packet7C3Parameters D).sqrtDisc_pos.ne'))
  have hcolour (π : Equiv.Perm (Fin 4)) :
      (∀ i, planeColourOfLabel D (β (π i)) = nativePositionLocalQuarticColors i) ↔
        ∀ i, β (π i) = τ i := by
    simp only [← ht, (planeColourOfLabel_injective D).eq_iff]
  have hsite : (jetLocalQuartic D.shell.p q).IsOnsite := jetLocalQuartic_isOnsite _ _
  rw [hsite.symbol_eq, Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp only [planeLabelTerm, dite_true, Fin.cast_eq_self, planeColourLeaf, hcolour,
      planeLatticeLeaf_onsite_quartic, jetLocalQuartic, JetKernel.onsite_value, forall_const, ite_true,
      jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    rw [jetWordDelta]
    change _ = q * (Matrix.of fun (i j : Fin 4) =>
      if (β i, JetMultiIndex.zero) = jetQuarticWord j then (1 : ℂ) else 0).det
    rw [Matrix.det_apply']
    simp only [Matrix.of_apply]
    rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun π : Equiv.Perm (Fin 4) =>
      (Equiv.Perm.sign π : ℂ) * if ∀ i, β (π i) = τ i then a else 0)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Equiv.coe_mulRight, map_mul, hτ, mul_one]
    simp only [Equiv.Perm.mul_apply, jetQuarticWord, Prod.mk.injEq, and_true]
    rw [← Equiv.prod_comp τ (fun i => if β (π i) = i then (1 : ℂ) else 0)]
    by_cases hp : ∀ i, β (π (τ i)) = τ i
    · simp only [hp, ite_true, Finset.prod_const_one, mul_one]
      calc
        (packet7C3SeedPhysicalFactor D 4 : ℂ) * ((Equiv.Perm.sign π : ℂ) * a) =
            (Equiv.Perm.sign π : ℂ) * ((packet7C3SeedPhysicalFactor D 4 : ℂ) * a) := by ring
        _ = _ := by rw [hscale, mul_comm]
    · obtain ⟨i, hi⟩ := not_forall.mp hp
      have hprod : (∏ k, if β (π (τ k)) = τ k then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp only [hp, ite_false, hprod, mul_zero]
  · intro m _ hm
    suffices hz : (jetLocalQuartic D.shell.p q).value 4 (fun i => (β i, m i)) 0 = 0 by
      change (jetLocalQuartic D.shell.p q).value 4 (fun i => (β i, m i)) 0 * _ = 0
      rw [hz, zero_mul]
    by_contra h
    obtain ⟨_, π, hπ⟩ := JetKernel.onsite_nonzero_word D.shell.p 4
      (by decide) (by decide) jetQuarticWord jetQuarticWord_balanced
      (jetQuarticWord_momentum _) q 4 (fun i => (β i, m i)) 0 h
    apply hm
    funext i
    have hi := congrArg Prod.snd (congrFun hπ (π.symm i))
    simpa [jetQuarticWord] using hi
  · simp

/-- The actual pure plane seed represents the zero-irrelevant sampled
input at depth zero, with the quartic in physical units. -/
theorem nativePositionPlanePureQuarticSeed_symbolInv (D : AdaptedInfraredCutoffData) (g : ℂ) :
    let labels := nativePositionOrdinaryTrackSeedLabels.2
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0)
      (nativePositionPlanePureQuarticSeed D g 0) 0
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
      (jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D 0 g)) := by
  classical
  intro labels d β p _ _
  let l₀ := nativePositionPureQuarticSeedLabel
  let q := packet7C3ComplexQuartic D 0 g
  let K := jetLocalQuartic D.shell.p q
  let U : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    nativePositionPlanePureQuarticSeed D g 0
  let F (l : NativeCenteredZeroIndex) := (packet7C3SeedPhysicalFactor D (d+2) : ℂ) *
    planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => []) U
      (d+2) l β p
  change HasSum F (K.symbol (d+1) β p)
  have hAt : F l₀ = K.symbol (d+1) β p := by
    by_cases hd : d = 2
    · subst d
      have hU : U l₀ = VectorMeasure.dirac 0 (q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2) := by
        change nativePositionPlanePureQuarticSeed D g 0 nativePositionPureQuarticSeedLabel = _
        simp only [nativePositionPlanePureQuarticSeed, Fin.cases_zero, q]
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
    change nativePositionPlanePureQuarticSeed D g 0 l = 0
    simp only [nativePositionPlanePureQuarticSeed, Fin.cases_zero]
    split_ifs with h
    · exact (hl h).elim
    · rfl
  simp only [F, planeLabelTerm_of_zero D _ _ _ _ _ _ hU, mul_zero]

/-- At every depth the ordinary prescribed contacts represent precisely
the quartic reinserted into the sampled pure history. -/
theorem nativePositionPrescribedContacts_zero_symbolInv
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    let labels := nativePositionLocalWordLabels
    let U := nativePositionContactAtoms labels (nativePositionPrescribedContacts D g w j)
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0) (U 0) j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
      (jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D j g)) := by
  classical
  intro labels U d β p _ _
  have hContact (l : NativePositionLocalLabel 0) :
      U 0 l = VectorMeasure.dirac 0 (nativePositionPrescribedOrdinaryContacts D g j l) := rfl
  let l₀ : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
  let q := packet7C3ComplexQuartic D j g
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

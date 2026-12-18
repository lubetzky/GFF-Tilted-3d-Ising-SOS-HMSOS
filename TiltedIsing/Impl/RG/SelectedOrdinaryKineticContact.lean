-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.W4B1KineticLabelSum
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.W4B1KineticIdentity
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann GMT20Parameters

private def kineticLegs (χ : Bool) (a : Fin 2) : ReceiverLegs 2 :=
  fun i => (nativePositionLocalPairColors χ i,
    if i = 0 then JetMultiIndex.zero else JetMultiIndex.unit a)

private theorem kineticLegs_directions (χ : Bool) (a : Fin 2) :
    selectedPlaneDirections (kineticLegs χ a 0) = [] ∧
      selectedPlaneDirections (kineticLegs χ a 1) = [a] := by
  fin_cases a <;> simp [kineticLegs, selectedPlaneDirections, JetMultiIndex.zero, JetMultiIndex.unit]

private theorem kineticLegs_eq_of_labels (β : ReceiverLegs 2) (a : Fin 2)
    (h : (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1)
    (h₀ : selectedPlaneDirections (β 0) = [])
    (h₁ : selectedPlaneDirections (β 1) = [a]) :
    β = kineticLegs (β 0).1.1 a := by
  funext i
  refine Prod.ext (congrFun h i) ?_
  fin_cases i
  · change (β 0).2 = JetMultiIndex.zero
    apply Subtype.ext
    funext k
    have hlen := congrArg List.length h₀
    simp [selectedPlaneDirections] at hlen
    fin_cases k <;> simp [JetMultiIndex.zero] <;> omega
  · change (β 1).2 = JetMultiIndex.unit a
    apply Subtype.ext
    funext k
    have hcount (b : Fin 2) := congrArg (List.count b) h₁
    fin_cases a <;> fin_cases k <;>
      first | simpa [selectedPlaneDirections, JetMultiIndex.unit, List.count_replicate] using hcount 0
            | simpa [selectedPlaneDirections, JetMultiIndex.unit, List.count_replicate] using hcount 1

/-- The quadratic kinetic subtraction in the prepared word. -/
@[expose] noncomputable def selectedP180KineticSubtraction
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) : SelectedPlaneWords :=
  prepared D g j (fun _ _ _ _ => 0)

private theorem kineticLocal (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (β : ReceiverLegs 2) (p : Slots 2 0 → Plane) :
    receiverLocal D (selectedPlaneDirections ∘ β)
      (selectedP180KineticSubtraction D g j 2 0 β Fin.elim0) p =
      -∑ a : Fin 2, if β = kineticLegs (β 0).1.1 a then
        planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (p (.inl 1)) [a] *
          nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1.1 a)
        else 0 := by
  classical
  let χ := (β 0).1.1
  by_cases hb : ∃ a, β = kineticLegs χ a
  · obtain ⟨a, hβ⟩ := hb
    have hdir₀ := (kineticLegs_directions χ a).1
    have hdir₁ := (kineticLegs_directions χ a).2
    rw [← hβ] at hdir₀ hdir₁
    have hc : (fun k => (β k).1) = nativePositionLocalPairColors χ :=
      congrArg (fun b : ReceiverLegs 2 => fun k => (b k).1) hβ
    have hmatch (a' : Fin 2) : ([a] : List (Fin 2)) = [a'] ↔ a = a' := by simp
    have hcoeff : (∑ a' : Fin 2,
        if (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
          selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a']
        then nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1.1 a')
        else 0) = nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ a) := by
      rw [Finset.sum_eq_single a]
      · simp [hc, χ, hdir₀, hdir₁]
      · intro a' _ hne
        simp [hdir₁, Ne.symm hne]
      · simp
    have horder : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 1 := by
      simp [ordinaryJetOrder, Fin.sum_univ_two, hdir₀, hdir₁]
    simp only [selectedP180KineticSubtraction, prepared, receiverLocal, planeTrimLocal,
      hcoeff, smul_zero, zero_sub, horder, Nat.reduceEqDiff, and_false, and_true,
      ite_false, ite_true]
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left hβ]
      simp [χ, hdir₀, hdir₁, Fin.prod_univ_two, planeDerivFactor]
    · intro a' _ hne
      have hne' : β ≠ kineticLegs χ a' := by
        intro he
        have hh := (kineticLegs_directions χ a').2
        rw [← he, hdir₁] at hh
        exact hne ((hmatch a').mp hh).symm
      simp [χ] at hne'
      simp [hne']
    · simp
  · have hcoeff : (∑ a : Fin 2,
        if (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
          selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
        then nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1.1 a)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact ite_eq_right fun h => hb ⟨a, kineticLegs_eq_of_labels β a h.1 h.2.1 h.2.2⟩
    have hb' (a : Fin 2) : β ≠ kineticLegs (β 0).1.1 a := fun h => hb ⟨a, h⟩
    simp [selectedP180KineticSubtraction, prepared, hcoeff, hb', receiverLocal,
      planeTrimLocal, planeFirstMoment]

private theorem kineticAlt (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) :
    receiverLocalAction D (selectedP180KineticSubtraction D g j) Fin.elim0 α p =
      ∑ π : Equiv.Perm (Fin 2), -(π.sign : ℂ) *
        ∑ χ : Bool, ∑ a : Fin 2, if nativePositionLocalPairColors χ = α ∘ π then
          planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (p (.inl (π 1))) [a] *
            nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ a)
          else 0 := by
  classical
  unfold receiverLocalAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [kineticLocal, mul_neg, Finset.sum_neg_distrib, neg_mul,
    Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl]
  congr 2
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : ReceiverLegs 2 => (β 0).1.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.sum_eq_single (kineticLegs χ a)]
  · simp [kineticLegs, nativePositionLocalPairColors]
    simp only [Function.comp_def]
    split_ifs <;> simp_all
  · intro β hβ hne
    have hχ := (Finset.mem_filter.mp hβ).2
    simp [hχ, hne]
  · simp [kineticLegs, nativePositionLocalPairColors]

/-- On the conserved quadratic labels of a flavour, the Dirac subtraction has the
same signed readout as the two interpolated kinetic words on the strict retained disc. -/
theorem selectedP180KineticSubtraction_eq_P7
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (q : ℝ × ℝ) (hq : momentumNorm (D.A q) < 2 * infraredScale D.shell 0) :
    let z := nativeStepRatio D g 0
    let α := planeColourOfLabel D ∘ jetQuadraticLabels w
    let p := planeRetainedMomenta (jetQuadraticLabels w) (fun _ => q)
    (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0 α p =
      ∑ w' : ℤˣ, (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure z (g / ((packet7C3Parameters D).discriminant : ℂ))
            Uo (kineticSeedMeasure D z)) 2 (.inr w') (jetQuadraticLabels w) (fun _ => q) := by
  classical
  intro z α p
  rw [kineticLabelSum_quadratic _ _ _ _ _ _ hq, kineticAlt]
  let χ := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D w) = 1)
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hα : α = nativePositionLocalPairColors χ ∘ sw := by
    funext i
    fin_cases i <;> simp [α, χ, sw, jetQuadraticLabels, planeColourOfLabel_white,
      planeColourOfLabel_black, nativePositionLocalPairColors]
  have hmatch (π : Equiv.Perm (Fin 2)) (χ' : Bool) :
      nativePositionLocalPairColors χ' = α ∘ π ↔ π = sw ∧ χ' = χ := by
    rw [hα]
    constructor
    · intro h
      have h₀ := congrFun h 0
      have hχ := congrArg Prod.fst h₀
      have hp : π 0 = 1 := by
        have hs := congrArg Prod.snd h₀
        rcases Fin.eq_zero_or_eq_succ (π 0) with h0 | ⟨i, hi⟩
        · simp [h0, sw, nativePositionLocalPairColors] at hs
        · fin_cases i
          exact hi
      have hπ : π = sw := by
        apply Equiv.ext
        intro i
        fin_cases i
        · simpa [sw] using hp
        · have hne : π 1 ≠ 1 := by
            intro he
            exact (by decide : (1 : Fin 2) ≠ 0) (π.injective (he.trans hp.symm))
          rcases Fin.eq_zero_or_eq_succ (π 1) with h0 | ⟨i, hi⟩
          · simpa [sw] using h0
          · fin_cases i
            exact (hne hi).elim
      exact ⟨hπ, by simpa [hp, sw, nativePositionLocalPairColors] using hχ⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      simp [sw]
  simp only [hmatch]
  rw [Finset.sum_eq_single sw]
  · rw [Finset.sum_eq_single χ]
    · simp only [true_and, ↓reduceIte]
      have hp₀ : p (.inl (sw 1)) = referenceWickCenterMomentum q := by
        simp [p, sw, planeRetainedMomenta, jetQuadraticLabels]
      rw [hp₀, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      have hs := packet7C3PositionScale_pos D
      let Q := packet7C3Parameters D
      let om := packet7C3Chirality (referenceLatticeOrientedFlavor D w)
      have hom : ((om : ℤ) : ℂ) = if χ then 1 else -1 := by
        change ((om : ℤ) : ℂ) = if decide (om = 1) then 1 else -1
        rcases Int.units_eq_one_or om with h | h <;> simp [h]
      have hdisp : linearDispersion D.shell w q =
          (Q.sqrtDisc : ℂ) * (-Complex.I * (Q.chartInv q).1 + ((om : ℤ) : ℂ) * (Q.chartInv q).2) := by
        rw [← dispersion_orientedChirality_eq D w q,
          ← show om = packet7C3Chirality (referenceLatticeOrientedFlavor D w) from rfl,
          ← Q.dispersion_chart om (Q.chartInv q), Q.chart_chartInv]
      rw [packet7C3SeedPhysicalFactor_two D, hdisp, hom, Fin.sum_univ_two]
      simp [nativePositionKineticContacts, nativePositionKineticLabel,
        nativePositionLocalPairColors, nativeDivisor_eq_one_add_stepRatio,
        planeDerivFactor_eq, planeSpectrumEquiv_apply, Q]
      have ht : ((packet7InitialRadius D : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith)
      dsimp only [z]
      generalize (1 + nativeStepRatio D (g : ℂ) 0)⁻¹ = d
      by_cases hc : χ <;> simp [hc] <;> field_simp [ht] <;> ring_nf <;>
        rw [Complex.I_sq] <;> ring
    · intro χ' _ hne
      simp [hne]
    · simp
  · intro π _ hne
    simp [hne]
  · simp

private theorem kineticAction_swap (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) :
    let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    receiverLocalAction D (selectedP180KineticSubtraction D g j) Fin.elim0
      (α ∘ sw) (p ∘ Equiv.sumCongr sw (Equiv.refl (Fin 0))) =
    -receiverLocalAction D (selectedP180KineticSubtraction D g j) Fin.elim0 α p := by
  classical
  intro sw
  rw [kineticAlt, kineticAlt, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulLeft sw) _ _ fun π => ?_
  have h : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap (by decide)
  simp [Equiv.Perm.sign_mul, h, Function.comp_def, Equiv.Perm.mul_apply]
  split_ifs <;> simp_all

/-- The same signed kinetic comparison with the two retained labels reversed. -/
theorem selectedP180KineticSubtraction_eq_P7_swapped
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (q : ℝ × ℝ) (hq : momentumNorm (D.A q) < 2 * infraredScale D.shell 0) :
    let z := nativeStepRatio D g 0
    let labels : Fin 2 → Fin 4 := ![jetWhiteLabel w, jetBlackLabel w]
    (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0
          (planeColourOfLabel D ∘ labels) (planeRetainedMomenta labels (fun _ => q)) =
      ∑ w' : ℤˣ, (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure z (g / ((packet7C3Parameters D).discriminant : ℂ))
            Uo (kineticSeedMeasure D z)) 2 (.inr w') labels (fun _ => q) := by
  intro z labels
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hl : labels = jetQuadraticLabels w ∘ sw := by
    funext i
    fin_cases i <;> simp [labels, sw, jetQuadraticLabels]
  rw [show (planeColourOfLabel D ∘ labels) = (planeColourOfLabel D ∘ jetQuadraticLabels w) ∘ sw
    by rw [hl]; rfl]
  rw [show planeRetainedMomenta labels (fun _ => q) =
    planeRetainedMomenta (jetQuadraticLabels w) (fun _ => q) ∘ Equiv.sumCongr sw (Equiv.refl (Fin 0))
    by rw [hl]; exact planeRetainedMomenta_comp sw _ (fun _ => q)]
  rw [kineticAction_swap, mul_neg]
  rw [selectedP180KineticSubtraction_eq_P7 D g Uo w q hq,
    kineticLabelSum_quadratic _ _ _ _ _ _ hq]
  dsimp only [labels]
  rw [kineticLabelSum_quadratic_swapped _ _ _ _ _ _ hq, neg_neg]

/-- The ordinary kinetic comparison on the entire conserved quadratic sector of the strict
retained disc. A charged colour word has zero contribution on both sides. -/
theorem selectedP180OrdinaryKineticContact_eq_P7
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hq : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0)
    (hCons : (∑ i, infraredPhysicalMomenta D.shell.p β q i) = 0) :
    let z := nativeStepRatio D g 0
    (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0
          (planeColourOfLabel D ∘ β) (planeRetainedMomenta β q) =
      ∑ w : ℤˣ, (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure z (g / ((packet7C3Parameters D).discriminant : ℂ))
            Uo (kineticSeedMeasure D z)) 2 (.inr w) β q := by
  classical
  intro z
  by_cases hc : (∑ i, referenceFlavorCharge (β i)) = 0
  · obtain ⟨w, he⟩ := neutral_pair_labels β (infraredBalanced_of_flavorCharge_zero β hc) hc
    have hq' : q 0 = q 1 := neutral_pair_momenta D.shell.p w q (he.imp
      (fun h => by rw [← h]; exact hCons) (fun h => by rw [← h]; exact hCons))
    have hq'' : q = fun _ => q 0 := by
      funext i
      fin_cases i
      · rfl
      · exact hq'.symm
    rcases he with he | he
    · rw [he, hq'']
      exact selectedP180KineticSubtraction_eq_P7 D g Uo w (q 0) (hq 0)
    · rw [he, hq'']
      exact selectedP180KineticSubtraction_eq_P7_swapped D g Uo w (q 0) (hq 0)
  · have hL : receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0
        (planeColourOfLabel D ∘ β) (planeRetainedMomenta β q) = 0 := by
      rw [kineticAlt]
      refine Finset.sum_eq_zero fun π _ => ?_
      have hmatch (χ : Bool) : nativePositionLocalPairColors χ ≠ (planeColourOfLabel D ∘ β) ∘ π := by
        intro he
        apply hc
        refine flavorCharge_eq_zero_of_colourMatch D β π _ (fun i => (congrFun he i).symm) ?_
        intro ω
        by_cases h : χ = ω <;> simp [colourChiralityCharge, nativePositionLocalPairColors, Fin.sum_univ_two, h]
      simp [hmatch]
    rw [hL, mul_zero]
    symm
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [kineticLabelTerm_eq_zero_of_charged D _ w β q hc, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

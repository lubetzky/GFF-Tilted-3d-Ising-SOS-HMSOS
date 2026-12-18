-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagSingletonContactRead
import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarSingletonContact
import all TiltedIsing.Impl.RG.RouteBReferencePlaneSeedNeutral
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import all TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts
import TiltedIsing.Impl.Reference.PlaneContactsNeutral

/-! # The singleton Taylor contact in every two-field colour order -/

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem singletonAction_atZero_eq_mass_sub_swap
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) :
    let τ := Equiv.swap (0 : Fin 2) 1
    receiverAction D B col α 0 =
      B 2 1 (fun l => (α l, JetMultiIndex.zero)) col Set.univ -
        B 2 1 (fun l => (α (τ l), JetMultiIndex.zero)) col Set.univ := by
  classical
  intro τ
  have hSum (π : Equiv.Perm (Fin 2)) :
      (∑ δ : Fin 2 → JetMultiIndex,
        receiverLocal D (selectedPlaneDirections ∘ fun l => (α (π l), δ (π l)))
          (B 2 1 (fun l => (α (π l), δ (π l))) col) (0 : Slots 2 1 → Plane)) =
        B 2 1 (fun l => (α (π l), JetMultiIndex.zero)) col Set.univ := by
    rw [Finset.sum_eq_single (fun _ : Fin 2 => JetMultiIndex.zero)]
    · simp [receiverLocal, ordinaryJetOrder, selectedPlaneDirections, JetMultiIndex.zero]
    · intro δ _ hδ
      have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ fun l => (α (π l), δ (π l))) ≠ 0 := by
        intro h
        apply hδ
        funext l
        simpa only [Equiv.apply_symm_apply] using receiverOrderZero_jetZero _ h (π.symm l)
      simp only [receiverLocal, true_and, ite_eq_right hOrder]
    · simp
  have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    dsimp [τ]
    decide
  have hNot : (1 : Equiv.Perm (Fin 2)) ∉ ({τ} : Finset _) := by
    dsimp [τ]
    decide
  rw [← routeB_receiverLocalAction_singleton_eq_atZero D B col α 0]
  unfold receiverLocalAction
  rw [receiverAlt_selectedJets]
  simp [hSum, hPerm, hNot, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), τ, sub_eq_add_neg]

private theorem singletonAction_atZero_eq_zero_of_alternated_neutral
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool)
    (hα : ¬ PlaneFlavourNeutral D α)
    (hB : ∀ β : ReceiverLegs 2, ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) →
      routeBReceiverAlternated B 2 1 β col = 0) :
    receiverAction D B col α 0 = 0 := by
  let χ (i : Fin 2) := (α i).1
  let τ (i : Fin 2) := !(α i).2
  have hColour : (fun i => (χ i, !τ i)) = α := by
    funext i
    simp [χ, τ]
  have hFlip : ¬ PlaneFlavourNeutral D (fun i => (χ i, τ i)) := by
    intro h
    apply hα
    change (∑ i, planeColourCharge D ((α i).1, !(α i).2)) = 0 at h
    change (∑ i, planeColourCharge D (α i)) = 0
    simp only [planeColourCharge_flip, Finset.sum_neg_distrib, neg_eq_zero] at h
    simpa using h
  have h := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D B col χ τ 0
    (fun β => complexMeasure_isFiniteMeasure_variation _)
  rw [hColour] at h
  change (∑ δ : Fin 2 → JetMultiIndex,
    let β : ReceiverLegs 2 := fun l => ((χ l, τ l), δ l)
    receiverLeaf D (routeBReceiverAlternated B 2 1 β col) (selectedPlaneDirections ∘ β) 0) =
    _ at h
  have hZero (δ : Fin 2 → JetMultiIndex) :
      routeBReceiverAlternated B 2 1 (fun l => ((χ l, τ l), δ l)) col = 0 := hB _ hFlip
  simp_rw [hZero, receiverLeaf_zero] at h
  simp only [Finset.sum_const_zero] at h
  have hn : ((2 : ℕ).factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  exact (mul_eq_zero.mp h.symm).resolve_left hn

private theorem singletonContact_neutral
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ) (j : ℕ)
    (col : Fin 1 → Fin 3) (β : ReceiverLegs 2)
    (hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β)) :
    receiverContact D g c j 2 1 β col = 0 := by
  have h (ω : Bool) : (fun l => (β l).1) ≠ nativePositionLocalPairColors ω := by
    intro he
    apply hβ
    change PlaneFlavourNeutral D (fun l => (β l).1)
    rw [he]
    exact planeFlavourNeutral_localPairColors D ω
  classical
  have H (ω : Bool) : nativePositionPrescribedMarkedContacts D g
      (if ω then 1 else -1) j (fun l => (β l).1) = 0 := by
    cases ω <;> simp only [nativePositionPrescribedMarkedContacts, Bool.false_eq_true,
      ite_false, ite_true, show decide ((-1 : ℤˣ) = 1) = false by decide]
    all_goals split_ifs with he
    all_goals first | rfl | exact (h _ he).elim
  simp [receiverContact, H]

private theorem neutralPair_lattice_orders (a : Fin 2 → Fin 4)
    (h : ∑ l, referenceFlavorCharge (a l) = 0) :
    ∃ i, a = ![jetBlackLabel i, jetWhiteLabel i] ∨
      a = ![jetBlackLabel i, jetWhiteLabel i] ∘ Equiv.swap (0 : Fin 2) 1 := by
  have hv : a = ![a 0, a 1] := by
    funext l
    fin_cases l <;> rfl
  rw [hv] at h ⊢
  generalize a 0 = u at h ⊢
  generalize a 1 = v at h ⊢
  fin_cases u <;> fin_cases v <;>
    first | exact ⟨0, Or.inl (by decide)⟩ | exact ⟨0, Or.inr (by decide)⟩
          | exact ⟨1, Or.inl (by decide)⟩ | exact ⟨1, Or.inr (by decide)⟩
          | exfalso; revert h; decide

/-- The two-field singleton Taylor contact on a positive shell follows from
the incoming identity and the neutrality of the same alternating receiver. -/
theorem routeB_preparedSingletonContact_succ_of_incoming
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (k : ℕ) (hb : 0 ≤ band)
    (B : SelectedPlaneWords) (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g cL V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}).toPrimitive
    let c (r : Fin 3) (χ : Bool) := cL r (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    (‖nativeStepRatio D g (k+1)‖ ≤ 1/2) →
    Packet9RouteBPreparedIncomingOnBand D (k+1) band 2
      (Q.sourcePrepared (k+1)) (routeBReceiverAlternated B) →
    (∀ β : ReceiverLegs 2, ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) →
      routeBReceiverAlternated B 2 1 β col = 0) →
    receiverAction D B col α 0 = receiverAction D (receiverContact D g c (k+1)) col α 0 := by
  classical
  intro D Z Q c hz hIn hB
  let W := receiverContact D g c (k+1)
  let τ := Equiv.swap (0 : Fin 2) 1
  by_cases hn : PlaneFlavourNeutral D α
  · let a := labelOfColour D ∘ α
    have hA : planeColourOfLabel D ∘ a = α := by
      funext l
      exact planeColourOfLabel_labelOfColour D _
    obtain ⟨i, hi⟩ := neutralPair_lattice_orders a hn
    let b : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    have hDiag : receiverAction D B col (planeColourOfLabel D ∘ b) 0 =
        receiverAction D W col (planeColourOfLabel D ∘ b) 0 :=
      routeB_preparedSingleton_atZero_eq_contact_of_incoming A band g cL V hfin k hb B col i hz hIn
    rw [← hA]
    rcases hi with hi | hi
    · rw [hi]
      exact hDiag
    · rw [hi]
      change receiverAction D B col ((planeColourOfLabel D ∘ b) ∘ τ) 0 =
        receiverAction D W col ((planeColourOfLabel D ∘ b) ∘ τ) 0
      have hSwap (U : SelectedPlaneWords) :
          receiverAction D U col ((planeColourOfLabel D ∘ b) ∘ τ) 0 =
            -receiverAction D U col (planeColourOfLabel D ∘ b) 0 := by
        rw [singletonAction_atZero_eq_mass_sub_swap, singletonAction_atZero_eq_mass_sub_swap]
        simp [τ, Function.comp_def, neg_sub]
      rw [hSwap B, hSwap W, hDiag]
  · rw [singletonAction_atZero_eq_zero_of_alternated_neutral D B col α hn hB,
      singletonAction_atZero_eq_mass_sub_swap]
    have hSwap : ¬ PlaneFlavourNeutral D (α ∘ τ) := by
      intro h
      exact hn ((Equiv.sum_comp τ (fun l => referenceFlavorCharge (labelOfColour D (α l)))).symm.trans h)
    rw [singletonContact_neutral D g c (k+1) col (fun l => (α l, JetMultiIndex.zero)) hn,
      singletonContact_neutral D g c (k+1) col (fun l => (α (τ l), JetMultiIndex.zero)) hSwap]
    simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

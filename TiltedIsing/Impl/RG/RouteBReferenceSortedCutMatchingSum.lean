-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedSignedMatching
public import TiltedIsing.Impl.RG.RouteBReferenceSortedMatchingMask
import TiltedIsing.Impl.RG.RouteBReferenceContractedMatchingIndex
import TiltedIsing.Impl.RG.RouteBReferenceConservedFlavourSum

/-! # The matching and line-flavour sum of a sorted contracted cut -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The expanded signed lattice term, including its connectivity and child guards. -/
@[expose] noncomputable def routeB_latticeGuardedMatchingTerm
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m : ℕ} {src : Fin (r+1) → ℕ}
    (L : JetKernelOneStepColorDatum (r+1)) (legs : ∀ v, Fin (L.degree v+2) → SelectedPlaneLeg)
    (π : ∀ v, Equiv.Perm (Fin (L.degree v+2))) (keep : Fin m ≃ Σ v, Fin (src v))
    (out : Equiv.Perm (Fin L.external)) (α : Fin L.external → Fin 4)
    (u : Fin L.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (τ : Equiv.Perm (Fin L.pairs)) (ω : Fin L.pairs → Fin 2) : ℂ :=
  let lab (v : Fin (r+1)) := routedSlotLabels τ ω α ∘ (L.family.words v).get
  let C := ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r *
    (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ L.pairs)
  if hc : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤ then
    if ∀ v, (∀ l, (legs v (π v l)).1 =
        planeColourOfLabel D (lab v (Fin.cast (L.length v).symm l))) ∧
        (L.mask v (fun l => (lab v l, JetMultiIndex.zero)) ∧
          (∑ l, referenceFlavorCharge (lab v l)) = 0) then
      (L.family.wickSign * (((∏ v, (π v).sign : ℤˣ) : ℤ) : ℂ) *
        (τ.sign : ℂ) * (out.sign : ℂ)) * C *
      routeB_orderedLatticeMatchingRead D g j L legs (fun v => (π v).symm)
        keep τ ω α u η U col hc
    else 0
  else 0

/-- The signed plane term at a fixed incoming word and line-flavour assignment. -/
@[expose] noncomputable def routeB_planeGuardedMatchingTerm
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {β : ReceiverLegs f} (s : SelectedPlaneShape (m := m) β)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (κ : Slots f m → Plane)
    (α : Fin f → Fin 4) (σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2) : ℂ :=
  let A := selectedPlaneOccurrenceFamily s
  if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ ∧
      (∀ v, (Prod.fst ∘ s.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω
        (planeColourOfLabel D ∘ α) (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1) then
    A.wickSign * ((∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (κ (.inl l)) (selectedPlaneDirections (s.legs (s.pick (.inr (.inr l))).1
        (s.pick (.inr (.inr l))).2))) *
      planeRoutedReadoutTerm D g j A s.pick 0 (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
        (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
        (selectedPlaneVertexInput s U col) κ σ)
  else 0

/-- Summing the plane guard over line flavours returns the ordinary masked
plane read. The exterior test and Wick sign are the same in every summand. -/
theorem routeB_planeGuardedMatchingTerm_sum_flavours
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {β : ReceiverLegs f} (s : SelectedPlaneShape (m := m) β)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (κ : Slots f m → Plane)
    (α : Fin f → Fin 4) (σ : Equiv.Perm (Fin s.q)) :
    let A := selectedPlaneOccurrenceFamily s
    let C := A.wickSign * (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (κ (.inl l)) (selectedPlaneDirections (s.legs (s.pick (.inr (.inr l))).1
        (s.pick (.inr (.inr l))).2)))
    let R := planeRoutedReadoutTerm D g j A s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
      (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
      (selectedPlaneVertexInput s U col) κ σ
    (∑ ω, routeB_planeGuardedMatchingTerm D g j s U col κ α σ ω) =
      if (Prod.fst ∘ β) = planeColourOfLabel D ∘ α then C * R else 0 := by
  intro A C R
  let M (ω : Fin s.q → Fin 2) := ∀ v,
    (Prod.fst ∘ s.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω (planeColourOfLabel D ∘ α)
      (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1
  have hterm (ω : Fin s.q → Fin 2) :
      routeB_planeGuardedMatchingTerm D g j s U col κ α σ ω = C * (if M ω then R else 0) := by
    unfold routeB_planeGuardedMatchingTerm
    dsimp only
    by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · by_cases hm : M ω
      · rw [if_pos ⟨hc, hm⟩, if_pos hm]
        exact (mul_assoc _ _ _).symm
      · rw [if_neg (fun h => hm h.2), if_neg hm, mul_zero]
    · have hR : R = 0 := by
        unfold R planeRoutedReadoutTerm
        rw [dif_neg hc]
      rw [if_neg (fun h => hc h.1), hR, ite_self, mul_zero]
  have hSum : (if (Prod.fst ∘ β) = planeColourOfLabel D ∘ α then R else 0) =
      ∑ ω, if M ω then R else 0 :=
    routeB_fixedWordMatching_sum_flavours D g j s U col κ σ (planeColourOfLabel D ∘ α)
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← hSum]
  split <;> simp only [if_pos, if_neg, *, mul_zero]

/-- The finite sorted plane matching sum agrees with the expanded lattice sum
on the corresponding retained datum. Both sums include disconnected matchings
and all line flavours, and the exterior permutation is carried by the same cut. -/
theorem routeB_sortedCut_sum_matchings
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r m : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1))
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v)) (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (α : Fin K.degree → Fin 4) (u : Fin K.degree → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) (U : SelectedPlaneWords)
    (κ : Fin K.degree ⊕ Fin m → ReferenceSamplingPlane)
    (hκRead : κ = Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l)))
    (hκ : ∑ l, κ l = 0)
    (hN : ∀ v, PlaneFlavourNeutral (physicalNativeShellChart D₀) (Prod.fst ∘ legs v)) :
    let D := physicalNativeShellChart D₀
    let L := planeLatticeDatum K π he
    let e := finCongr (planeLatticeDatum_external K π he)
    ∃ t₀ : Equiv.Perm (Fin K.degree), ∀ p : Equiv.Perm (Fin K.degree),
      let s := finiteWindowRetainedShape he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep p
      let t := p⁻¹ * t₀
      (∑ σ, ∑ ω, routeB_planeGuardedMatchingTerm D g j s U col κ α σ ω) =
        ∑ τ, ∑ ω, routeB_latticeGuardedMatchingTerm D g j L legs π keep
          (e.symm.permCongr t) ((α ∘ t) ∘ e) ((u ∘ t) ∘ e) η U col τ ω := by
  intro D L e
  obtain ⟨b₀,w₀,t₀,hs⟩ := routeB_sortedRetainedReceiverMatching_eq D₀ g j hz legs K π he
    keep hkeep α u η col U κ hκRead hκ hN L rfl
  refine ⟨t₀, ?_⟩
  intro p s t
  let b := (finiteWindowRetainedCutPerms K).1⁻¹ * b₀
  let w := (finiteWindowRetainedCutPerms K).2⁻¹ * w₀
  let A := selectedPlaneOccurrenceFamily s
  let E := finCongr (planeLatticeDatum_pairs K π he)
  obtain ⟨hA,hSlot,hRow⟩ := hs p
  rw [← routeB_sum_contractedMatching_reindex E b w]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ω _ => ?_
  let τ := E.symm.permCongr (((wickRelabel b w).symm σ)⁻¹)
  let ω' := (ω ∘ (σ.trans b.symm).symm) ∘ E
  have hConn : ((diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤) ↔
      (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ :=
    routeB_orderedMatching_connected_iff (planeLatticeDatum_pairs K π he)
      (planeLatticeDatum_external K π he) L.family A (planeWordPerm K π he) b w σ t hA
  let lab (v : Fin (r+1)) := routedSlotLabels τ ω' ((α ∘ t) ∘ e) ∘ (L.family.words v).get
  let latticeGuard : Prop := ∀ v, (∀ l, (legs v (π v l)).1 =
      planeColourOfLabel D (lab v (Fin.cast (L.length v).symm l))) ∧
      (L.mask v (fun l => (lab v l, JetMultiIndex.zero)) ∧
        (∑ l, referenceFlavorCharge (lab v l)) = 0)
  let planeGuard : Prop := ∀ v, (Prod.fst ∘ s.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω
    (planeColourOfLabel D ∘ α) (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1
  have hGuard (v) : ((∀ l, (legs v (π v l)).1 =
      planeColourOfLabel D (lab v (Fin.cast (L.length v).symm l))) ∧
      (L.mask v (fun l => (lab v l, JetMultiIndex.zero)) ∧
        (∑ l, referenceFlavorCharge (lab v l)) = 0)) ↔
      ((Prod.fst ∘ s.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω
        (planeColourOfLabel D ∘ α) (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1) := routeB_sortedMatching_childGuard_iff_of_sortedSlots D
    (fun v l => (legs v l).1) K π he s.pick b w σ t ω α v (hN v) (hSlot v)
  change routeB_planeGuardedMatchingTerm D g j s U col κ α σ ω =
    routeB_latticeGuardedMatchingTerm D g j L legs π keep
      (e.symm.permCongr t) ((α ∘ t) ∘ e) ((u ∘ t) ∘ e) η U col τ ω'
  unfold routeB_planeGuardedMatchingTerm routeB_latticeGuardedMatchingTerm
  dsimp only
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · have hcL := hConn.mpr hc
    rw [dif_pos hcL]
    by_cases hm : planeGuard
    · have hPairs : L.pairs = K.pairs := planeLatticeDatum_pairs K π he
      have hmL : latticeGuard := fun v => (hGuard v).mpr (hm v)
      have hmP : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ ∧
          planeGuard := ⟨hc, hm⟩
      rw [if_pos hmP]
      split
      · rw [show (((packet7C3Parameters D).sqrtDisc : ℂ) /
            ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ L.pairs =
              (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs
            from congrArg (fun q : ℕ => (((packet7C3Parameters D).sqrtDisc : ℂ) /
              ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) hPairs]
        obtain ⟨_, h⟩ := hRow σ ω hc hm
        exact h
      · rename_i hFalse
        exact (hFalse hmL).elim
    · have hmL : ¬ latticeGuard := fun h => hm (fun v => (hGuard v).mp (h v))
      rw [if_neg (fun h => hm h.2)]
      split
      · rename_i hTrue
        exact (hmL hTrue).elim
      · rfl
  · rw [if_neg (fun h => hc h.1), dif_neg (fun h => hc (hConn.mp h))]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

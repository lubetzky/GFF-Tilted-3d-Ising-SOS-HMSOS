-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedChildCoordinates
public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedChildCoordinates
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels

/-! # Equality of the actual incoming leaves at a common matching -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem vacuumReceiverLeaf_congr_cast
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    {f F n N : ℕ} (hf : f = F) (hn : n = N)
    (β : Fin f → SelectedPlaneLeg) (β' : Fin F → SelectedPlaneLeg)
    (c : Fin n → Fin 3) (c' : Fin N → Fin 3)
    (p : Fin f ⊕ Fin n → ReferenceSamplingPlane) (p' : Fin F ⊕ Fin N → ReferenceSamplingPlane)
    (hβ : ∀ k, β k = β' (Fin.cast hf k)) (hc : ∀ l, c l = c' (Fin.cast hn l))
    (hp : ∀ l, p l = p' (Sum.map (Fin.cast hf) (Fin.cast hn) l)) :
    receiverLeaf D (U f n β c) (selectedPlaneDirections ∘ β) p =
      receiverLeaf D (U F N β' c') (selectedPlaneDirections ∘ β') p' := by
  subst F N
  have hb : β = β' := funext fun i => by simpa only [Fin.cast_eq_self] using hβ i
  have hc' : c = c' := funext fun i => by simpa only [Fin.cast_eq_self] using hc i
  have hp' : p = p' := by
    funext l
    cases l with
    | inl k => simpa only [Sum.map_inl, Fin.cast_eq_self] using hp (.inl k)
    | inr k => simpa only [Sum.map_inr, Fin.cast_eq_self] using hp (.inr k)
  rw [hb, hc', hp']

/-- The actual lattice incoming leaf and the plane leaf have identical
signed momenta, colours and jets. The derivative sum uses the complete
word at the common cut. No permutation of the ordered sources is made. -/
theorem vacuumMatchedChildLeafSum
    (D : AdaptedInfraredCutoffData) {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2)
    (p : Fin s.q → ReferenceSamplingPlane) (η : Fin m → ReferenceSamplingPlane)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (v : Fin (s.r+1)) :
    let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let owner (l : Fin m) := (s.sourceSlots l).1
    let f := (A.words v).length
    let n := (item5AllocationSlots owner v).length
    let slots := item5AllocationSlotsEquiv owner v
    let t := referenceWickAngularMomentum ∘ p
    let β := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4) ∘ (A.words v).get
    let ℓ := routedSlotMomenta σ t (Fin.elim0 : Fin 0 → ℝ × ℝ) ∘ (A.words v).get
    let κ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) η
    let μ := Sum.elim (fun k => referenceWickCenterMomentum (jetLabelSign (β k) • ℓ k))
      (fun l => η (slots l).val)
    let X (δ : Fin f → JetMultiIndex) k := routeBVacuumJetLegEquiv D (β k, δ k)
    let Y (δ : Fin (s.fields v) → JetMultiIndex) k :=
      ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,k⟩)).1, δ k)
    (∑ δ : Fin f → JetMultiIndex,
      receiverLeaf D (U f n (X δ) (fun l => col (slots l).val)) (selectedPlaneDirections ∘ X δ) μ) =
    ∑ δ : Fin (s.fields v) → JetMultiIndex,
      receiverLeaf D (U (s.fields v) (s.sources v) (Y δ) (fun l => col (s.sourceSlots.symm ⟨v,l⟩)))
        (selectedPlaneDirections ∘ Y δ) (planeLegMomentum pick s.sourceSlots σ p κ v) := by
  intro A pick owner f n slots t β ℓ κ μ X Y
  obtain ⟨hf, hField⟩ := vacuumMatchedChildFieldCoordinates D s b w σ ω
    (fun _ => JetMultiIndex.zero) p η v
  obtain ⟨hn, hOrdinal⟩ := vacuumMatchedChildSourceOrdinals s v
  obtain ⟨hn', hSource⟩ := packet9RouteB_vacuumSourceMomentum_eq_allocated s σ p η v
  let E := Equiv.arrowCongr (finCongr hf) (Equiv.refl JetMultiIndex)
  rw [← E.sum_comp (fun δ => receiverLeaf D (U f n (X δ) (fun l => col (slots l).val))
    (selectedPlaneDirections ∘ X δ) μ)]
  apply Finset.sum_congr rfl
  intro δ _
  symm
  apply vacuumReceiverLeaf_congr_cast D U hf hn
  · intro k
    apply Prod.ext
    · have hColour := congrArg Prod.fst (hField k).1
      exact hColour
    · change δ k = δ ((finCongr hf).symm ((finCongr hf) k))
      rw [Equiv.symm_apply_apply]
  · intro l
    exact congrArg col (hOrdinal l)
  · intro l
    rcases l with k | k
    · exact (hField k).2
    · simpa only [planeLegMomentum, Sum.elim_inr, Sum.map_inr, κ, μ] using hSource k

/-- After the lattice receiver is expanded in local permutations, its leaf at a matching
has the same field labels, jets and tested momentum tuple as the corresponding plane leaf.
The field permutation acts only on field slots. -/
theorem routeB_retainedChildReceiverLeaf
    (D : AdaptedInfraredCutoffData) {r q f m : ℕ} {d src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (pick : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ i, Fin (d i))
    (slot : Fin m ≃ Σ i, Fin (src i)) (hSlot : ∀ i, StrictMono (fun l => slot.symm ⟨i,l⟩))
    (b w σ : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin f))
    (ω : Fin q → Fin 2) (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (mm : Fin q → ReferenceSamplingPlane)
    (δ : Fin q ⊕ (Fin q ⊕ Fin f) → JetMultiIndex)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (v : Fin (r+1)) (hv : d v = (A.words v).length) (π : Equiv.Perm (Fin (d v))) :
    let pick' := exchangedPick (relabelPick pick b w p)
    let τ := ((wickRelabel b w).symm σ)⁻¹
    let label := routedSlotLabels τ (ω ∘ (σ.trans b.symm).symm) (α ∘ p)
    let momentum := routedSlotMomenta τ (referenceWickAngularMomentum ∘ mm) (u ∘ p)
    let κ : Fin f ⊕ Fin m → ReferenceSamplingPlane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α (p l)) • u (p l)))
      (fun l => referenceWickCenterMomentum (η l))
    let leg (l : Fin (d v)) := routeBRetainedMatchingLegs D σ ω (planeColourOfLabel D ∘ α) δ
      (pick.symm ⟨v,l⟩)
    let i (l : Fin (A.words v).length) :=
      (A.words v).get (Fin.cast hv (π.symm (Fin.cast hv.symm l)))
    let β (l : Fin (A.words v).length) := (planeColourOfLabel D (label (i l)), (leg (Fin.cast hv.symm l)).2)
    let owner (l : Fin m) := (slot l).1
    let n := (item5AllocationSlots owner v).length
    let c (l : Fin n) := (item5AllocationSlotsEquiv owner v l).val
    (∀ k : Fin (d v), (A.words v).get (Fin.cast hv k) = slotEnum q f (pick'.symm ⟨v,π k⟩)) →
    receiverLeaf D (B (d v) (src v) leg (fun l => col (slot.symm ⟨v,l⟩)))
        (selectedPlaneDirections ∘ leg) (planeLegMomentum pick' slot τ mm κ v) =
      receiverLeaf D (B (A.words v).length n β (col ∘ c)) (selectedPlaneDirections ∘ β)
        (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (label (i l)) • momentum (i l)))
          (fun l => referenceWickCenterMomentum (η (c l)))) := by
  intro pick' τ label momentum κ leg i β owner n c hWord
  obtain ⟨hn,hFields,hSources⟩ :=
    routeB_retainedChildCoordinates D A pick slot hSlot b w σ p ω α u η δ mm v hv π hWord
  apply vacuumReceiverLeaf_congr_cast D B hv hn
  · intro l
    apply Prod.ext
    · simpa only [leg, β, i, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] using
        (hFields (π.symm l)).1
    · simp [β]
  · intro l
    exact congrArg col ((routeB_retainedSourceOrdinals slot hSlot v).choose_spec l)
  · intro l
    rcases l with l | l
    · simpa only [Sum.map_inl, Sum.elim_inl, pick', τ, κ, label, momentum, i, Function.comp_apply,
        Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] using (hFields (π.symm l)).2
    · exact hSources l

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

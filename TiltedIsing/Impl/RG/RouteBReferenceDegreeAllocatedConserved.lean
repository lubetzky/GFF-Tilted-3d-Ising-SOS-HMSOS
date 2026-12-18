-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDegreeDatumRegroup
public import TiltedIsing.Impl.RG.RouteBReferenceContractedRootConserved
import TiltedIsing.Impl.RG.RouteBReferenceLatticeDegreeFibre

/-! # The conserved lattice datum fibre summed over source owners -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem sumOwners_swap {T O : Type} {P : T → Type}
    [Fintype T] [Fintype O] [∀ t, Fintype (P t)] (row : O → (Σ t, P t) → ℂ) :
    (∑' t : T, ∑ o : O, ∑ p : P t, row o ⟨t,p⟩) =
      ∑ o : O, ∑' a : Σ t, P t, row o a := by
  simp only [tsum_fintype, Fintype.sum_sigma]
  exact Finset.sum_comm

/-- At one ordered owner the weighted datum rows sum to the neutral plane
word and pick fibre at the same arity and child degrees. -/
theorem routeB_conservedDegreeOwnerSum_eq
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r m f : ℕ} (d : Fin (r+1) → ℕ) (he : ∀ v, Even (d v+2))
    (owner : Fin m → Fin (r+1))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (B : SelectedPlaneWords)
    (hκ : ∑ l : Fin f ⊕ Fin m, Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l)) l = 0) :
    let D := physicalNativeShellChart D₀
    let Word := ∀ v, ReceiverLegs (d v+2)
    let neutral (β : Word) := ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ β v)
    let norm := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (packet7C3SeedPhysicalFactor D f : ℂ)
    let U : SelectedPlaneWords := fun t k β c =>
      ∑ π : Equiv.Perm (Fin t), ((π.sign : ℂ) / (t.factorial : ℂ)) •
        (B t k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    (∑' a : Σ L : RouteBFixedDegreeDatum d f, Equiv.Perm (Fin L.val.external),
      let e := finCongr a.1.property.2.1
      routeBConservedOwnerRead D (nativeStepRatio D g) j U a.1.val (α ∘ e) (u ∘ e) η col owner a.2) =
      norm * ∑ β : Word, if neutral β then
        ∑' p : RouteBFixedWordPick f β,
          routeB_fixedWordPlaneDatumRead D g j β he (routeBItem5OrderedKeep owner)
            (routeBItem5OrderedKeep_strictMono owner) α u η B col p
        else 0 :=
  routeB_weightedDegreeDatumSum_eq D₀ g j hz d he owner α u η col B hκ

/-- At fixed arity and incoming degrees the actual conserved lattice datum
sum is the corresponding owner and plane-pick sum, with one common
normalization outside the finite row sums. -/
theorem routeB_conservedDegreeDatumSum_eq
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r m f : ℕ} (d : Fin (r+1) → ℕ) (he : ∀ v, Even (d v+2))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (B : SelectedPlaneWords)
    (hκ : ∑ l : Fin f ⊕ Fin m, Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l)) l = 0) :
    let D := physicalNativeShellChart D₀
    let Word := ∀ v, ReceiverLegs (d v+2)
    let neutral (β : Word) := ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ β v)
    let norm := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (packet7C3SeedPhysicalFactor D f : ℂ)
    let U : SelectedPlaneWords := fun t k β c =>
      ∑ π : Equiv.Perm (Fin t), ((π.sign : ℂ) / (t.factorial : ℂ)) •
        (B t k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    (∑' a : RouteBFixedDegreeDatum d f,
      routeBConservedAllocatedRead D (nativeStepRatio D g) j U a.val
        (α ∘ finCongr a.property.2.1) (u ∘ finCongr a.property.2.1) η col) =
      norm * ∑ owner : Fin m → Fin (r+1), ∑ β : Word,
        if neutral β then
          ∑' p : RouteBFixedWordPick f β,
            routeB_fixedWordPlaneDatumRead D g j β he (routeBItem5OrderedKeep owner)
              (routeBItem5OrderedKeep_strictMono owner) α u η B col p
        else 0 := by
  intro D Word neutral norm U
  letI : Finite {L : JetKernelOneStepColorDatum (r+1) // L.degree = d} :=
    routeB_latticeDatum_finite_degreeFibre d
  letI : Finite (RouteBFixedDegreeDatum d f) :=
    Finite.of_injective (fun a => (⟨a.val,a.property.1⟩ : {L // L.degree = d}))
      (fun _ _ h => Subtype.ext (congrArg (fun a : {L : JetKernelOneStepColorDatum (r+1) //
        L.degree = d} => a.val) h))
  letI : Fintype (RouteBFixedDegreeDatum d f) := Fintype.ofFinite _
  let row (owner : Fin m → Fin (r+1)) (a : Σ L : RouteBFixedDegreeDatum d f, Equiv.Perm (Fin L.val.external)) :=
    let e := finCongr a.1.property.2.1
    routeBConservedOwnerRead D (nativeStepRatio D g) j U a.1.val (α ∘ e) (u ∘ e) η col owner a.2
  have hSwap :
      (∑' a : RouteBFixedDegreeDatum d f,
        routeBConservedAllocatedRead D (nativeStepRatio D g) j U a.val
          (α ∘ finCongr a.property.2.1) (u ∘ finCongr a.property.2.1) η col) =
        ∑ owner : Fin m → Fin (r+1), ∑' b, row owner b := by
    change (∑' a : RouteBFixedDegreeDatum d f, ∑ owner : Fin m → Fin (r+1),
      ∑ ext : Equiv.Perm (Fin a.val.external), row owner ⟨a, ext⟩) = _
    exact sumOwners_swap row
  rw [hSwap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun owner _ => ?_
  exact routeB_conservedDegreeOwnerSum_eq D₀ g j hz d he owner α u η col B hκ

/-- The noncarry conserved value of the lattice field is the guarded plane
datum series at the same ordered tests, summed over all degree fibres. -/
theorem routeB_conservedDatumSeries_eq_plane
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {m f : ℕ} (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (B : SelectedPlaneWords)
    (hκ : ∑ l : Fin f ⊕ Fin m, Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l)) l = 0) :
    let D := physicalNativeShellChart D₀
    let U : SelectedPlaneWords := fun t k β c =>
      ∑ π : Equiv.Perm (Fin t), ((π.sign : ℂ) / (t.factorial : ℂ)) •
        (B t k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    (∑' k : RouteBContractedDegreeKey, ∑' b : RouteBFixedDegreeDatum k.2.val f,
      routeBConservedAllocatedRead D (nativeStepRatio D g) j U b.val
        (α ∘ finCongr b.property.2.1) (u ∘ finCongr b.property.2.1) η col) =
      ∑' k : RouteBContractedDegreeKey,
        ((((k.1+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) * (packet7C3SeedPhysicalFactor D f : ℂ)) *
        ∑ owner : Fin m → Fin (k.1+1), ∑ β : ∀ v, ReceiverLegs (k.2.val v+2),
          if ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ β v) then
            ∑' p : RouteBFixedWordPick f β,
              routeB_fixedWordPlaneDatumRead D g j β k.2.property (routeBItem5OrderedKeep owner)
                (routeBItem5OrderedKeep_strictMono owner) α u η B col p
          else 0 := by
  intro D U
  exact tsum_congr fun k => routeB_conservedDegreeDatumSum_eq D₀ g j hz k.2.val k.2.property α u η col B hκ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

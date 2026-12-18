-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedWordDatumSum
public import TiltedIsing.Impl.RG.RouteBReferenceWeightedGuardedWords
import TiltedIsing.Impl.RG.RouteBReferenceLatticeDegreeFibre

/-! # Summing the expanded lattice datum fibre at fixed arity and child degrees -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem fixedWordDatumRead_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m f : ℕ}
    {d src : Fin (r+1) → ℕ} (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) (keep : Fin m ≃ Σ v, Fin (src v))
    (L : JetKernelOneStepColorDatum (r+1)) (hd : L.degree = d) (hf : L.external = f)
    (out : Equiv.Perm (Fin L.external))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (h : ¬ ∀ v, (∀ l, L.color v (Fin.cast (congrArg (·+2) (congrFun hd v).symm) l) =
      !(legs v (π v l)).1.2) ∧ PlaneFlavourNeutral D (Prod.fst ∘ legs v)) :
    routeB_fixedWordLatticeDatumRead D g j legs π keep L hd hf out α u η U col = 0 := by
  subst d
  change (∑ τ, ∑ ω, routeB_latticeGuardedMatchingTerm D g j L legs π keep out
    ((α ∘ finCongr hf) ∘ out) ((u ∘ finCongr hf) ∘ out) η U col τ ω) = 0
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun ω _ => ?_
  exact routeB_latticeGuardedMatchingTerm_eq_zero_of_wordGuard D g j L legs π keep out _ _ η U col τ ω h

/-- The entire expanded signed datum sum at one arity-degree and ordered
owner fibre is the sum over its neutral plane words and sorted picks.
The discarded lattice words have zero signed rows by their actual guards. -/
theorem routeB_expandedDegreeDatumSum_eq
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r m f : ℕ} (d : Fin (r+1) → ℕ) (he : ∀ v, Even (d v+2))
    {src : Fin (r+1) → ℕ} (keep : Fin m ≃ Σ v, Fin (src v))
    (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (U : SelectedPlaneWords)
    (hκ : ∑ l : Fin f ⊕ Fin m, Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l)) l = 0) :
    let D := physicalNativeShellChart D₀
    let Word := ∀ v, ReceiverLegs (d v+2)
    let P := ∀ v, Equiv.Perm (Fin (d v+2))
    let I := Σ L : RouteBFixedDegreeDatum d f, Equiv.Perm (Fin L.val.external)
    let neutral (β : Word) := ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ β v)
    let c : ℂ := ∏ v, ((d v+2).factorial : ℂ)⁻¹
    let read (β : Word) (π : P) (a : I) :=
      routeB_fixedWordLatticeDatumRead D g j β π keep a.1.val a.1.property.1
        a.1.property.2.1 a.2 α u η U col
    (∑' a : I, ∑ π : P, c * ∑ β : Word, read β π a) =
      ∑ β : Word, if neutral β then
        ∑' p : RouteBFixedWordPick f β, routeB_fixedWordPlaneDatumRead D g j β he keep hkeep α u η U col p
      else 0 := by
  intro D Word P I neutral c read
  letI : Finite {L : JetKernelOneStepColorDatum (r+1) // L.degree = d} :=
    routeB_latticeDatum_finite_degreeFibre d
  letI : Finite (RouteBFixedDegreeDatum d f) :=
    Finite.of_injective (fun a => (⟨a.val,a.property.1⟩ : {L // L.degree = d}))
      (fun _ _ h => Subtype.ext (congrArg (fun a : {L : JetKernelOneStepColorDatum (r+1) //
        L.degree = d} => a.val) h))
  letI : Fintype I := Fintype.ofFinite I
  let coloured (β : Word) (π : P) : Set I := {a | ∀ v l,
    a.1.val.color v (Fin.cast (congrArg (·+2) (congrFun a.1.property.1 v).symm) l) = !(β v (π v l)).1.2}
  have hZero (β : Word) (π : P) (a : I) (h : ¬ (a ∈ coloured β π ∧ neutral β)) : read β π a = 0 := by
    apply fixedWordDatumRead_zero
    intro hv
    exact h ⟨fun v => (hv v).1, fun v => (hv v).2⟩
  have hEach (β : Word) :
      (∑ π : P, c * ∑' a : I, read β π a) =
        if neutral β then
          ∑' p : RouteBFixedWordPick f β, routeB_fixedWordPlaneDatumRead D g j β he keep hkeep α u η U col p
        else 0 := by
    by_cases hn : neutral β
    · rw [ite_eq_left hn]
      have hCut (π : P) :
          (∑' a : I, read β π a) =
          ∑' a : RouteBFixedWordDatum f β π,
            routeB_fixedWordLatticeDatumRead D g j β π keep a.val.1.val a.val.1.property.choose
              a.property.1 a.val.2 α u η U col := by
        let E : coloured β π ≃ RouteBFixedWordDatum f β π :=
          ⟨fun a => ⟨⟨⟨a.val.1.val,a.val.1.property.1,a.property⟩,a.val.2⟩,a.val.1.property.2⟩,
            fun a => ⟨⟨⟨a.val.1.val,a.val.1.property.choose,a.property⟩,a.val.2⟩,
              a.val.1.property.choose_spec⟩,
            fun a => by cases a with | mk a ha => cases a with | mk l p => rfl,
            fun a => by cases a with | mk a ha => cases a with | mk l p => rfl⟩
        rw [← E.tsum_eq]
        have hSupport : Function.support (read β π) ⊆ coloured β π := by
          intro a ha
          by_contra hc
          exact ha (hZero β π a (fun h => hc h.1))
        exact (tsum_subtype_eq_of_support_subset hSupport).symm
      simp_rw [hCut]
      exact routeB_fixedWordDatumSum_eq D₀ g j hz β he keep hkeep α u η col U hκ hn
    · rw [ite_eq_right hn]
      have hz' (π : P) (a : I) : read β π a = 0 := hZero β π a (fun h => hn h.2)
      simp only [hz', tsum_zero, mul_zero, Finset.sum_const_zero]
  have hTranspose :
      (∑' a : I, ∑ π : P, c * ∑ β : Word, read β π a) =
        ∑ β : Word, ∑ π : P, c * ∑' a : I, read β π a := by
    simp only [tsum_fintype, Finset.mul_sum]
    have hSwap (a : I) :
        (∑ π : P, ∑ β : Word, c * read β π a) =
          ∑ β : Word, ∑ π : P, c * read β π a := Finset.sum_comm
    have hSwap' (β : Word) :
        (∑ a : I, ∑ π : P, c * read β π a) =
          ∑ π : P, ∑ a : I, c * read β π a := Finset.sum_comm
    simp_rw [hSwap]
    rw [Finset.sum_comm]
    simp_rw [hSwap']
  rw [hTranspose]
  exact Finset.sum_congr rfl fun β _ => hEach β

/-- The actual Item 5 allocation sums in a fixed incoming degree fibre
agree with the signed plane word and pick sum for the same owner map. -/
theorem routeB_weightedDegreeDatumSum_eq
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
    let I := Σ L : RouteBFixedDegreeDatum d f, Equiv.Perm (Fin L.val.external)
    let n v := (item5AllocationSlots owner v).length
    let keep := routeBItem5OrderedKeep owner
    let neutral (β : Word) := ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ β v)
    let norm := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (packet7C3SeedPhysicalFactor D f : ℂ)
    let U : SelectedPlaneWords := fun t k β c =>
      ∑ π : Equiv.Perm (Fin t), ((π.sign : ℂ) / (t.factorial : ℂ)) •
        (B t k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    let row (a : I) : ℂ :=
      let L := a.1.val
      let ext := a.2
      let e := finCongr a.1.property.2.1
      let W := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (∏ v, ((n v).factorial : ℂ)) *
        (((L.external.factorial : ℂ)⁻¹ * (ext.sign : ℂ)) *
          (jetKernelOneStepDatumNormalization L.family * L.family.wickSign))
      W * ∑ τ : Equiv.Perm (Fin L.pairs),
        if hc : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤ then
          ∑ ω, routeBAllocatedPreparedLoop D (nativeStepRatio D g) j U L owner τ ω hc
            ((α ∘ e) ∘ ext) ((u ∘ e) ∘ ext) η col
        else 0
    (∑' a : I, row a) = norm * ∑ β : Word, if neutral β then
      ∑' p : RouteBFixedWordPick f β, routeB_fixedWordPlaneDatumRead D g j β he keep
        (routeBItem5OrderedKeep_strictMono owner) α u η B col p
      else 0 := by
  intro D Word I n keep neutral norm U row
  let c : ℂ := ∏ v, ((d v+2).factorial : ℂ)⁻¹
  let read (β : Word) (π : ∀ v, Equiv.Perm (Fin (d v+2))) (a : I) :=
    routeB_fixedWordLatticeDatumRead D g j β π keep a.1.val a.1.property.1
      a.1.property.2.1 a.2 α u η B col
  have hRow (a : I) : row a =
      norm * ∑ π : ∀ v, Equiv.Perm (Fin (d v+2)), c * ∑ β : Word, read β π a := by
    rcases a with ⟨⟨L, hd, hf, hSelf⟩, ext⟩
    subst d f
    have h := routeB_weightedAllocatedMatchingSum_eq_guardedWordSum D₀ g j
      (hz.trans_lt (by norm_num)) B L owner ext α u η col
    refine h.trans ?_
    simp only [← Finset.mul_sum]
    have hc : (((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) * c) *
        (packet7C3SeedPhysicalFactor D L.external : ℂ)) = norm * c := by
      dsimp only [norm]
      ac_rfl
    rw [hc, mul_assoc]
    rfl
  simp_rw [hRow]
  rw [tsum_mul_left]
  apply congrArg (norm * ·)
  exact routeB_expandedDegreeDatumSum_eq D₀ g j hz d he keep
    (routeBItem5OrderedKeep_strictMono owner) α u η col B hκ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

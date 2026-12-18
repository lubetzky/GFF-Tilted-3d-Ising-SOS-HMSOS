-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSortedCutMatchingSum
public import TiltedIsing.Impl.RG.RouteBReferenceFixedWordPick
import all TiltedIsing.Impl.RG.RouteBReferenceRetainedDatumWeight

/-! # The signed contracted datum sum at a fixed incoming word -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The actual noncarry lattice data at fixed incoming and exterior degrees. -/
abbrev RouteBFixedDegreeDatum {r : ℕ} (d : Fin (r+1) → ℕ) (f : ℕ) :=
  {L : JetKernelOneStepColorDatum (r+1) //
    L.degree = d ∧ L.external = f ∧ (r = 0 → 0 < L.pairs)}

/-- The same lattice data and exterior order with the fixed-word colour constraint. -/
abbrev RouteBFixedWordDatum {r : ℕ} {d : Fin (r+1) → ℕ} (f : ℕ)
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) :=
  {a : Σ L : {L : JetKernelOneStepColorDatum (r+1) // ∃ h : L.degree = d, ∀ v l,
    L.color v (Fin.cast (congrArg (· + 2) (congrFun h v).symm) l) = !(legs v (π v l)).1.2},
    Equiv.Perm (Fin L.val.external) //
    a.1.val.external = f ∧ (r = 0 → 0 < a.1.val.pairs)}

/-- Plane picks on one fixed child word, including the retained exterior order. -/
abbrev RouteBFixedWordPick {r : ℕ} {d : Fin (r+1) → ℕ} (f : ℕ)
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg) :=
  {a : Σ K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1),
    FiniteWindowRetainedPickFibre K // a.1.degree = f ∧ (r = 0 → 0 < a.1.pairs)}

/-- The plane read on the actual retained pick and ordered source allocation. -/
@[expose] noncomputable def routeB_fixedWordPlaneDatumRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {r m f : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v)) (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (a : RouteBFixedWordPick f legs) : ℂ :=
  let K := a.val.1
  let e := finCongr a.property.1
  let p := (finiteWindowRetainedPickFibreEquiv he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep).symm a.val.2
  let s := finiteWindowRetainedShape he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep p
  let κ : Slots K.degree m → Plane := Sum.elim
    (fun l => referenceWickCenterMomentum (jetLabelSign (α (e l)) • u (e l)))
    (fun l => referenceWickCenterMomentum (η l))
  ∑ σ : Equiv.Perm (Fin K.pairs), ∑ ω : Fin K.pairs → Fin 2,
    routeB_planeGuardedMatchingTerm D g j s U col κ (α ∘ e) σ ω

/-- Test the expanded lattice datum at the given exterior order. The field
degree equality only identifies the prescribed incoming word types. -/
@[expose] noncomputable def routeB_fixedWordLatticeDatumRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m f : ℕ}
    {d src : Fin (r+1) → ℕ} (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) (keep : Fin m ≃ Σ v, Fin (src v))
    (L : JetKernelOneStepColorDatum (r+1)) (hd : L.degree = d) (hf : L.external = f)
    (out : Equiv.Perm (Fin L.external))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) : ℂ :=
  let c (v : Fin (r+1)) := finCongr (congrArg (· + 2) (congrFun hd v))
  let e := finCongr hf
  ∑ τ, ∑ ω, routeB_latticeGuardedMatchingTerm D g j L
    (fun v => legs v ∘ c v) (fun v => (c v).symm.permCongr (π v)) keep out
    ((α ∘ e) ∘ out) ((u ∘ e) ∘ out) η U col τ ω

/-- On a fixed family of neutral words, the finite matching comparison for
each sorted pick assembles into the normalized sum over actual lattice data.
The exterior order, the ordered source allocation, and the one-vertex
self-contraction guard are part of the reindexing. -/
theorem routeB_fixedWordDatumSum_eq
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r m f : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v)) (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) (U : SelectedPlaneWords)
    (hκ : ∑ l : Fin f ⊕ Fin m, Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l)) l = 0)
    (hN : ∀ v, PlaneFlavourNeutral (physicalNativeShellChart D₀) (Prod.fst ∘ legs v)) :
    let D := physicalNativeShellChart D₀
    let Subset := NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1)
    let Pick := RouteBFixedWordPick f legs
    let Datum := RouteBFixedWordDatum f legs
    let plane := routeB_fixedWordPlaneDatumRead D g j legs he keep hkeep α u η U col
    (∑ π, (∏ v, ((d v+2).factorial : ℂ)⁻¹) * ∑' a : Datum π,
      routeB_fixedWordLatticeDatumRead D g j legs π keep a.val.1.val a.val.1.property.choose
        a.property.1 a.val.2 α u η U col) = ∑' a : Pick, plane a := by
  intro D Subset Pick Datum plane
  let κ₀ : Slots f m → Plane := Sum.elim
    (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
    (fun l => referenceWickCenterMomentum (η l))
  have hTransfer (K : Subset) (hf : K.degree = f) :
      ∑ l : Slots K.degree m, Sum.elim
        (fun l => referenceWickCenterMomentum (jetLabelSign (α (Fin.cast hf l)) • u (Fin.cast hf l)))
        (fun l => referenceWickCenterMomentum (η l)) l = 0 := by
    have h := Equiv.sum_comp (Equiv.sumCongr (finCongr hf) (Equiv.refl (Fin m))) κ₀
    refine Eq.trans ?_ (h.trans hκ)
    exact Finset.sum_congr rfl fun l _ => by cases l <;> rfl
  let k (π : ∀ v, Equiv.Perm (Fin (d v+2))) (K : Subset) (hf : K.degree = f) :=
    routeB_sortedCut_sum_matchings D₀ g j hz legs K π he keep hkeep (α ∘ finCongr hf)
      (u ∘ finCongr hf) η col U _ rfl (hTransfer K hf) hN
  let relabel (π : ∀ v, Equiv.Perm (Fin (d v+2))) (K : Subset) : Equiv.Perm (Fin K.degree) :=
    if hf : K.degree = f then (k π K hf).choose else 1
  let E (π : ∀ v, Equiv.Perm (Fin (d v+2))) : Pick ≃ Datum π :=
    routeBContractedDatumPickEquiv legs π he keep hkeep (relabel π)
  let read (π : ∀ v, Equiv.Perm (Fin (d v+2))) (a : Datum π) :=
    routeB_fixedWordLatticeDatumRead D g j legs π keep a.val.1.val a.val.1.property.choose
      a.property.1 a.val.2 α u η U col
  have hRead (π) (a : Pick) : read π (E π a) = plane a := by
    let K := a.val.1
    let L := planeLatticeDatum K π he
    let eL := finCongr (planeLatticeDatum_external K π he)
    let p := (finiteWindowRetainedPickFibreEquiv he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep).symm a.val.2
    let t := p⁻¹ * relabel π K
    change routeB_fixedWordLatticeDatumRead D g j legs π keep L _ _
      (eL.symm.permCongr t) α u η U col = plane a
    have ht : relabel π K = (k π K a.property.1).choose := dif_pos a.property.1
    have hp := (k π K a.property.1).choose_spec p
    rw [show t = p⁻¹ * (k π K a.property.1).choose from congrArg (p⁻¹ * ·) ht]
    refine Eq.trans ?_ hp.symm
    unfold routeB_fixedWordLatticeDatumRead
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro ω _
    rfl
  change (∑ π, (∏ v, ((d v+2).factorial : ℂ)⁻¹) * (∑' a, read π a)) = _
  have hFibre (π) : (∑' a, read π a) = ∑' a, plane ((E π).symm a) := by
    refine tsum_congr fun a => ?_
    simpa only [Equiv.apply_symm_apply] using hRead π ((E π).symm a)
  simp_rw [hFibre]
  exact routeB_retainedDatumPick_average legs he keep hkeep relabel plane

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

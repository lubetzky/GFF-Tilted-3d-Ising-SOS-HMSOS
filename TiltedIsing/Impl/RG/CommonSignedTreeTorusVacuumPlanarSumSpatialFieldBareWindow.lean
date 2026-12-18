-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBareOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowAllocation
import Mathlib.Tactic

/-! # The bare field order on the original fixed-image carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

private noncomputable def fieldWindowHistoryEquiv
    (T : RGTorusShape) (e : Fin 2 → CoefficientRgEdge) (k d : ℕ) (W : Finset HexVertex)
    (γ : Fin 1 → rgPeriodLattice T.basis) :
    (Σ owner : Fin 2 → Fin (k+1), Σ P : Fin (k+1) → vacuumPlanarWindowInputs W,
      {_h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d //
        (∀ i, torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e γ i) ∈ (P (owner i)).val.edges) ∧
          ∀ v, (P v).val.isRight → ∃ i, owner i = v}) ≃
    {x : Σ owner : Fin 2 → Fin (k+1),
      Σ p : VacuumPlanarTuple T e owner, PhysicalFieldBarePlanarHistory p.val.1 d //
        x.2.1.val.2 = γ ∧ Finset.univ.biUnion (fun v => (x.2.1.val.1 v).support) ⊆ W} := by
  classical
  refine Equiv.ofBijective (fun ⟨owner, P, h⟩ =>
    ⟨⟨owner, ⟨(Subtype.val ∘ P, γ), h.property⟩, h.val⟩, rfl, ?_⟩) ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
    exact ((mem_vacuumPlanarWindowInputs W (P v).val).mp (P v).property) hv
  · rintro ⟨owner,P,h⟩ ⟨owner',P',h'⟩ he
    have ho : owner = owner' := congrArg (fun i => i.val.1) he
    subst owner'
    have hp : P = P' := by
      funext v
      apply Subtype.ext
      exact congrArg (fun i => i.val.2.1.val.1 v) he
    subst P'
    have he' := Subtype.mk.inj he
    have he'' := eq_of_heq (Sigma.mk.inj he').2
    have hh := eq_of_heq (Sigma.mk.inj he'').2
    have hh' : h = h' := Subtype.ext hh
    subst h'
    rfl
  · rintro ⟨⟨owner, ⟨⟨P, γ'⟩, hP⟩, h⟩, hγ, hW⟩
    change γ' = γ at hγ
    subst γ'
    let P' (v : Fin (k+1)) : vacuumPlanarWindowInputs W :=
      ⟨P v, (mem_vacuumPlanarWindowInputs W _).mpr (fun x hx =>
        hW (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩))⟩
    exact ⟨⟨owner, P', h, hP⟩, rfl⟩

private theorem fieldWindow_sum_allocated_histories
    {O P : Type*} [Fintype O] [Fintype P] {H : P → Type*} [∀ p, Finite (H p)]
    (fits : O → P → Prop) (entry : ∀ o p, H p → ℂ)
    (row : (Σ o, Σ p, {h : H p // fits o p}) → ℂ)
    (hrow : ∀ o p (h : {h : H p // fits o p}), row ⟨o,p,h⟩ = entry o p h.val)
    (hzero : ∀ o p, ¬ fits o p → ∀ h, entry o p h = 0) :
    (∑' i, row i) = ∑ p, ∑ o, ∑' h, entry o p h := by
  classical
  letI fieldHistoryFintype (p : P) : Fintype (H p) := Fintype.ofFinite _
  rw [tsum_fintype, Fintype.sum_sigma, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  let f (h : {h : H p // fits o p}) := row ⟨o,p,h⟩
  calc
    _ = ∑' h, f h := (tsum_fintype f).symm
    _ = ∑' h : {h : H p // fits o p}, entry o p h.val := tsum_congr (hrow o p)
    _ = ∑' h, entry o p h := by
      by_cases hp : fits o p
      · let e : {h : H p // fits o p} ≃ H p :=
          ⟨Subtype.val, (fun h => ⟨h,hp⟩), (fun _ => rfl), (fun _ => rfl)⟩
        exact e.tsum_eq (entry o p)
      · simp only [hzero o p hp, tsum_zero]

/-- Each bare field order at a fixed site window and relative image sums
the original cutoff-one histories whose entire support lies in the window.
The reindexing keeps the emitted assignment and its order. -/
theorem physicalFieldBarePlanarWindow_order_twoReadout_eq_cutoffOne
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (e : Fin 2 → CoefficientRgEdge) (γ : Fin 1 → rgPeriodLattice T.basis)
    (W : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes)
    (hsite : ∀ x ∈ W, site (loc x) = torusFirstStepModeCoordinates x.1)
    (hwave : ∀ x ∈ W, emit (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
      physicalFieldBarePlanarRetainedWave G S O 1 x)
    (k : ℕ) (I : Finset (Fin (2*G.modes))) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumNativeLatticeRow S.family S.member O 1 (site a - site b)
    let marks := vacuumLiftedSourceEdge T e γ
    let amp := vacuumPlanarWindowAmplitude D β ξ w marks
    let Y t := ∑ P ∈ vacuumPlanarWindowInputs W, vacuumPlanarWindowInput loc (amp t) P
    let J := ExteriorAlgebra.map (LinearMap.id.prod emit)
    let order t := (monomialBasis G.modes).coord I (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (J (Y t))) (k+1))
    let v (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
    (2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 order 0 v =
      ∑' x : {x : Σ owner : Fin 2 → Fin (k+1),
        Σ p : VacuumPlanarTuple T e owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes //
          x.2.1.val.2 = γ ∧ Finset.univ.biUnion (fun v => (x.2.1.val.1 v).support) ⊆ W},
        physicalFieldBarePlanarCutoffRow D β ξ w G S O e x.val.1 x.val.2.1 x.val.2.2 1 I := by
  classical
  intro C marks amp Y J order v
  let PType := Fin (k+1) → vacuumPlanarWindowInputs W
  let Owner := Fin 2 → Fin (k+1)
  let tuple (P : PType) := Subtype.val ∘ P
  let fits (o : Owner) (P : PType) :=
    (∀ i, torusFirstStepSourceEdge (marks i) ∈ (P (o i)).val.edges) ∧
      ∀ j, (P j).val.isRight → ∃ i, o i = j
  let word (P : PType) := vacuumBarePlanarWords (tuple P)
  let label (P : PType) := firstTreeInputSlotLabel (word P)
  let H (P : PType) (h : PhysicalFieldBarePlanarHistory (tuple P) G.modes) :=
    torusFirstStepBBFCoordinateEntry (C.submatrix (loc ∘ label P) (loc ∘ label P))
      (firstTreeInputWordFamily (word P)) (fun l => !(label P l).2) id id
      ((fun x => emit (if x.2 then whiteVector (loc x) else blackVector (loc x))) ∘ label P) I h
  let c (o : Owner) (P : PType) := (2 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ *
    ∏ i, vacuumPlanarAllocatedAmplitude D β ξ w (P i).val (sourceAllocatedDirections o marks i)
  let E := fieldWindowHistoryEquiv T e k G.modes W γ
  let row (x : {x : Σ owner : Fin 2 → Fin (k+1),
      Σ p : VacuumPlanarTuple T e owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes //
        x.2.1.val.2 = γ ∧ Finset.univ.biUnion (fun v => (x.2.1.val.1 v).support) ⊆ W}) :=
    physicalFieldBarePlanarCutoffRow D β ξ w G S O e
    x.val.1 x.val.2.1 x.val.2.2 1 I
  have hrow (o : Owner) (P : PType) (h : PhysicalFieldBarePlanarHistory (tuple P) G.modes)
      (hp : fits o P) : row (E ⟨o,P,h,hp⟩) = c o P * H P h := by
    have hmem i : label P i ∈ W := by
      let slot := firstTreeInputSlotEnum (word P) i
      apply ((mem_vacuumPlanarWindowInputs W (P slot.1).val).mp (P slot.1).property)
      apply (vacuumPlanar_bareWords_mem_iff_support (tuple P) slot.1 (label P i)).mp
      exact List.get_mem _ _
    exact (vacuumPlanarWindow_fieldEntry_eq_cutoffOne D β ξ w G S O e o
      ⟨(tuple P,γ),hp⟩ h I loc site emit (fun i => hsite _ (hmem i))
      (fun i => hwave _ (hmem i))).symm
  have hzero (o : Owner) (P : PType) (hp : ¬ fits o P) : c o P = 0 := by
    have hz := vacuumPlanarWindow_allocatedProduct_eq_zero_of_incompatible D β ξ w (tuple P) o marks hp
    change (∏ i, vacuumPlanarAllocatedAmplitude D β ξ w (P i).val
      (sourceAllocatedDirections o marks i)) = 0 at hz
    unfold c
    rw [hz, mul_zero]
  let Hist (P : PType) := PhysicalFieldBarePlanarHistory (tuple P) G.modes
  haveI fieldWindowFinite (P : PType) : Finite (Hist P) :=
    inferInstanceAs (Finite (PhysicalFieldBarePlanarHistory (tuple P) G.modes))
  let entry (o : Owner) (P : PType) (h : Hist P) := c o P * H P h
  let pull (i : Σ o : Owner, Σ P : PType, {h : Hist P // fits o P}) := row (E i)
  have hsum :
      (∑' i, pull i) = ∑ P : PType, ∑ o : Owner, ∑' h, entry o P h :=
    fieldWindow_sum_allocated_histories fits entry pull
      (fun o P h => hrow o P h.val h.property)
      (fun o P hn h => by simp only [entry, hzero o P hn, zero_mul])
  have hOrder := vacuumPlanarWindow_fieldOrder_twoReadout_eq_allocatedHistories D β ξ w marks
    (k := k) C loc emit (vacuumPlanarWindowInputs W) I
  change (2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 order 0 v = ∑' x, row x
  rw [← E.tsum_eq row]
  change (2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 order 0 v = ∑' i, pull i
  rw [hsum]
  exact hOrder

end TiltedIsing.Impl.RG.Packet3


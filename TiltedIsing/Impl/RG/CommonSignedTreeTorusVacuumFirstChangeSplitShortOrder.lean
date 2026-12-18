-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularRows
import Mathlib.Tactic

/-! # Signed summation on a single common short lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

private theorem vacuumShortLiftChanges_hasSum_of_images
    {Γ V : Type*} [AddCommGroup Γ] [Fintype V] [LinearOrder V] {q ne : ℕ}
    (tree : Finset (ForestPair V)) (hS : tree ∈ wickSpanningTrees) (b w : Fin q → V)
    (hist : ContractionHistory q tree.toList.length)
    (sign : ℂ) (endpoint : Fin ne → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (image : Fin q → Fin q → Γ → ℂ)
    (ha : ∀ i j, Summable (fun γ => ‖image i j γ‖))
    (hi : ∀ i j, HasSum (image i j) (C i j)) (shift : V → Γ) :
    let row := vacuumShortLiftChanges tree b w hist sign endpoint C image shift
    let L : Matrix (Fin q) (Fin q) ℂ := fun i j => image i j (shift (b i) - shift (w j))
    Summable (fun c => ‖row c‖) ∧ HasSum row
      (outerBBFProduct tree b w hist sign endpoint C - outerBBFProduct tree b w hist sign endpoint L) := by
  intro row L
  let lines (X : Matrix (Fin q) (Fin q) ℂ) (l : Fin tree.toList.length) :=
    X (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l)
  let old := vacuumLiftedFirstChange tree b w hist sign endpoint endpoint (lines L) C image shift
  let A := sign * (∏ v, endpoint v)
  let Ires := outerResidualIntegral tree b w hist C
  let extra l := A * outerFirstChangedFactor (lines C) (lines L) l * Ires
  let J := Fin ne ⊕ Fin tree.toList.length ⊕
    ((Fin (q-tree.toList.length) × Fin (q-tree.toList.length)) × {γ : Γ // γ ≠ 0})
  let g (c : J) := match c with | .inr (.inl l) => extra l | _ => (0 : ℂ)
  have hrow (c : J) : row c = old c + g c := by
    rcases c with v | (l | z)
    · exact (add_zero _).symm
    · have hz : outerFirstChangedFactor (lines L) (lines L) l = 0 := by
        unfold outerFirstChangedFactor
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
      change extra l = A * outerFirstChangedFactor (lines L) (lines L) l * Ires + extra l
      rw [hz, mul_zero, zero_mul, zero_add]
    · exact (add_zero _).symm
  have hgn : Summable (fun c => ‖g c‖) := by
    apply Summable.sum _ Summable.of_finite
    apply Summable.sum _ Summable.of_finite
    change Summable (fun _ : (Fin (q-tree.toList.length) × Fin (q-tree.toList.length)) × {γ : Γ // γ ≠ 0} => ‖(0 : ℂ)‖)
    simp only [norm_zero]
    exact summable_zero
  have hgt : (∑' c, g c) = A * ((∏ l, lines C l) - ∏ l, lines L l) * Ires := by
    have hG : Summable (fun c : Fin tree.toList.length ⊕ _ => g (.inr c)) :=
      Summable.sum _ Summable.of_finite summable_zero
    rw [Summable.tsum_sum (f := g) Summable.of_finite hG,
      Summable.tsum_sum (f := fun c => g (.inr c)) Summable.of_finite summable_zero]
    change (∑' _ : Fin ne, (0 : ℂ)) + ((∑' l, extra l) + (∑' _ : _, (0 : ℂ))) = _
    rw [tsum_zero, tsum_zero, zero_add, add_zero, tsum_fintype]
    simp only [extra, ← Finset.sum_mul, ← Finset.mul_sum]
    have hprod := product_sub_product_first (lines C) (lines L)
    change _ = ∑ l, outerFirstChangedFactor (lines C) (lines L) l at hprod
    rw [← hprod]
  have H := vacuumLiftedFirstChange_hasSum_of_images tree hS b w hist sign endpoint endpoint
    (lines L) C image ha hi shift
  have hline (X : Matrix (Fin q) (Fin q) ℂ) :
      contractionCovarianceProduct X hist = ∏ l, lines X l :=
    torusFirstStep_contractionCovarianceProduct_eq_selectedLines X hist
  change Summable (fun c => ‖old c‖) ∧ HasSum old
    (A * contractionCovarianceProduct L hist * Ires - A * (∏ l, lines L l) *
      outerResidualIntegral tree b w hist L) at H
  have ho : Summable (fun c => ‖old c‖) ∧
      HasSum old (A * (∏ l, lines L l) * Ires - outerBBFProduct tree b w hist sign endpoint L) := by
    simpa only [outerBBFProduct, hline, A] using H
  have hmass := (ho.1.add hgn).of_nonneg_of_le (fun c => norm_nonneg (row c)) fun c => by
    rw [hrow c]
    exact norm_add_le (old c) (g c)
  refine ⟨hmass, ?_⟩
  have hsum := (ho.2.add (hgn.of_norm.hasSum_iff.mpr hgt)).congr_fun (fun c => hrow c)
  convert hsum using 1
  unfold outerBBFProduct A Ires
  rw [hline C]
  ring

/-- On the common short lift, first mark a selected line against its
principal image, then mark a residual entry. The result is the signed
difference of one full torus row and one bare plane row. The identity
on a fixed lift applies before imposing the short restriction. -/
theorem physicalVacuumRegularShortTree_hasSum_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (j : Fin 2)
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (a₀ : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a₀.Lifts hT) :
    let row := physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a₀ u
    Summable (fun c => ‖row c‖) ∧ HasSum row
      (physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a₀ -
        physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j a₀ u) := by
  intro row
  let owner := a₀.1
  let p := a₀.2.1
  let h := a₀.2.2
  let cutoff := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
  let Γ := rgPeriodLattice T.basis
  let i := a₀.outer
  let word := physicalTorusOuterWords i.1
  let slot := firstTreeInputSlotEnum word
  let slots := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let tree := i.2.2.1.val
  let hist := i.2.2.2.1.val
  let q := firstTreeRoleCount role .fastBlack
  let amp v (X : CoefficientRgFiniteSource E) := physicalTorusOuterAmplitude D β ξ hT cut G.twist
    (torusFirstStepProjectSources T E X) (p.val v)
  let alloc v := sourceDirectionalDerivative
    (sourceAllocatedDirections owner (fun l => Pi.single (e l) 1) v) (amp v) 0
  let R := vacuumRegularLiftReference D T hT e owner p
  let P := R.endpoint
  let hi := R.embedded
  let hproj := R.projects
  let hsize := R.small
  let a := R.source
  let hmark := R.incident
  let ha := R.aligned
  let x₀ := vacuumRegularReferenceSlot a₀ R
  obtain ⟨x,hx⟩ := physicalVacuumRegularPrincipal_eq_allocatedPlanar_of_reference
    (T := T) (y := G.twist) D β hβ ξ hξ hT cut hy₀ hy₁ hy₂ S O
    (E := E) (k := k) (m := m) i p.property.1 e owner P hi a ha hproj hsize hmark
  let u₀ : a₀.Lifts hT := (vacuumSourceLifts_equiv (Γ := Γ) tree i.2.2.1.property
    (f.blackVertex ∘ jetKernelOneStepHistoryBlackEmbedding hist) owner
    (fun l => ⟨(a l).1 - (e l).val.1,(ha l).2⟩)).symm 0
  have hx₀ := (physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
    i P hi hproj).choose_spec u₀.val.1
  have hxx : x = x₀ := by
    funext l
    let v := (slot l).1
    let d := u₀.val.1 v
    let color := decide ((slots l).2 = 0)
    have h1 : ((x l + d.val : HexCoord) : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (slots l).1 ∧
        (x l + d.val, color) ∈ ((lastModeUVTranslateInput d.val (P v)).support : Set HexVertex) :=
      (hx u₀).1 l
    have h2 : ((x₀ l + d.val : HexCoord) : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (slots l).1 ∧
        (x₀ l + d.val, color) ∈ ((lastModeUVTranslateInput d.val (P v)).support : Set HexVertex) :=
      hx₀.1 l
    have hq : quotientHex Γ (x l + d.val, color) =
        quotientHex Γ (x₀ l + d.val, color) := Prod.ext (h1.1.trans h2.1.symm) rfl
    have heq := lastModeUVTranslateInput_injOn T d (P v) (hi v) h1.2 h2.2 hq
    exact add_right_cancel (congrArg Prod.fst heq)
  subst x
  let x := x₀
  let C := cutoff.submatrix (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
  let I (a b : Fin q) (γ : Γ) :=
    physicalVacuumNativeSiteImage S O j (x (bs a)) (x (ws b)) (torusFirstStep_periodModeEquiv T γ)
  have hxq (l : Fin (Fintype.card (FirstTreeInputSlot word))) :
      (x l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (slots l).1 := by
    have hh := (hx₀.1 l).1
    change ((x l + (u₀.val.1 (slot l).1).val : HexCoord) : HexCoord ⧸ Γ) = _ at hh
    have he : ((x l + (u₀.val.1 (slot l).1).val : HexCoord) : HexCoord ⧸ Γ) =
        (x l : HexCoord ⧸ Γ) := QuotientAddGroup.eq_iff_sub_mem.mpr (by
          change x l + (u₀.val.1 (slot l).1).val - x l ∈ Γ
          simp)
    exact he.symm.trans hh
  have hcov (a b : Fin q) : Summable (fun γ => ‖I a b γ‖) ∧ HasSum (I a b) (C a b) := by
    have H := himage (x (bs a)) (x (ws b)) (slots (bs a)).1 (slots (ws b)).1
      (hxq (bs a)) (hxq (ws b))
    exact vacuumSiteImage_pullbackPeriod S O j (x (bs a)) (x (ws b))
      (cutoff (slots (bs a)).1 (slots (ws b)).1) H.1 H.2
  let sign := physicalVacuumOrderSign (m+1) i
  let Eₗ := vacuumRegularPlanarTupleFibreEquiv D T hT e owner p P hi hproj hsize a hmark ha
  let principal (u : a₀.Lifts hT) := outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc
    (fun b w => I b w (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w)))
  have he (u : a₀.Lifts hT) : principal u = physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j a₀ u := by
    let pos (l : Fin (Fintype.card (FirstTreeInputSlot word))) :=
      x l + (u.val.1 (slot l).1).val
    have hE := vacuumRegularPlanarTupleFibreEquiv_apply D T hT e owner p P hi hproj hsize a hmark ha u
    have hPos := (hx u).1
    have hE₁ := congrArg Prod.fst hE
    have hE₂ := congrArg Prod.snd hE
    have hEval := physicalVacuumPlanarCutoffRow_eq_of_positions D β ξ hT cut S O e owner p h (Eₗ u) j pos
    have hh := hEval (fun l => ⟨(hPos l).1, by
      change _ ∈ (((Eₗ u).val.val.val.1 (slot l).1).support : Set HexVertex)
      rw [hE₁]
      exact (hPos l).2⟩)
    unfold physicalVacuumRegularPlaneTreeRow
    change principal u = physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h (Eₗ u) j
    rw [hh]
    dsimp only
    change principal u = outerBBFProduct tree f.blackVertex f.whiteVertex hist sign
      (fun v => vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights ((Eₗ u).val.val.val.1 v)
        (sourceAllocatedDirections owner
          (vacuumLiftedSourceEdge T (Subtype.val ∘ e) (Eₗ u).val.val.val.2) v))
        (fun b w => physicalVacuumNativeLatticeRow S.family S.member O j
          (torusFirstStepModeCoordinates (pos (bs b)) - torusFirstStepModeCoordinates (pos (ws w))))
    rw [hE₁,hE₂]
    exact (hx u).2 j sign
  have ht : physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a₀ =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc C :=
    physicalVacuumAllocatedCutoffRow_eq_outerBBFProduct D β ξ hT cut G.twist cutoff e i owner
  have H := vacuumShortLiftChanges_hasSum_of_images tree i.2.2.1.property
    f.blackVertex f.whiteVertex hist sign alloc C I
    (fun b w => (hcov b w).1) (fun b w => (hcov b w).2) u.val.1
  rw [ht, ← he u]
  exact H

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumSlotGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarPrincipal
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import Mathlib.Tactic

/-! # Identification of the principal signed vacuum row on its complete lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

private theorem inputSourceEdges_eq_liftOrbits
    (T : RGTorusShape) {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hp : p.map id Subtype.val = P.project T hi) :
    torusFirstTreesInputSourceEdges p = P.edges.image (rgPlanarEdgeOrbit T) := by
  have hleft : ((p.map id Subtype.val).elim id torusFirstTreesFreeSourcePattern).val =
      torusFirstTreesInputSourceEdges p := by cases p <;> rfl
  have hright : ((P.project T hi).elim id torusFirstTreesFreeSourcePattern).val =
      P.edges.image (rgPlanarEdgeOrbit T) := by cases P <;> rfl
  rw [← hleft, hp, hright]

private theorem liftedSourceEdge_same_orbit (T : RGTorusShape)
    (e : CoefficientRgEdge) (d : rgPeriodLattice T.basis) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e.1+d.val,e.2)) =
      rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) := by
  have h := lozengeNeighbor_translate d.val (blackVertex e.1) e.2
  have h' : rgTranslatePlanarEdge d.val (torusFirstStepSourceEdge e) =
      torusFirstStepSourceEdge (e.1+d.val,e.2) := Prod.ext rfl h.symm
  rw [← h', torusFirstStep_periodTranslate_edgeOrbit T d _ rfl]

private theorem allocatedDirections_map {k m : ℕ} {X Y : Type*}
    (owner : Fin m → Fin k) (a : Fin m → X) (f : X → Y) (v : Fin k) :
    (sourceAllocatedDirections owner a v).map f = sourceAllocatedDirections owner (f ∘ a) v := by
  unfold sourceAllocatedDirections
  rw [List.map_filterMap]
  conv_rhs => rw [show (List.ofFn fun j => (owner j,(f ∘ a) j)) =
    (List.ofFn fun j => (owner j,a j)).map (fun z => (z.1,f z.2)) by rw [List.map_ofFn]; rfl,
    List.filterMap_map]
  apply List.filterMap_congr
  intro e _
  by_cases he : e.1 = v <;> simp [he]

/-- The principal contraction agrees with the planar contraction on any
complete regular reference lift. The reference incidence and projection
conditions suffice even when an allocated endpoint coefficient vanishes. -/
theorem physicalVacuumRegularPrincipal_eq_allocatedPlanar_of_reference
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) {y : Fin 3 → ℂ}
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ}
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0)
    (hreg : VacuumRegularInputs D i.1)
    (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (a : Fin (m+1) → CoefficientRgEdge)
    (ha : ∀ l, (a l).2 = (e l).val.2 ∧ (a l).1 - (e l).val.1 ∈ rgPeriodLattice T.basis)
    (hp : ∀ v, (i.1 v).map id Subtype.val = (P v).project T (hi v))
    (hsmall : ∀ v p, P v = .inl p →
      (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hm₀ : ∀ l, torusFirstStepSourceEdge (a l) ∈ (P (owner l)).edges) :
    let Γ := rgPeriodLattice T.basis
    let amp v (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (i.1 v)
    let dir (j : Fin (m+1)) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    let allocated v := sourceDirectionalDerivative (sourceAllocatedDirections owner dir v) (amp v) 0
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let history := i.2.2.2.1.val
    let q := firstTreeRoleCount role .fastBlack
    ∃ x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord,
    ∀ (u : VacuumSourceLifts Γ owner (fun l => ⟨(a l).1 - (e l).val.1,(ha l).2⟩)),
      let d := u.val.1
      let P' v := lastModeUVTranslateInput (d v).val (P v)
      let x' l := x l + (d (slot l).1).val
      let mark (l : Fin (m+1)) : CoefficientRgEdge :=
        ((e l).val.1 + (Fin.cons (α := fun _ => Γ) 0 u.val.2 l).val,(e l).val.2)
      let plan v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P' v)
        (sourceAllocatedDirections owner mark v)
      (∀ l, (x' l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x' l,decide ((label l).2 = 0)) ∈ ((P' (slot l).1).support : Set HexVertex)) ∧
      ∀ j : Fin 2, ∀ sign : ℂ,
        let C₀ : Matrix (Fin q) (Fin q) ℂ := fun b w =>
          physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w))
            (torusFirstStep_periodModeEquiv T (d (f.blackVertex b) - d (f.whiteVertex w)))
        let R := torusFirstStepModeCoordinates
        let C : Matrix (Fin q) (Fin q) ℂ := fun b w =>
          physicalVacuumNativeLatticeRow S.family S.member O j (R (x' (bs b)) - R (x' (ws w)))
        outerBBFProduct tree f.blackVertex f.whiteVertex history sign allocated C₀ =
          outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan C := by
  intro Γ amp dir allocated word slot label role f bs ws tree history q
  obtain ⟨x,hx⟩ := physicalVacuumHistory_exists_translatableSlotLift y i P hi hp
  refine ⟨x,?_⟩
  intro u d P' x' mark plan
  have hLift := hx d
  refine ⟨hLift.1,?_⟩
  intro j sign C₀ R C
  have hi' (v : Fin (k+1)) := lastModeUVTranslateInput_injOn T (d v) (P v) (hi v)
  have hproj (v : Fin (k+1)) :
      (i.1 v).map id Subtype.val = (P' v).project T (hi' v) :=
    (hp v).trans (lastModeUVTranslateInput_project T (d v) (P v) (hi v)).symm
  have hc (v : Fin (k+1)) (p : RGPlanarPattern) (h : P' v = .inl p) :
      Set.InjOn (QuotientAddGroup.mk' Γ)
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset p) : Set HexCoord) := by
    have hs : (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) := by
      change lastModeUVTranslateInput (d v).val (P v) = .inl p at h
      cases he : P v with
      | inr a =>
        rw [he] at h
        exact (Sum.inr_ne_inl h).elim
      | inl Q =>
        rw [he] at h
        have hq : firstBulkTranslatePattern (d v).val Q = p := Sum.inl.inj h
        rw [← hq, torusFirstStep_translatePattern_size]
        exact hsmall v Q he
    exact (torusFirstStep_regularPlanar_supportInjective D T hT p hs).1
  have hsize (v : Fin (k+1)) (hv : (P' v).isLeft) :
      (rgTorusPatternSize (torusFirstTreesInputPattern (i.1 v)) : ℝ) < D.cstar * (T.scale : ℝ) := by
    cases hq : i.1 v with
    | inl Q =>
      exact (hreg v Q hq).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    | inr Q =>
      have ht := congrArg Sum.isLeft (hproj v)
      rw [hq] at ht
      have he (p : TorusFirstTreesPlanarInput)
          (hpi : Set.InjOn (quotientHex Γ) (p.support : Set HexVertex)) :
          (p.project T hpi).isLeft = p.isLeft := by cases p <;> rfl
      rw [he, hv] at ht
      exact (Bool.false_ne_true ht).elim
  have hm (l : Fin (m+1)) : torusFirstStepSourceEdge (mark l) ∈ (P' (owner l)).edges :=
    (vacuumTranslatedInput_incidence_iff T (P (owner l)) (hi (owner l))
      (e l).val (a l) (hm₀ l) (ha l) (d (owner l)) _).mpr (u.property l)
  let A (l : Fin (m+1)) := (e l,mark l)
  let vs v := sourceAllocatedDirections owner A v
  have hv (v : Fin (k+1)) (w : E × CoefficientRgEdge) (hw : w ∈ vs v) :
      rgPlanarEdgeOrbit T (torusFirstStepSourceEdge w.1.val) ∈ torusFirstTreesInputSourceEdges (i.1 v) ↔
        torusFirstStepSourceEdge w.2 ∈ (P' v).edges := by
    unfold vs sourceAllocatedDirections at hw
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hw
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hp
    by_cases h : owner l = v
    · simp only [h, ite_true, Option.some.injEq] at he
      subst w
      have hLift : torusFirstStepSourceEdge (mark l) ∈ (P' v).edges := h ▸ hm l
      have hOrbit := Finset.mem_image_of_mem (rgPlanarEdgeOrbit T) hLift
      rw [← inputSourceEdges_eq_liftOrbits T (i.1 v) (P' v) (hi' v) (hproj v),
        liftedSourceEdge_same_orbit T (e l).val (Fin.cons (α := fun _ => Γ) 0 u.val.2 l)] at hOrbit
      exact iff_of_true hOrbit hLift
    · simp [h] at he
  let gauge (l : Fin (Fintype.card (FirstTreeInputSlot word))) :=
    if (label l).2 = 0 then torusFirstTreesBlackSiteGauge y (x' l)
    else torusFirstTreesWhiteSiteGauge y (x' l)
  have hg := outerOccurrenceGauge_prod_eq_roleBlocks role i.2.1.property gauge
  have hb (l : Fin q) : (label (bs l)).2 ≠ 0 := by
    have h := firstTreeRoleBlackSlot_role role i.2.1.property l
    intro hz
    by_cases hs : bs l ∈ i.2.1.val <;> simp [role,bs,firstTreeChoiceRole,hz,hs] at h
  have hw (l : Fin q) : (label (ws l)).2 = 0 := by
    have h := firstTreeRoleWhiteSlot_role role i.2.1.property l
    by_contra hz
    by_cases hs : ws l ∈ i.2.1.val <;> simp [role,ws,firstTreeChoiceRole,hz,hs] at h
  have hempty : IsEmpty (Fin (firstTreeRoleCount role .external)) :=
    ⟨fun a => Fin.elim0 (i.2.2.2.2 a)⟩
  let _ : IsEmpty (Fin (firstTreeRoleCount role .external)) := hempty
  have hGauge : (∏ v, ∏ a ∈ (P' v).edges, torusFirstTreesBlackSiteGauge y a.1.1 *
      torusFirstTreesWhiteSiteGauge y a.2.1) =
      (∏ l, torusFirstTreesWhiteSiteGauge y (x' (bs l))) *
        ∏ l, torusFirstTreesBlackSiteGauge y (x' (ws l)) := by
    rw [← hLift.2, hg]
    change ((∏ l, gauge (bs l)) * ∏ l, gauge (ws l)) *
      (∏ l, gauge (firstTreeRoleExternalSlot role i.2.1.property l)) = _
    simp only [gauge, hb, hw, ite_true, ite_false, Finset.prod_of_isEmpty, mul_one]
  let C₁ : Matrix (Fin q) (Fin q) ℂ :=
    fun b w => physicalVacuumNativeSiteImage S O j (x' (bs b)) (x' (ws w)) 0
  have he : C₀ = C₁ := by
    funext b w
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs b)) (x (ws w))
      (d (f.blackVertex b)) (d (f.whiteVertex w))
  let toDir (p : E × CoefficientRgEdge) : CoefficientRgFiniteSource E := Pi.single p.1 1
  let A' (v : Fin (k+1)) := sourceDirectionalDerivative ((vs v).map toDir) (amp v) 0
  let plan' (v : Fin (k+1)) := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P' v)
    ((vs v).map Prod.snd)
  have h : outerBBFProduct tree f.blackVertex f.whiteVertex history sign A' C₁ =
      outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan' C :=
    physicalVacuumAllocatedPrincipal_eq_planar_of_incidence D β hβ ξ hξ hT cut hy₀ hy₁ hy₂
      S O j P' i.1 hi' hc hproj hsize vs hv tree f.blackVertex f.whiteVertex history sign
      (x' ∘ bs) (x' ∘ ws) hGauge
  have hA : A' = allocated := by
    funext v
    unfold A' allocated
    rw [show (vs v).map toDir = sourceAllocatedDirections owner dir v from
      allocatedDirections_map owner A toDir v]
  have hPlan : plan' = plan := by
    funext v
    unfold plan' plan
    rw [show (vs v).map Prod.snd = sourceAllocatedDirections owner mark v from
      allocatedDirections_map owner A Prod.snd v]
  rw [he, ← hA, ← hPlan]
  exact h

/-- On every regular allocated lift of an original physical history,
the principal covariance entries yield the ordinary planar BBF row in
the unphased gauge. The original order, the labelled source allocation,
the tree and the interpolation cofactor are kept at both absorbed covariances. -/
theorem physicalVacuumRegularPrincipal_eq_allocatedPlanar
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) {y : Fin 3 → ℂ}
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ}
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0)
    (hreg : VacuumRegularInputs D i.1)
    (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1)) :
    let Γ := rgPeriodLattice T.basis
    let amp v (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (i.1 v)
    let dir (j : Fin (m+1)) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    let allocated v := sourceDirectionalDerivative (sourceAllocatedDirections owner dir v) (amp v) 0
    (∏ v, allocated v) ≠ 0 →
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let history := i.2.2.2.1.val
    let q := firstTreeRoleCount role .fastBlack
    ∃ (P : Fin (k+1) → TorusFirstTreesPlanarInput)
      (hi : ∀ v, Set.InjOn (quotientHex Γ) ((P v).support : Set HexVertex))
      (a : Fin (m+1) → CoefficientRgEdge)
      (ha : ∀ l, (a l).2 = (e l).val.2 ∧ (a l).1 - (e l).val.1 ∈ Γ)
      (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
      (∀ v, (i.1 v).map id Subtype.val = (P v).project T (hi v)) ∧
      (∀ v p, P v = .inl p →
        (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) ∧
      (∀ l, torusFirstStepSourceEdge (a l) ∈ (P (owner l)).edges) ∧
      ∀ (u : VacuumSourceLifts Γ owner (fun l => ⟨(a l).1 - (e l).val.1,(ha l).2⟩)),
        let d := u.val.1
        let P' v := lastModeUVTranslateInput (d v).val (P v)
        let x' l := x l + (d (slot l).1).val
        let mark (l : Fin (m+1)) : CoefficientRgEdge :=
          ((e l).val.1 + (Fin.cons (α := fun _ => Γ) 0 u.val.2 l).val,(e l).val.2)
        let plan v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P' v)
          (sourceAllocatedDirections owner mark v)
        (∀ l, (x' l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (label l).1 ∧
          (x' l,decide ((label l).2 = 0)) ∈ ((P' (slot l).1).support : Set HexVertex)) ∧
        ∀ j : Fin 2, ∀ sign : ℂ,
          let C₀ : Matrix (Fin q) (Fin q) ℂ := fun b w =>
            physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w))
              (torusFirstStep_periodModeEquiv T (d (f.blackVertex b) - d (f.whiteVertex w)))
          let R := torusFirstStepModeCoordinates
          let C : Matrix (Fin q) (Fin q) ℂ := fun b w =>
            physicalVacuumNativeLatticeRow S.family S.member O j (R (x' (bs b)) - R (x' (ws w)))
          outerBBFProduct tree f.blackVertex f.whiteVertex history sign allocated C₀ =
            outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan C := by
  intro Γ amp dir allocated hn word slot label role f bs ws tree history q
  obtain ⟨P,hi,hp,hsmall,_,a,ha⟩ :=
    physicalVacuumRegularAllocation_exists_reference D β ξ hT cut y i.1 hreg e owner hn
  obtain ⟨x,hx⟩ := physicalVacuumRegularPrincipal_eq_allocatedPlanar_of_reference
    D β hβ ξ hξ hT cut hy₀ hy₁ hy₂ S O i hreg e owner P hi a
    (fun l => (ha l).2) hp hsmall (fun l => (ha l).1)
  exact ⟨P,hi,a,fun l => (ha l).2,x,hp,hsmall,fun l => (ha l).1,hx⟩

end TiltedIsing.Impl.RG.Packet3


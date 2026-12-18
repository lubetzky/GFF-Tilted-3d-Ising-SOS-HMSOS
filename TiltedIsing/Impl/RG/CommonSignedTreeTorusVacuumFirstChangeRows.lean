-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarIdentification
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularRows
import Mathlib.Tactic

/-! # Named winding changes on the physical vacuum contraction carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer
open scoped Classical

/-- Geometric reference data for a regular allocated torus tuple. The
covariance, cutoff label, source amplitude and twist are absent from
the choice of reference. -/
structure VacuumRegularLiftReference
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) (p : VacuumRegularTorusAllocatedTuple D T e owner) where
  endpoint : Fin (k+1) → TorusFirstTreesPlanarInput
  embedded : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((endpoint v).support : Set HexVertex)
  projects : ∀ v, (p.val v).map id Subtype.val = (endpoint v).project T (embedded v)
  small : ∀ v Q, endpoint v = .inl Q →
    (rgPlanarPatternSize Q : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)
  source : Fin (m+1) → CoefficientRgEdge
  incident : ∀ l, torusFirstStepSourceEdge (source l) ∈ (endpoint (owner l)).edges
  aligned : ∀ l, (source l).2 = (e l).val.2 ∧ (source l).1 - (e l).val.1 ∈ rgPeriodLattice T.basis

/-- Fix reference endpoints and source incidences using the regular
geometric lifting theorem. Both absorbed cutoffs use this reference. -/
@[expose] noncomputable def vacuumRegularLiftReference
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) (p : VacuumRegularTorusAllocatedTuple D T e owner) :
    VacuumRegularLiftReference D T e owner p :=
  Classical.choice (by
    obtain ⟨P, hi, hp, hs, a, ha, halign⟩ := vacuumRegularTorusTuple_exists_reference D T hT e owner p
    exact ⟨⟨P, hi, hp, hs, a, ha, halign⟩⟩)

/-- The original outer history of a regular allocated vacuum index. -/
abbrev VacuumRegularAllocatedHistory.outer
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) :
    PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0 :=
  ⟨a.2.1.val, a.2.2⟩

/-- The relative lifts of the source incidences and all endpoints on the
fixed reference. -/
abbrev VacuumRegularAllocatedHistory.Lifts
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) :=
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  VacuumSourceLifts (rgPeriodLattice T.basis) a.1
    (fun l => ⟨(R.source l).1 - (e l).val.1, (R.aligned l).2⟩)

/-- Endpoint, selected line, or ordered residual entry and its nonzero
image, in the orders used by the grouped-cofactor formula. -/
abbrev VacuumRegularAllocatedHistory.Change
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let t := i.2.2.1.val.toList.length
  let R := Fin (firstTreeRoleCount role .fastBlack - t)
  Fin (k+1) ⊕ Fin t ⊕ ((R × R) × {γ : rgPeriodLattice T.basis // γ ≠ 0})

/-- Each row retains the connected order, allocation and compatible
history. The regular branch carries the full relative lift at one of
the two absorbed cutoffs. The exceptional and omitted branches retain
the unique first large endpoint of the corresponding history.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
inductive PhysicalVacuumFirstChangeIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) where
  | regular (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
      (u : a.Lifts hT) (change : a.Change)
  | exceptional
      (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0)
      (owner : Fin (m+1) → Fin (k+1)) (incident : VacuumTorusAllocationIncident e owner i.1)
      (endpoint : VacuumFirstExceptionalEndpoint D i.1) (change : PhysicalVacuumCovarianceChange i)
  | omitted (owner : Fin (m+1) → Fin (k+1))
      (row : VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner)

/-- The reference position of each slot is unique by embeddedness. A
trivial character suffices to compute its position and the underlying
geometric occupancy. -/
@[expose] noncomputable def vacuumRegularReferenceSlot
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (R : VacuumRegularLiftReference D T e a.1 a.2.1) :
    Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1))) → HexCoord :=
  (physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
    a.outer R.endpoint R.embedded R.projects).choose

/-- The regular branch at one absorbed cutoff, with its sign supplied
by the enclosing cutoff comparison. -/
@[expose] noncomputable def physicalVacuumRegularFirstChange
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) (change : a.Change) : ℂ :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let tree := i.2.2.1.val
  let hist := i.2.2.2.1.val
  let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
  let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
    (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
  let image b w (γ : rgPeriodLattice T.basis) :=
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
  let line l :=
    let b := jetKernelOneStepHistoryBlackEmbedding hist l
    let w := jetKernelOneStepHistoryWhiteEmbedding hist l
    image b w (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w))
  let alloc v := sourceDirectionalDerivative
    (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) (i.1 v)) 0
  vacuumLiftedFirstChange tree f.blackVertex f.whiteVertex hist
    (physicalVacuumOrderSign (m+1) i) alloc alloc line C image u.val.1 change

/-- The signed coefficient from a single first change. The regular
branch groups the cofactor of the marked entry. The exceptional branch
uses the original signed covariance change, and the omitted plane
branch enters with the opposite cutoff difference. Each contraction
already includes the connected-order and source factorials. -/
@[expose] noncomputable def physicalVacuumFirstChangeRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E) :
    PhysicalVacuumFirstChangeIndex D hT e k → ℂ
  | .regular j a u change =>
    (if j = 1 then 1 else -1) * physicalVacuumRegularFirstChange D β ξ hT G cut S O r e j a u change
  | .exceptional i owner _ _ change =>
    physicalVacuumAllocatedChange D β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites) e i owner change
  | .omitted owner row =>
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
      owner row.1 row.2.1 0 -
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
      owner row.1 row.2.1 1

/-- The named rows on one regular fibre sum to the allocated torus
contraction minus the independent sum of bare planar contractions.
The source allocation, reference lift and changed entry are fixed by
the index. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_regularFibre_hasSum_of_periodization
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
    (a₀ : VacuumRegularAllocatedHistory D T (k := k+1) e) :
    let owner := a₀.1
    let p := a₀.2.1
    let h := a₀.2.2
    let cutoff := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let U := a₀.Lifts hT
    let row (v : U × a₀.Change) := physicalVacuumRegularFirstChange D β ξ hT G cut S O r e j a₀ v.1 v.2
    let pl := fun u => physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j
    Summable (fun v => ‖row v‖) ∧ Summable (fun u => ‖pl u‖) ∧
      HasSum row (physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist cutoff e a₀.outer owner -
        ∑' u, pl u) := by
  intro owner p h cutoff U row pl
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
  let u₀ : U := (vacuumSourceLifts_equiv (Γ := Γ) tree i.2.2.1.property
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
  have hc : ContractionHistoryCompatible tree.toList f.blackVertex f.whiteVertex hist := by
    have hh : hist ∈ compatibleContractionHistories tree.toList f.blackVertex f.whiteVertex :=
      i.2.2.2.1.property
    unfold compatibleContractionHistories at hh
    exact (Finset.mem_filter.mp hh).2
  let sign := physicalVacuumOrderSign (m+1) i
  let Eₗ := vacuumRegularPlanarTupleFibreEquiv D T hT e owner p P hi hproj hsize a hmark ha
  let principal (u : U) := outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc
    (fun b w => I b w (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w)))
  have he (u : U) : principal u = pl (Eₗ u) := by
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
    unfold pl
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
  have H := vacuumLiftedResidualChanges_hasSum_of_images tree i.2.2.1.property
    f.blackVertex f.whiteVertex hist hc owner (fun l => ⟨(a l).1 - (e l).val.1,(ha l).2⟩)
    sign alloc C I (fun a b => (hcov a b).1) (fun a b => (hcov a b).2)
  change Summable (fun v => ‖row v‖) ∧ Summable (fun u => ‖principal u‖) ∧
    HasSum row (outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc C -
      ∑' u, principal u) at H
  have hP : Summable (fun u : U => ‖pl (Eₗ u)‖) :=
    H.2.1.congr (fun u => congrArg norm (he u))
  have hps : (∑' u, principal u) = ∑' u, pl u :=
    (tsum_congr he).trans (Eₗ.tsum_eq pl)
  have ht : physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist cutoff e i owner =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc C :=
    physicalVacuumAllocatedCutoffRow_eq_outerBBFProduct D β ξ hT cut G.twist cutoff e i owner
  refine ⟨H.1,Eₗ.summable_iff.mp hP,?_⟩
  rw [ht, ← hps]
  exact H.2.2

end TiltedIsing.Impl.RG.Packet3


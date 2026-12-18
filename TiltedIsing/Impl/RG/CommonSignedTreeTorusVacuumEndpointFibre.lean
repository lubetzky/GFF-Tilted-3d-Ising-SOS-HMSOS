-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumSourceIncidence
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
public import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import Mathlib.Tactic

/-! # Complete planar endpoint fibres of the regular vacuum histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

private theorem translatedInput_edges (d : HexCoord) (p : TorusFirstTreesPlanarInput) :
    (lastModeUVTranslateInput d p).edges = p.edges.image (rgTranslatePlanarEdge d) := by
  cases p with
  | inl P => exact firstBulkTranslatePattern_edges d P
  | inr e => exact (Finset.image_singleton _ _).symm

private theorem translate_sourceEdge (d : HexCoord) (e : CoefficientRgEdge) :
    rgTranslatePlanarEdge d (torusFirstStepSourceEdge e) =
      torusFirstStepSourceEdge (e.1 + d,e.2) := by
  have he : lozengeNeighbor (blackVertex e.1) e.2 = (torusFirstStepSourceEdge e).2 := rfl
  have h := lozengeNeighbor_translate d (blackVertex e.1) e.2
  rw [he] at h
  exact Prod.ext rfl h.symm

/-- A black-first free edge has exactly one period translate at any other lift of its orbit. -/
theorem vacuumFreeEdge_existsUnique_periodTranslate (T : RGTorusShape)
    (e f : TorusFirstTreesPlanarSourceEdge) (he : rgPlanarEdgeOrbit T e.val = rgPlanarEdgeOrbit T f.val) :
    ∃! d : rgPeriodLattice T.basis, rgTranslatePlanarEdge d.val e.val = f.val := by
  have hend := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T f.property.1 e.property.1
    f.property.2 e.property.2 he.symm
  let d : rgPeriodLattice T.basis := ⟨f.val.1.1 - e.val.1.1,
    ((quotientHex_eq_iff _ _ _).mp hend.1).1⟩
  have hb : translateHex d.val e.val.1 = f.val.1 :=
    Prod.ext (by change e.val.1.1 + (f.val.1.1 - e.val.1.1) = f.val.1.1; abel)
      (e.property.2.trans f.property.2.symm)
  have ho : edgeOrientation e.val.1 e.val.2 = edgeOrientation f.val.1 f.val.2 := congrArg Prod.snd he
  have h := lozengeNeighbor_translate d.val e.val.1 (edgeOrientation e.val.1 e.val.2)
  rw [lozengeNeighbor_edgeOrientation e.property.1, hb, ho,
    lozengeNeighbor_edgeOrientation f.property.1] at h
  have hd : rgTranslatePlanarEdge d.val e.val = f.val := Prod.ext hb h.symm
  exact ⟨d,hd,fun z hz => Subtype.ext (add_left_cancel
    (congrArg (fun a : HexVertex × HexVertex => a.1.1) (hz.trans hd.symm)))⟩

/-- The fibre of a regular endpoint contains its complete period translates.
An interaction and a free source on the same edge remain distinct. -/
@[expose] noncomputable def vacuumEndpointFibreEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hsmall : ∀ p, P = .inl p →
      (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    rgPeriodLattice T.basis ≃
      {Q : TorusFirstTreesPlanarInput // ∃ hQ, Q.project T hQ = P.project T hi} := by
  let f (d : rgPeriodLattice T.basis) :
      {Q : TorusFirstTreesPlanarInput // ∃ hQ, Q.project T hQ = P.project T hi} :=
    ⟨lastModeUVTranslateInput d.val P, ⟨lastModeUVTranslateInput_injOn T d P hi,
      lastModeUVTranslateInput_project T d P hi⟩⟩
  apply Equiv.ofBijective f
  have h (Q : TorusFirstTreesPlanarInput)
      (hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (Q.support : Set HexVertex))
      (hq : Q.project T hj = P.project T hi) :
      ∃! d : rgPeriodLattice T.basis, lastModeUVTranslateInput d.val P = Q := by
    cases P with
    | inl p =>
      cases Q with
      | inl q =>
        let p' := torusFirstTrees_projectPlanarPattern T p hi
        have hp : torusFirstStepPlanarPatternProjection T p = some p' :=
          (torusFirstStepPlanarPatternProjection_eq_some_iff T p p').mpr ⟨hi,rfl⟩
        have hq' : torusFirstStepPlanarPatternProjection T q = some p' :=
          (torusFirstStepPlanarPatternProjection_eq_some_iff T q p').mpr ⟨hj,Sum.inl.inj hq⟩
        let g := torusFirstStepPeriodLiftEquiv D T hT p (hsmall p rfl) p' hp
        let d := g.symm ⟨q,hq'⟩
        have hd : firstBulkTranslatePattern d.val p = q :=
          congrArg Subtype.val (g.apply_symm_apply ⟨q,hq'⟩)
        refine ⟨d, congrArg Sum.inl hd, fun d' hd' => g.injective (Subtype.ext ?_)⟩
        exact (Sum.inl.inj hd').trans hd.symm
      | inr q => exact (Sum.inr_ne_inl hq).elim
    | inr p =>
      cases Q with
      | inl q => exact (Sum.inl_ne_inr hq).elim
      | inr q =>
        obtain ⟨d,hd,huniq⟩ := vacuumFreeEdge_existsUnique_periodTranslate T p q (Sum.inr.inj hq).symm
        exact ⟨d,congrArg Sum.inr (Subtype.ext hd),
          fun d' hd' => huniq d' (congrArg Subtype.val (Sum.inr.inj hd'))⟩
  constructor
  · intro a b hab
    obtain ⟨d,_,huniq⟩ := h (f b).val (f b).property.choose (f b).property.choose_spec
    exact (huniq a (congrArg Subtype.val hab)).trans (huniq b rfl).symm
  · intro Q
    obtain ⟨d,hd,_⟩ := h Q.val Q.property.choose Q.property.choose_spec
    exact ⟨d,Subtype.ext hd⟩

/-- A vacuum endpoint lift acts on the entire physical input. -/
theorem vacuumEndpointFibreEquiv_apply
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hsmall : ∀ p, P = .inl p →
      (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (d : rgPeriodLattice T.basis) :
    (vacuumEndpointFibreEquiv D T hT P hi hsmall d).val = lastModeUVTranslateInput d.val P := rfl

/-- The translated endpoint contains the translated source exactly when
its reference edge carried that label with the specified period offset. -/
theorem vacuumTranslatedInput_incidence_iff
    (T : RGTorusShape) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (e a : CoefficientRgEdge) (ha : torusFirstStepSourceEdge a ∈ P.edges)
    (h : a.2 = e.2 ∧ a.1 - e.1 ∈ rgPeriodLattice T.basis)
    (d γ : rgPeriodLattice T.basis) :
    torusFirstStepSourceEdge (e.1 + γ.val,e.2) ∈ (lastModeUVTranslateInput d.val P).edges ↔
      γ - d = ⟨a.1 - e.1,h.2⟩ := by
  let Γ := rgPeriodLattice T.basis
  let c : CoefficientRgEdge := (e.1 + γ.val,e.2)
  let b : CoefficientRgEdge := (c.1 - d.val,c.2)
  have hbc : rgTranslatePlanarEdge d.val (torusFirstStepSourceEdge b) =
      torusFirstStepSourceEdge c := by
    rw [translate_sourceEdge]
    simp [b]
  have hd : Function.Injective (rgTranslatePlanarEdge d.val) := by
    intro x y hh
    simp only [rgTranslatePlanarEdge, translateHex, Prod.mk.injEq] at hh
    exact Prod.ext (Prod.ext (add_right_cancel hh.1.1) hh.1.2)
      (Prod.ext (add_right_cancel hh.2.1) hh.2.2)
  have hb : torusFirstStepSourceEdge c ∈ (lastModeUVTranslateInput d.val P).edges ↔
      torusFirstStepSourceEdge b ∈ P.edges := by
    rw [translatedInput_edges, ← hbc]
    constructor
    · intro hm
      obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp hm
      exact hd hx' ▸ hx
    · exact Finset.mem_image_of_mem _
  change torusFirstStepSourceEdge c ∈ (lastModeUVTranslateInput d.val P).edges ↔ _
  rw [hb]
  have hperiod : b.1 - e.1 ∈ Γ := by
    change e.1 + γ.val - d.val - e.1 ∈ Γ
    rw [show e.1 + γ.val - d.val - e.1 = γ.val - d.val by abel]
    exact Γ.sub_mem γ.property d.property
  constructor
  · intro hmem
    have hmark (_ : Fin (0+1)) : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) ∈
        P.edges.image (rgPlanarEdgeOrbit T) := by
      have hq : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a) =
          rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) := by
        rw [show a = (e.1 + (a.1 - e.1), e.2) from Prod.ext (by abel_nf) h.1]
        rw [← translate_sourceEdge]
        exact torusFirstStep_periodTranslate_edgeOrbit T ⟨a.1-e.1,h.2⟩ _ rfl
      exact hq ▸ Finset.mem_image_of_mem _ ha
    obtain ⟨f,_,huniq⟩ := vacuumSourceIncidence_exists_unique_of_embedded T
      (fun _ : Fin (0+1) => P) (fun _ => hi) (fun _ : Fin (0+1) => e) (fun _ => 0) hmark
    have hba : b = a := congrFun ((huniq (fun _ => b) (fun _ => ⟨hmem,rfl,hperiod⟩)).trans
      (huniq (fun _ => a) (fun _ => ⟨ha,h.1,h.2⟩)).symm) 0
    apply Subtype.ext
    change γ.val - d.val = a.1 - e.1
    rw [← hba]
    dsimp [b,c]
    abel
  · intro he
    have he' := congrArg Subtype.val he
    change γ.val - d.val = a.1 - e.1 at he'
    have hba : b = a := Prod.ext (by
      calc
        b.1 = e.1 + (γ.val - d.val) := by dsimp [b,c]; abel
        _ = a.1 := by rw [he']; abel)
      h.1.symm
    simpa only [hba] using ha

/-- Reindex the regular planar tuples with actual ordered source incidences
by complete endpoint shifts and relative source images. The first source is
pinned on the plane. The interaction/free tags and the order of both inputs
and sources remain fixed. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def vacuumAllocatedPlanarFibreEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) {r m : ℕ}
    (P : Fin (r+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hsmall : ∀ v p, P v = .inl p →
      (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (e a : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (ha : ∀ j, torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges)
    (hs : ∀ j, (a j).2 = (e j).2 ∧ (a j).1 - (e j).1 ∈ rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    let offset (j : Fin (m+1)) : Γ := ⟨(a j).1 - (e j).1,(hs j).2⟩
    let Fibre (v : Fin (r+1)) :=
      {Q : TorusFirstTreesPlanarInput // ∃ hQ, Q.project T hQ = (P v).project T (hi v)}
    VacuumSourceLifts Γ owner offset ≃
      {u : ((v : Fin (r+1)) → Fibre v) × (Fin m → Γ) //
        ∀ j, torusFirstStepSourceEdge
          ((e j).1 + (Fin.cons (α := fun _ => Γ) 0 u.2 j).val,(e j).2) ∈
          (u.1 (owner j)).val.edges} := by
  intro Γ offset Fibre
  let F := (Equiv.piCongrRight (fun v =>
    vacuumEndpointFibreEquiv D T hT (P v) (hi v) (hsmall v))).prodCongr
      (Equiv.refl (Fin m → Γ))
  apply F.subtypeEquiv
  intro u
  have he (j : Fin (m+1)) :
      torusFirstStepSourceEdge
        ((e j).1 + (Fin.cons (α := fun _ => Γ) 0 (F u).2 j).val,(e j).2) ∈
        ((F u).1 (owner j)).val.edges ↔
      Fin.cons (α := fun _ => Γ) 0 u.2 j - u.1 (owner j) = offset j :=
    vacuumTranslatedInput_incidence_iff T (P (owner j)) (hi (owner j))
      (e j) (a j) (ha j) (hs j) (u.1 (owner j)) (Fin.cons (α := fun _ => Γ) 0 u.2 j)
  exact ⟨fun h j => (he j).mpr (h j),fun h j => (he j).mp (h j)⟩

/-- The tree images enumerate the entire allocated regular planar fibre. -/
@[expose] noncomputable def vacuumSelectedLinesFibreEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) {r m : ℕ}
    (P : Fin (r+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hsmall : ∀ v p, P v = .inl p →
      (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (e a : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (ha : ∀ j, torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges)
    (hs : ∀ j, (a j).2 = (e j).2 ∧ (a j).1 - (e j).1 ∈ rgPeriodLattice T.basis)
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (left : Fin S.toList.length → Fin (r+1)) :
    let Γ := rgPeriodLattice T.basis
    let Fibre (v : Fin (r+1)) :=
      {Q : TorusFirstTreesPlanarInput // ∃ hQ, Q.project T hQ = (P v).project T (hi v)}
    (Fin S.toList.length → Γ) ≃
      {u : ((v : Fin (r+1)) → Fibre v) × (Fin m → Γ) //
        ∀ j, torusFirstStepSourceEdge
          ((e j).1 + (Fin.cons (α := fun _ => Γ) 0 u.2 j).val,(e j).2) ∈
          (u.1 (owner j)).val.edges} :=
  (vacuumSourceLifts_equiv S hS left owner
      (fun j => ⟨(a j).1 - (e j).1,(hs j).2⟩)).symm.trans
    (vacuumAllocatedPlanarFibreEquiv D T hT P hi hsmall e a owner ha hs)

end TiltedIsing.Impl.RG.Packet3


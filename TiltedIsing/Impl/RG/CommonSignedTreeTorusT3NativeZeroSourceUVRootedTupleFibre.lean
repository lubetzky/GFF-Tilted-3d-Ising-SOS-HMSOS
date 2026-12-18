-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTupleFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootPin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrders
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # The embedded rooted tuple carrier of the native UV vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

noncomputable section

/-- Reindex the embedded ordinary tuples rooted at the given planar cell
by the regular torus tuples rooted at its projection and the independent
period shifts with one pinned endpoint. The planar and torus footprint
cardinalities agree on the resulting carrier. -/
theorem physicalT3_nativeUVRootedTupleEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (k : ℕ) (x : HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let Torus := PhysicalT3NativeUVRegularTorusTuple F T k
    let Planar := PhysicalT3NativeUVRegularPlanarTuple F T k
    let torusCells (p : Torus) := witnessFirstStepVacuumCells (T := T)
      ⟨k, fun v => Sum.inl (p.val v)⟩
    let planarCells (p : Planar) := physicalT3NativeUVPlanarCells (fun v => .inl (p.val v))
    let Rooted := {p : Torus // q x ∈ torusCells p}
    ∃ (ref : Torus → Fin (k+1) → RGPlanarPattern)
      (pin : Rooted → Fin (k+1)) (period : Rooted → Γ),
      (∀ p v, torusFirstStepPlanarPatternProjection T (ref p v) = some (p.val v)) ∧
      (∀ p v, Set.InjOn q (torusFirstTreesLiftChart
        (rgPlanarPatternSupportFinset (ref p v)) : Set HexCoord)) ∧
      ∃ e : (Σ p : Rooted,
          {u : Fin (k+1) → Γ // u (pin p) = period p ∧
            Set.InjOn q (physicalT3NativeUVPlanarCells
              (fun v => .inl (firstBulkTranslatePattern (u v).val (ref p.val v))) : Set HexCoord)}) ≃
          {p : Planar // x ∈ planarCells p ∧ Set.InjOn q (planarCells p : Set HexCoord)},
        ∀ a, (∀ v, (e a).val.val v =
          firstBulkTranslatePattern (a.2.val v).val (ref a.1.val v)) ∧
          (planarCells (e a).val).card = (torusCells a.1.val).card := by
  intro Γ q Torus Planar torusCells planarCells Rooted
  have hRef (p : Torus) := physicalT3_nativeUVRegularTuple_reference F hT p
  choose ref hi hproj hsize hchart using hRef
  have hp (p : Torus) (v : Fin (k+1)) :
      torusFirstStepPlanarPatternProjection T (ref p v) = some (p.val v) :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mpr ⟨hi p v, hproj p v⟩
  obtain ⟨E, hE⟩ := physicalT3_nativeUVRegularTupleEquiv_of_references F hT k ref hp
  let shifted (p : Torus) (u : Fin (k+1) → Γ) :=
    physicalT3NativeUVPlanarCells (fun v => .inl (firstBulkTranslatePattern (u v).val (ref p v)))
  have hCells (p : Torus) (u : Fin (k+1) → Γ) : planarCells (E (p,u)) = shifted p u := by
    unfold planarCells shifted
    exact congrArg physicalT3NativeUVPlanarCells (funext fun v => congrArg Sum.inl (hE (p,u) v))
  have hBase (p : Torus) :
      torusFirstStepCanonicalTupleProject T ⟨k, fun v => (ref p v,false)⟩ (hi p) =
        ⟨k, fun v => Sum.inl (p.val v)⟩ :=
    congrArg (Sigma.mk k) (funext fun v => congrArg Sum.inl (hproj p v))
  have hPin (p : Rooted) :
      ∃ (pin : Fin (k+1)) (period : Γ), ∀ u : Fin (k+1) → Γ,
        Set.InjOn q (shifted p.val u : Set HexCoord) →
        (x ∈ shifted p.val u ↔ u pin = period) ∧ (shifted p.val u).card = (torusCells p.val).card := by
    have hx := p.property
    change q x ∈ witnessFirstStepVacuumCells (T := T) ⟨k, fun v => Sum.inl (p.val.val v)⟩ at hx
    rw [← hBase p.val] at hx
    obtain ⟨pin, period, h⟩ := physicalT3_nativeUVRootPin_and_weight_of_project T
      (fun v => (ref p.val v,false)) x (hi p.val) (hchart p.val) hx
    refine ⟨pin, period, fun u hu => ?_⟩
    have he := h u hu
    rw [hBase p.val] at he
    exact he
  choose pin period hpin using hPin
  refine ⟨ref, pin, period, hp, hchart, ?_⟩
  let A := Σ p : Rooted, {u : Fin (k+1) → Γ // u (pin p) = period p ∧
    Set.InjOn q (shifted p.val u : Set HexCoord)}
  let B := {p : Planar // x ∈ planarCells p ∧ Set.InjOn q (planarCells p : Set HexCoord)}
  let f (a : A) : B :=
    ⟨E (a.1.val, a.2.val), by
      rw [hCells a.1.val a.2.val]
      exact ⟨(hpin a.1 a.2.val a.2.property.2).1.mpr a.2.property.1, a.2.property.2⟩⟩
  have hInj : Function.Injective f := by
    rintro ⟨p,u⟩ ⟨p',u'⟩ he
    have he' : (p.val,u.val) = (p'.val,u'.val) := E.injective (congrArg Subtype.val he)
    have hp' : p = p' := Subtype.ext (congrArg Prod.fst he')
    subst p'
    exact congrArg (Sigma.mk p) (Subtype.ext (congrArg Prod.snd he'))
  have hSurj : Function.Surjective f := by
    intro b
    obtain ⟨⟨p,u⟩, heq⟩ := E.surjective b.val
    have hcb : planarCells b.val = shifted p u := heq ▸ hCells p u
    have hEmbed : Set.InjOn q (shifted p u : Set HexCoord) := hcb ▸ b.property.2
    have hx : x ∈ shifted p u := hcb ▸ b.property.1
    let hshift v := lastModeUVTranslateInput_injOn T (u v) (.inl (ref p v)) (hi p v)
    have hTranslated :
        torusFirstStepCanonicalTupleProject T
          ⟨k, fun v => firstBulkInputTranslation (u v).val (ref p v,false)⟩ hshift =
          ⟨k, fun v => Sum.inl (p.val v)⟩ := by
      apply congrArg (Sigma.mk k)
      funext v
      have h := lastModeUVTranslateInput_project T (u v) (.inl (ref p v)) (hi p v)
      exact congrArg Sum.inl ((Sum.inl.inj h).trans (hproj p v))
    have hProjected : torusCells p = (shifted p u).image q := by
      have h := witnessFirstStepVacuumCells_project T
        ⟨k, fun v => firstBulkInputTranslation (u v).val (ref p v,false)⟩ hshift
      rw [hTranslated] at h
      exact h
    let hr : Rooted := ⟨p, hProjected ▸ Finset.mem_image_of_mem q hx⟩
    exact ⟨⟨hr, ⟨u, (hpin hr u hEmbed).1.mp hx, hEmbed⟩⟩, Subtype.ext heq⟩
  refine ⟨Equiv.ofBijective f ⟨hInj, hSurj⟩, fun a => ⟨hE _,
    (congrArg Finset.card (hCells a.1.val a.2.val)).trans (hpin a.1 a.2.val a.2.property.2).2⟩⟩

end

end TiltedIsing.Impl.RG.Packet3

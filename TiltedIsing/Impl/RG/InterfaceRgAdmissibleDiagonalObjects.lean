-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalMarkFibres
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalInteraction

/-! # Weights of eligible objects in aligned reference windows -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical

noncomputable section

/-- Only marks can require components. -/
def interfaceGasObjectRequires {Face : Type} (G : GasData Face) (o : G.Obj) (B : G.Comp) : Prop :=
  match o with
  | Sum.inl _ => False
  | Sum.inr m => B ∈ G.req m.1 m.2

/-- Transport the eligible objects of the actual gas with one fixed shift.
Compatibility and required incidences are preserved, and the multiplicity
weights agree on every valid supported configuration. -/
theorem interfaceRgActualReference_eligibleObjectsEquiv_of_alignment :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface N)
            (sosPhysicalImageReference_monotone N)).matching.descend →
        InterfaceRgWitnessScaleOrSmall β n Θ₁ Θ₂ →
        ∀ (K : ℤ),
        sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
          sosSmallLocality_faceWindow (interfaceReferenceSurface N) P →
        let G := interfaceMarkedGasData U hn M β t
        let H := interfaceMarkedGasData U hn N β t
        let src := interfaceGasEligibleObj U hn M β t (interfaceRgPatternFaces M P)
        let dst := interfaceGasEligibleObj U hn N β t (interfaceRgPatternFaces N P)
        let shift := fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
          ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)
        ∃ ec : InterfaceRgComponentsIn U β M P ≃ InterfaceRgComponentsIn U β N P,
          ∃ em : InterfaceGasEligibleMark U hn M β (interfaceRgPatternFaces M P) ≃
            InterfaceGasEligibleMark U hn N β (interfaceRgPatternFaces N P),
          let e := ec.sumCongr em
          (∀ B C : InterfaceRgComponentsIn U β M P, G.compat B.1 C.1 ↔ H.compat (ec B).1 (ec C).1) ∧
          (∀ a, H.foot (dst (e a)) = (G.foot (src a)).image shift) ∧
          (∀ a (B : InterfaceRgComponentsIn U β M P),
            interfaceGasObjectRequires G (src a) B.1 ↔
              interfaceGasObjectRequires H (dst (e a)) (ec B).1) ∧
          (∀ Bc c' a,
            interfaceGasObjSize U hn M β Bc (src a) + c' * interfaceGasObjMark U hn M β (src a) =
              interfaceGasObjSize U hn N β Bc (dst (e a)) + c' * interfaceGasObjMark U hn N β (dst (e a))) ∧
          ∀ g : G.Config, G.Valid g → G.pattern g ⊆ interfaceRgPatternFaces M P →
            ∀ a, src a ∈ g.support → ∀ l,
              G.objWeight (src a) l = H.objWeight (dst (e a)) l := by
  obtain ⟨β₁, hβ₁⟩ := interfaceRgActualReference_eligibleMarksEquiv_of_alignment
  obtain ⟨β₂, hβ₂⟩ := interfaceRgActualReference_interactionWeight_of_alignment
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys K hK G H src dst shift
  obtain ⟨ec, em, hc, hlab, hfoot, hRef, hInt⟩ :=
    hβ₁ U β ((le_max_left _ _).trans hβ) hn M N t P hM hN hsys K hK
  have hi : Function.Injective shift := by
    intro a b h
    have hbase := congrArg (fun q : InterfaceFaceOf n Θ₁ Θ₂ => q.1.1) h
    have hnormal := congrArg (fun q : InterfaceFaceOf n Θ₁ Θ₂ => q.1.2) h
    have hside := congrArg (fun q : InterfaceFaceOf n Θ₁ Θ₂ => q.2) h
    exact Prod.ext (Prod.ext (add_right_cancel hbase) hnormal) hside
  refine ⟨ec, em, ?_, ?_, ?_, ?_, ?_⟩
  · intro B C
    change Disjoint (interfaceExpandedComponentPattern M B.1.1) (interfaceExpandedComponentPattern M C.1.1) ↔
      Disjoint (interfaceExpandedComponentPattern N (ec B).1.1) (interfaceExpandedComponentPattern N (ec C).1.1)
    rw [(hc B).2.1, (hc C).2.1]
    exact (Finset.disjoint_image hi).symm
  · intro a
    cases a with
    | inl B => exact (hc B).2.2.2
    | inr m => exact hfoot m
  · intro a B
    rcases a with B' | ⟨x, p | v⟩
    · change False ↔ False
      rfl
    · obtain ⟨q, hq, _⟩ := hRef x p
      change B.1 ∈ (∅ : Finset (InterfaceGasComp M)) ↔ interfaceGasObjectRequires H
        (interfaceGasEligibleMarkObj U hn N β t (em ⟨x, Sum.inl p⟩)) (ec B).1
      unfold interfaceGasEligibleMarkObj
      rw [hq]
      change B.1 ∈ (∅ : Finset (InterfaceGasComp M)) ↔ (ec B).1 ∈ (∅ : Finset (InterfaceGasComp N))
      simp only [Finset.notMem_empty]
    · obtain ⟨w, hw, hmem⟩ := hInt x v B
      change B.1 ∈ v.1.1 ↔ interfaceGasObjectRequires H
        (interfaceGasEligibleMarkObj U hn N β t (em ⟨x, Sum.inr v⟩)) (ec B).1
      unfold interfaceGasEligibleMarkObj
      rw [hw]
      exact hmem.symm
  · intro Bc c' a
    cases a with
    | inl B =>
      have hcard : (interfaceExpandedComponentPattern N (ec B).1.1).card =
          (interfaceExpandedComponentPattern M B.1.1).card := by
        rw [(hc B).2.1, Finset.card_image_of_injective _ hi]
      simp only [src, dst, Equiv.sumCongr_apply, Sum.map_inl, interfaceGasEligibleObj, Sum.elim_inl, interfaceGasObjSize,
        interfaceGasObjMark, hcard, (hc B).2.2.1]
    | inr m =>
      have hm := (interfaceMarkedGas_shiftLabelEquiv_weights U hn M N (K,K,K) t m.1.1).1
      simp only [src, dst, Equiv.sumCongr_apply, Sum.map_inr, interfaceGasEligibleObj, Sum.elim_inr,
        interfaceGasEligibleMarkObj, interfaceGasObjSize, interfaceGasObjMark, hlab, hm]
  · intro g hg hgP a ha l
    rcases a with B | ⟨x, p | v⟩
    · change Real.exp (-t * interfaceExpandedComponentExcess M B.1.1) ^ l =
        Real.exp (-t * interfaceExpandedComponentExcess N (ec B).1.1) ^ l
      rw [(hc B).2.2.1]
    · obtain ⟨q, hq, hw⟩ := hRef x p
      change G.objWeight (Sum.inr ⟨x.1, Sum.inl p⟩) l =
        H.objWeight (interfaceGasEligibleMarkObj U hn N β t (em ⟨x, Sum.inl p⟩)) l
      unfold interfaceGasEligibleMarkObj
      rw [hq]
      exact hw l
    · let a : InterfaceGasEligibleMark U hn M β (interfaceRgPatternFaces M P) := ⟨x, Sum.inr v⟩
      let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x.1
      obtain ⟨f, w, _, hw, hmatch, _, hweight⟩ :=
        hβ₂ U β ((le_max_right _ _).trans hβ) hn M N t P hM hN hsys K hK g hg hgP x.1 v.1 ha
      have hlabel : (em a).1.1 = y := hlab a
      obtain ⟨B₀, hB₀⟩ := v.1.2.1
      obtain ⟨w', hw', _⟩ := hInt x v ⟨B₀, v.2 B₀ hB₀⟩
      have hInc (B : InterfaceRgComponentsIn U β M P) : (ec B).1 ∈ w'.1.1 ↔ B.1 ∈ v.1.1 := by
        obtain ⟨w'', hw'', hmem⟩ := hInt x v B
        have he : w'' = w' := Sum.inr.inj (hw''.symm.trans hw')
        simpa only [he] using hmem
      have hsets : w'.1.1 = w.1 := by
        ext C
        rw [hw]
        constructor
        · intro hC
          let C' : InterfaceRgComponentsIn U β N P := ⟨C, w'.2 C hC⟩
          let B := ec.symm C'
          have he : (ec B).1 = C := congrArg Subtype.val (ec.apply_symm_apply C')
          have hB := (hInc B).mp (he ▸ hC)
          have hf := (hmatch B.1 hB).right_unique (hc B).1
          exact Finset.mem_image.mpr ⟨B.1, hB, hf.trans he⟩
        · intro hC
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
          let B' : InterfaceRgComponentsIn U β M P := ⟨B, v.2 B hB⟩
          have hf := (hmatch B hB).right_unique (hc B').1
          exact hf ▸ (hInc B').mpr hB
      change G.objWeight (Sum.inr ⟨x.1, Sum.inr v.1⟩) l =
        H.objWeight (interfaceGasEligibleMarkObj U hn N β t (em a)) l
      unfold interfaceGasEligibleMarkObj
      rw [hw']
      change G.objWeight (Sum.inr ⟨x.1, Sum.inr v.1⟩) l =
        (contactActivity U.family t (interfacePhysicalContactWorld U hn N.1) (em a).1.1 *
          (interfaceCompMobius U hn N (em a).1.1 w'.1.1 : ℝ)) ^ l / (l.factorial : ℝ)
      rw [hsets, hlabel]
      exact hweight l

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedLength

/-! # Independently omitted histories and internal tuples on the plane -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped Classical

/-- Extend the internal cutoff of a correction datum while keeping each
occurrence permutation, BBF history and fast child. -/
@[expose] def UVPlaneDatumAddress.includeInternal
    {F G : PhysicalT3PlaneShellCutoff} {s : ℕ} {d : JetKernelOneStepColorDatum (s+1)}
    {H : Type*} (h : F.internal d.pairs ⊆ G.internal d.pairs) :
    UVPlaneDatumAddress F d H ↪ UVPlaneDatumAddress G d H :=
  let e : ↥(F.internal d.pairs) ↪ ↥(G.internal d.pairs) :=
    ⟨fun x => ⟨x.val, h x.property⟩, fun _ _ hxy =>
      Subtype.ext (congrArg (fun y : ↥(G.internal d.pairs) => y.val) hxy)⟩
  ((Function.Embedding.refl _).prodMap ((Function.Embedding.refl _).prodMap
    (e.prodMap (Function.Embedding.refl _)))).prodMap (Function.Embedding.refl _)

@[simp] theorem UVPlaneDatumAddress.weight_includeInternal
    {F G : PhysicalT3PlaneShellCutoff} {s : ℕ} {d : JetKernelOneStepColorDatum (s+1)}
    {H : Type*} (h : F.internal d.pairs ⊆ G.internal d.pairs)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (row : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (out : Fin 4 → JetLeg × Pt) (a : UVPlaneDatumAddress F d H) :
    (UVPlaneDatumAddress.includeInternal (F := F) (G := G) (d := d) h a).weight g row out =
      a.weight g row out := by
  unfold UVPlaneDatumAddress.weight
  split_ifs <;> rfl

/-- A cut on the correction data and the internal tuples of the original
nested plane addresses. Carry rows pass both cuts. -/
@[expose] def UVPlaneQuartetNestedAddress.inWindow
    {G : PhysicalT3PlaneShellCutoff} {H : Type*} (F : PhysicalT3PlaneShellCutoff) :
    UVPlaneQuartetNestedAddress G H → Prop
  | .inl _ => True
  | .inr (.inl ⟨d, a⟩) =>
    d.val ∈ F.self ∧ a.1.2.2.1.val ∈ F.internal d.val.datum.pairs
  | .inr (.inr ⟨d, a⟩) =>
    d.val ∈ F.branch ∧ a.1.2.2.1.val ∈ F.internal d.val.2.pairs

/-- The independent datum/history and internal tuple cuts select a
subtype of the original nested rows, with the same choice of each child. -/
noncomputable def uvPlaneQuartetNestedWindowEquiv
    {F G : PhysicalT3PlaneShellCutoff} {H : Type*}
    (hself : F.self ⊆ G.self) (hbranch : F.branch ⊆ G.branch)
    (hsi : ∀ d ∈ F.self, F.internal d.datum.pairs ⊆ G.internal d.datum.pairs)
    (hbi : ∀ d ∈ F.branch, F.internal d.2.pairs ⊆ G.internal d.2.pairs) :
    UVPlaneQuartetNestedAddress F H ≃
      {a : UVPlaneQuartetNestedAddress G H // a.inWindow F} where
  toFun a := match a with
    | .inl h => ⟨.inl h, trivial⟩
    | .inr (.inl ⟨d, a⟩) =>
      ⟨.inr (.inl ⟨⟨d.val, hself d.property⟩, UVPlaneDatumAddress.includeInternal
        (hsi d.val d.property) a⟩), ⟨d.property, a.1.2.2.1.property⟩⟩
    | .inr (.inr ⟨d, a⟩) =>
      ⟨.inr (.inr ⟨⟨d.val, hbranch d.property⟩, UVPlaneDatumAddress.includeInternal
        (hbi d.val d.property) a⟩), ⟨d.property, a.1.2.2.1.property⟩⟩
  invFun
    | ⟨.inl h, _⟩ => .inl h
    | ⟨.inr (.inl ⟨d, a⟩), ha⟩ =>
      .inr (.inl ⟨⟨d.val, ha.1⟩, (a.1.1, a.1.2.1, ⟨a.1.2.2.1.val, ha.2⟩, a.1.2.2.2), a.2⟩)
    | ⟨.inr (.inr ⟨d, a⟩), ha⟩ =>
      .inr (.inr ⟨⟨d.val, ha.1⟩, (a.1.1, a.1.2.1, ⟨a.1.2.2.1.val, ha.2⟩, a.1.2.2.2), a.2⟩)
  left_inv := by
    rintro (h | (⟨d, a⟩ | ⟨d, a⟩)) <;> rfl
  right_inv := by
    rintro ⟨h | (⟨d, a⟩ | ⟨d, a⟩), hh⟩ <;> rfl

/-- Conditioned on the ordinary and compensator tags, the plane lower
parent on a retained nested window equals the complete sum minus its
own omitted datum and internal assignment rows. Every omission uses
the original full weight at the same ordered upper child. -/
theorem uvPlaneQuartetNested_sum_eq_complete_sub_omitted
    {F G : PhysicalT3PlaneShellCutoff} {H ι : Type*} [Fintype H]
    {p : Fin 2 → ℝ × ℝ}
    (hself : F.self ⊆ G.self) (hbranch : F.branch ⊆ G.branch)
    (hsi : ∀ d ∈ F.self, F.internal d.datum.pairs ⊆ G.internal d.datum.pairs)
    (hbi : ∀ d ∈ F.branch, F.internal d.2.pairs ⊆ G.internal d.2.pairs)
    (degree : H → Option ι →₀ ℕ) (ν : Option ι →₀ ℕ)
    (g : JetKernelOneStepPairingData p)
    (row : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (out : Fin 4 → JetLeg × Pt) (test : Fin 4 → JetLeg × Pt → ℂ) :
    let full (a : UVPlaneQuartetNestedAddress G H) :=
      if a.multidegree degree = ν then a.weight g row out test else 0
    (∑ a : UVPlaneQuartetNestedAddress F H,
      if a.multidegree degree = ν then a.weight g row out test else 0) =
      (∑ a, full a) - ∑ a : {a : UVPlaneQuartetNestedAddress G H // ¬ a.inWindow F}, full a.val := by
  intro full
  let e := uvPlaneQuartetNestedWindowEquiv hself hbranch hsi hbi (H := H)
  have hweight (a : UVPlaneQuartetNestedAddress F H) :
      (if a.multidegree degree = ν then a.weight g row out test else 0) = full (e a).val := by
    rcases a with h | (⟨d, a⟩ | ⟨d, a⟩)
    · rfl
    · rfl
    · rfl
  rw [Fintype.sum_equiv e _ (fun a => full a.val) hweight]
  exact eq_sub_of_add_eq (Fintype.sum_subtype_add_sum_subtype (fun a => a.inWindow F) full)

end TiltedIsing.Impl.RG.Packet3

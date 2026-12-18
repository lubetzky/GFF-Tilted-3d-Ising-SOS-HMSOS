-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityDefectTranslation
public import TiltedIsing.Impl.Sos.ActualLayerDefectEquiv
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness

/-! # Translating unordered defect families and their patch equations

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The construction retains actual states and supports.
The patch equation is verified on every cube, including cubes outside
all supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}

/-- Translating a defect introduces no multiplicity. -/
theorem sosLocalityAxisDefectShift_inj (v : Cube)
    (d e : AxisTorusDefect n Θ₁ Θ₂ i τ)
    (hd : AntitoneIn 2 d.configuration) (he : AntitoneIn 2 e.configuration)
    (h : sosLocalityAxisDefectShift v d hd = sosLocalityAxisDefectShift v e he) : d = e := by
  apply axisTorusDefect_ext
  · funext c
    have hh := congrFun (congrArg AxisTorusDefect.configuration h) (c-v)
    simpa [sosLocalityAxisDefectShift, sosLocalitySpinShift] using hh
  · ext q
    have hh := congrArg (fun a : AxisTorusDefect n Θ₁ Θ₂ i (sosLocalitySpinShift v τ) =>
      (sosLocalityAxisShift i v).symm q ∈ a.support) h
    simpa [sosLocalityAxisDefectShift] using hh

/-- Translate each actual family member, without adding an order or a host. -/
def sosLocalityAxisFamilyShift (v : Cube)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ i (sosLocalitySpinShift v τ)) :=
  F.attach.image (fun d => sosLocalityAxisDefectShift v d.1 (hF d.1 d.2))

/-- Exact membership in the translated unordered family. -/
theorem sosLocalityAxisFamilyShift_mem (v : Cube)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration)
    (e : AxisTorusDefect n Θ₁ Θ₂ i (sosLocalitySpinShift v τ)) :
    e ∈ sosLocalityAxisFamilyShift v F hF ↔
      ∃ d, ∃ hd : d ∈ F, sosLocalityAxisDefectShift v d (hF d hd) = e := by
  simp only [sosLocalityAxisFamilyShift, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨d,hd⟩; exact ⟨d.1,d.2,hd⟩
  · rintro ⟨d,hd,he⟩; exact ⟨⟨d,hd⟩,he⟩

/-- Separation is preserved on the complete direction-specific quotient. -/
theorem sosLocalityAxisFamilyShift_separated (v : Cube)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration)
    (hsep : AxisDefectFamilySeparated F) :
    AxisDefectFamilySeparated (sosLocalityAxisFamilyShift v F hF) := by
  intro d hd e he hne q hq r hr hqr
  obtain ⟨a,ha,rfl⟩ := (sosLocalityAxisFamilyShift_mem v F hF d).mp hd
  obtain ⟨b,hb,rfl⟩ := (sosLocalityAxisFamilyShift_mem v F hF e).mp he
  have hab : a ≠ b := by intro h; subst b; exact hne rfl
  apply hsep a ha b hb hab _ hq _ hr
  rcases hqr with h | h
  · exact Or.inl (congrArg (sosLocalityAxisShift i v) h)
  · exact Or.inr ((sosLocalityAxisShift_adj i v q r).mpr h)

/-- Every translated support is still nonempty. -/
theorem sosLocalityAxisFamilyShift_nonempty (v : Cube)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration)
    (hne : ∀ d ∈ F, d.support.Nonempty) :
    ∀ e ∈ sosLocalityAxisFamilyShift v F hF, e.support.Nonempty := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := (sosLocalityAxisFamilyShift_mem v F hF e).mp he
  obtain ⟨q,hq⟩ := hne d hd
  exact ⟨(sosLocalityAxisShift i v).symm q, by simpa [sosLocalityAxisDefectShift] using hq⟩

/-- Translation commutes with the actual family patch on the whole carrier. -/
theorem sosLocalityAxisFamilyShift_patch (v : Cube)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration)
    (hsep : AxisDefectFamilySeparated F) :
    combineAxisDefectFamily n Θ₁ Θ₂ i (sosLocalitySpinShift v τ)
      (sosLocalityAxisFamilyShift v F hF) (sosLocalityAxisFamilyShift_separated v F hF hsep) =
      sosLocalitySpinShift v (combineAxisDefectFamily n Θ₁ Θ₂ i τ F hsep) := by
  funext c
  have hproj : (QuotientAddGroup.mk (axisPlanePoint i (c+v)) : AxisSquareTorus n Θ₁ Θ₂ i) =
      sosLocalityAxisShift i v (QuotientAddGroup.mk (axisPlanePoint i c)) := by
    change QuotientAddGroup.mk (axisProjection i (c+v)) = _
    rw [map_add, QuotientAddGroup.mk_add]
    rfl
  by_cases hex : ∃ d ∈ F, (QuotientAddGroup.mk (axisPlanePoint i (c+v)) :
      AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
  · obtain ⟨d,hd,hq⟩ := hex
    let e := sosLocalityAxisDefectShift v d (hF d hd)
    have he : e ∈ sosLocalityAxisFamilyShift v F hF :=
      (sosLocalityAxisFamilyShift_mem v F hF e).mpr ⟨d,hd,rfl⟩
    have heq : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
        e.support := by
      change sosLocalityAxisShift i v _ ∈ d.support
      rwa [← hproj]
    rw [combineAxisDefectFamily_eq_on_support _ _ e he c heq]
    change d.configuration (c+v) = combineAxisDefectFamily n Θ₁ Θ₂ i τ F hsep (c+v)
    exact (combineAxisDefectFamily_eq_on_support F hsep d hd (c+v) hq).symm
  · rw [combineAxisDefectFamily_eq_off_support _ _ c]
    · change τ (c+v) = combineAxisDefectFamily n Θ₁ Θ₂ i τ F hsep (c+v)
      exact (combineAxisDefectFamily_eq_off_support F hsep (c+v)
        (fun d hd hq => hex ⟨d,hd,hq⟩)).symm
    · intro e he hq
      obtain ⟨d,hd,rfl⟩ := (sosLocalityAxisFamilyShift_mem v F hF e).mp he
      apply hex ⟨d,hd,?_⟩
      rwa [hproj]

end
end TiltedIsing.Impl.Sos
end

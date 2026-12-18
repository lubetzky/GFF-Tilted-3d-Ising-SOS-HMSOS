-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapReverse

/-! # Uniqueness of the planar vertical decomposition

The connected, separated vertical supports and the patch equations determine
the vertical family from the assembled spin field (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {τ σ : Cube → Bool}

/-- The assembled support is the union of its vertical members' supports. -/
theorem interfacePlanarHistory_patch_support_iff
    (F : Finset (InterfaceFinitePlanarVerticalDefect τ))
    (hp : (∀ d ∈ F, ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ → σ c = d.1.1 c) ∧
      (∀ c, (∀ d ∈ F, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 τ) → σ c = τ c))
    (v : Square) :
    v ∈ axisDefectSupport 2 σ τ ↔ ∃ d ∈ F, v ∈ axisDefectSupport 2 d.1.1 τ := by
  constructor
  · intro hv
    rw [axisDefectSupport_eq_changedCube_image] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    by_contra hn
    push_neg at hn
    exact hc (hp.2 c hn)
  · rintro ⟨d, hd, hv⟩
    rw [axisDefectSupport_eq_changedCube_image] at hv ⊢
    obtain ⟨c, hc, rfl⟩ := hv
    refine ⟨c, ?_, rfl⟩
    have hs : axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ := by
      rw [axisDefectSupport_eq_changedCube_image]
      exact ⟨c, hc, rfl⟩
    change σ c ≠ τ c
    rwa [hp.1 d hd c hs]

/-- A connected support lies in one member of any separated covering family. -/
theorem interfacePlanarHistory_connected_support_subset
    (G : Finset (InterfaceFinitePlanarVerticalDefect τ))
    (hG : ∀ d ∈ G, ∀ e ∈ G, d ≠ e → ∀ x ∈ axisDefectSupport 2 d.1.1 τ,
      ∀ y ∈ axisDefectSupport 2 e.1.1 τ, ¬ (x = y ∨ SqStarAdj x y))
    (d e : InterfaceFinitePlanarVerticalDefect τ) (he : e ∈ G)
    (hcover : ∀ q ∈ axisDefectSupport 2 d.1.1 τ,
      ∃ f ∈ G, q ∈ axisDefectSupport 2 f.1.1 τ)
    {q : Square} (hqd : q ∈ axisDefectSupport 2 d.1.1 τ)
    (hqe : q ∈ axisDefectSupport 2 e.1.1 τ) :
    axisDefectSupport 2 d.1.1 τ ⊆ axisDefectSupport 2 e.1.1 τ := by
  intro r hr
  have hp := d.2.2.2.2 hqd hr
  induction hp with
  | refl => exact hqe
  | @tail a b hp hab ih =>
    obtain ⟨f, hf, hbf⟩ := hcover b hab.2.1
    by_cases hfe : e = f
    · exact hfe.symm ▸ hbf
    · exact False.elim (hG e he f hf hfe a (ih hab.1) b hbf (Or.inr hab.2.2))

/-- The assembled spin field uniquely determines its separated vertical family. -/
theorem interfacePlanarHistory_family_eq_of_patch
    (F G : Finset (InterfaceFinitePlanarVerticalDefect τ))
    (hF : ∀ d ∈ F, ∀ e ∈ F, d ≠ e → ∀ x ∈ axisDefectSupport 2 d.1.1 τ,
      ∀ y ∈ axisDefectSupport 2 e.1.1 τ, ¬ (x = y ∨ SqStarAdj x y))
    (hG : ∀ d ∈ G, ∀ e ∈ G, d ≠ e → ∀ x ∈ axisDefectSupport 2 d.1.1 τ,
      ∀ y ∈ axisDefectSupport 2 e.1.1 τ, ¬ (x = y ∨ SqStarAdj x y))
    (hpF : (∀ d ∈ F, ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ → σ c = d.1.1 c) ∧
      (∀ c, (∀ d ∈ F, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 τ) → σ c = τ c))
    (hpG : (∀ d ∈ G, ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ → σ c = d.1.1 c) ∧
      (∀ c, (∀ d ∈ G, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 τ) → σ c = τ c)) : F = G := by
  have hsub (F G : Finset (InterfaceFinitePlanarVerticalDefect τ))
      (hF : ∀ d ∈ F, ∀ e ∈ F, d ≠ e → ∀ x ∈ axisDefectSupport 2 d.1.1 τ,
        ∀ y ∈ axisDefectSupport 2 e.1.1 τ, ¬ (x = y ∨ SqStarAdj x y))
      (hG : ∀ d ∈ G, ∀ e ∈ G, d ≠ e → ∀ x ∈ axisDefectSupport 2 d.1.1 τ,
        ∀ y ∈ axisDefectSupport 2 e.1.1 τ, ¬ (x = y ∨ SqStarAdj x y))
      (hpF : (∀ d ∈ F, ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ → σ c = d.1.1 c) ∧
        (∀ c, (∀ d ∈ F, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 τ) → σ c = τ c))
      (hpG : (∀ d ∈ G, ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ → σ c = d.1.1 c) ∧
        (∀ c, (∀ d ∈ G, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 τ) → σ c = τ c)) : F ⊆ G := by
    intro d hd
    obtain ⟨q, hqd⟩ := d.2.2.2.1
    have hu (v : Square) : (∃ d ∈ F, v ∈ axisDefectSupport 2 d.1.1 τ) ↔
        ∃ e ∈ G, v ∈ axisDefectSupport 2 e.1.1 τ :=
      (interfacePlanarHistory_patch_support_iff F hpF v).symm.trans
        (interfacePlanarHistory_patch_support_iff G hpG v)
    obtain ⟨e, he, hqe⟩ := (hu q).mp ⟨d, hd, hqd⟩
    have hde := interfacePlanarHistory_connected_support_subset G hG d e he
      (fun r hr => (hu r).mp ⟨d, hd, hr⟩) hqd hqe
    have hed := interfacePlanarHistory_connected_support_subset F hF e d hd
      (fun r hr => (hu r).mpr ⟨e, he, hr⟩) hqe hqd
    have hs := Set.Subset.antisymm hde hed
    have heq : d = e := by
      apply Subtype.ext
      apply Subtype.ext
      funext c
      by_cases hm : axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ
      · exact (hpF.1 d hd c hm).symm.trans (hpG.1 e he c (hs ▸ hm))
      · exact (planarHistory_eq_off_support 2 d.1.1 τ c hm).trans
          (planarHistory_eq_off_support 2 e.1.1 τ c (hs ▸ hm)).symm
    exact heq.symm ▸ he
  exact Finset.Subset.antisymm (hsub F G hF hG hpF hpG) (hsub G F hG hF hpG hpF)

/-- The lower history and assembled spin field determine the full history. -/
theorem interfacePlanarHistory_eq_of_states {φ : PlanarFootprintReference}
    (H K : InterfaceFinitePlanarHistory φ) (hl : H.lower = K.lower)
    (hi : H.interface.1 = K.interface.1) : H = K := by
  rcases H with ⟨l, F, hF, I, ha, hpF, hs⟩
  rcases K with ⟨l', G, hG, J, hb, hpG, ht⟩
  cases hl
  have he : I = J := Subtype.ext hi
  cases he
  have hf := interfacePlanarHistory_family_eq_of_patch F G hF hG hpF hpG
  cases hf
  rfl

/-- The full three-stage history is restored by the reverse reference swap. -/
theorem interfacePlanarSwap_roundtrip {φ ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) :
    interfacePlanarSwap_history (interfacePlanarSwap_history H P hP hψP hD) P
      (interfacePlanarSwap_reverse_lower H P hP hψP hD) hφP
      (interfacePlanarSwap_reverse_vertical H P hP hψP hD) = H := by
  apply interfacePlanarHistory_eq_of_states
  · exact H.lower.rebase_roundtrip ψ P hP hψP hφP
  · exact interfacePlanarSwap_reverse_interface H P hP hψP hD hφP

end
end TiltedIsing.Impl.Interface

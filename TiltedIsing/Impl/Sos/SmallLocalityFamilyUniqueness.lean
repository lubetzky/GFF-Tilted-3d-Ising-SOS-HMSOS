-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySupport
public import TiltedIsing.Impl.Interface.HistoryPatch

/-! # Recovering defect families from their patched configurations

See the proof of Lemma 4.13 [`lem:sos-small-locality`]: lifting and copying must recover the actual defect families,
not only the patched spins. Connectedness and separation make each nonempty
support a canonical component of the changed-fiber set.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}

/-- The changed fibers of a separated patch are precisely the union of its
members' supports. In particular an unchanged fiber cannot be added to a defect. -/
theorem sosSmallLocality_patch_support_iff
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hF : AxisDefectFamilySeparated F)
    (v : Square) :
    v ∈ axisDefectSupport i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) φ ↔
      ∃ d ∈ F, v ∈ axisSupportLift i d.support := by
  have hproj (z : ℤ) :
      axisPlanePoint i (setCubeCoord (axisDefectSupport.axisFiberBase i v) i z) = v := by
    fin_cases i <;> rfl
  by_cases hex : ∃ d ∈ F, v ∈ axisSupportLift i d.support
  · obtain ⟨d, hd, hv⟩ := hex
    have hf : axisDefectSupport.axisFiber i
        (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) v =
        axisDefectSupport.axisFiber i d.configuration v := by
      funext z
      apply combineAxisDefectFamily_eq_on_support F hF d hd
      rwa [hproj]
    have hdv : v ∈ axisDefectSupport i d.configuration φ := d.supportLiftEq.symm ▸ hv
    exact iff_of_true (by change _ ≠ _; rw [hf]; exact hdv) ⟨d, hd, hv⟩
  · have hf : axisDefectSupport.axisFiber i
        (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) v =
        axisDefectSupport.axisFiber i φ v := by
      funext z
      apply combineAxisDefectFamily_eq_off_support F hF
      intro d hd hv
      exact hex ⟨d, hd, by rwa [hproj] at hv⟩
    exact iff_of_false (fun h => h hf) hex

/-- Equal patched configurations have identical unions of actual quotient
supports. This uses whole fibers, with no cutoff in the sorting direction. -/
theorem sosSmallLocality_patch_support_union
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
    (he : combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF =
      combineAxisDefectFamily n Θ₁ Θ₂ i φ G hG)
    (q : AxisSquareTorus n Θ₁ Θ₂ i) :
    (∃ d ∈ F, q ∈ d.support) ↔ ∃ e ∈ G, q ∈ e.support := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  exact (sosSmallLocality_patch_support_iff F hF v).symm.trans
    ((by rw [he] :
      v ∈ axisDefectSupport i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) φ ↔
      v ∈ axisDefectSupport i (combineAxisDefectFamily n Θ₁ Θ₂ i φ G hG) φ).trans
      (sosSmallLocality_patch_support_iff G hG v))

/-- A connected support cannot move between two separated supports along a
path. This is the ownership argument for the family-level round trip. -/
theorem sosSmallLocality_connected_support_subset
    (G : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hG : AxisDefectFamilySeparated G)
    (d e : AxisTorusDefect n Θ₁ Θ₂ i φ) (he : e ∈ G)
    (hcover : ∀ q ∈ d.support, ∃ f ∈ G, q ∈ f.support)
    {q : AxisSquareTorus n Θ₁ Θ₂ i} (hqd : q ∈ d.support) (hqe : q ∈ e.support) :
    d.support ⊆ e.support := by
  intro r hr
  have hp := d.connected q r hqd hr
  induction hp with
  | refl => exact hqe
  | @tail a b hp hab ih =>
    obtain ⟨f, hf, hbf⟩ := hcover b hab.2.1
    by_cases hfe : e = f
    · exact hfe.symm ▸ hbf
    · exact False.elim (hG e he f hf hfe a (ih hab.1) b hbf (Or.inr hab.2.2))

/-- The separated family of nonempty connected defects is uniquely determined
by its patched configuration, including every isolated defect's spin values. -/
theorem sosSmallLocality_axisFamily_eq_of_patch_eq
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
    (hneF : ∀ d ∈ F, d.support.Nonempty) (hneG : ∀ e ∈ G, e.support.Nonempty)
    (hpatch : combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF =
      combineAxisDefectFamily n Θ₁ Θ₂ i φ G hG) : F = G := by
  have hsub (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
      (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
      (hneF : ∀ d ∈ F, d.support.Nonempty)
      (hp : combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF =
        combineAxisDefectFamily n Θ₁ Θ₂ i φ G hG) : F ⊆ G := by
    intro d hd
    obtain ⟨q, hqd⟩ := hneF d hd
    have hu := sosSmallLocality_patch_support_union F G hF hG hp
    obtain ⟨e, he, hqe⟩ := (hu q).mp ⟨d, hd, hqd⟩
    have hde := sosSmallLocality_connected_support_subset G hG d e he
      (fun r hr => (hu r).mp ⟨d, hd, hr⟩) hqd hqe
    have hed := sosSmallLocality_connected_support_subset F hF e d hd
      (fun r hr => (hu r).mpr ⟨e, he, hr⟩) hqe hqd
    have hs : d.support = e.support := Set.Subset.antisymm hde hed
    have hc : d.configuration = e.configuration := by
      funext c
      by_cases hm : axisPlanePoint i c ∈ axisSupportLift i d.support
      · exact (combineAxisDefectFamily_eq_on_support F hF d hd c hm).symm.trans
          ((congrFun hp c).trans
            (combineAxisDefectFamily_eq_on_support G hG e he c (hs ▸ hm)))
      · exact (axisTorusDefect_eq_off_support d c hm).trans
          (axisTorusDefect_eq_off_support e c (hs ▸ hm)).symm
    have hdef : d = e := by
      cases d
      cases e
      dsimp only at hc hs
      cases hc
      cases hs
      rfl
    exact hdef.symm ▸ he
  exact Finset.Subset.antisymm (hsub F G hF hG hneF hpatch)
    (hsub G F hG hF hneG hpatch.symm)

end
end TiltedIsing.Impl.Sos
end

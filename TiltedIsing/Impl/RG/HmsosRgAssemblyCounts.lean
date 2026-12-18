-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgAssemblyData

/-! # Root and coordinate bridges for the HMSOS RG assembly

§4 [`sec:model-grassmann`]; §6.2.3 [`sec:hmsos-rooting`]. The coordinate bijection transports
rooted fat counts. A larger absolute thin count includes the zero terms
required by the generic carrier's total classification.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

/-- No nonempty generic planar pattern has zero size. -/
theorem rgPlanarPatternSize_pos (P : RGPlanarPattern) : 0 < rgPlanarPatternSize P :=
  (Set.ncard_pos P.2.1).mpr P.nonempty

/-- Every rooted generic planar size class has an absolute exponential count. -/
theorem hmsosRgPlanar_all_count (root : HexVertex) (s : ℕ)
    (family : RGPlanarPattern → Prop) :
    (rgPlanarRootedPatterns root s family).ncard ≤ 20736^s := by
  by_cases hs : s = 0
  · subst s
    have he : rgPlanarRootedPatterns root 0 family = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hh := rgPlanarPatternSize_pos P
      have hz := hP.1
      omega
    simp [he]
  · have hcode : Set.MapsTo hmsosRgPlanarEdges (rgPlanarRootedPatterns root s family)
        (rootedHoneycombPatternCodes root (2*s) : Set _) := by
      rintro P ⟨hcard,hfam,hroot⟩
      let F := hmsosRgPlanarEdges P
      have hcardF : F.card = s := (hmsosRgPlanarEdges_card P).trans hcard
      have hr : root ∈ triangleSupport F := by
        change root ∈ (triangleSupport (hmsosRgPlanarEdges P) : Set HexVertex)
        rw [hmsosRgPlanarEdges_support]
        exact hroot
      apply Finset.mem_biUnion.mpr
      refine ⟨triangleSupport F,?_,Finset.mem_powerset.mpr ?_⟩
      · apply Finset.mem_biUnion.mpr
        refine ⟨(triangleSupport F).card,Finset.mem_range.mpr ?_,?_⟩
        · have hh := card_triangleSupport_le F
          omega
        · exact (Set.Finite.mem_toFinset _).mpr
            ⟨rfl,hr,hmsosRgPlanarEdges_connected P⟩
      · intro e he
        apply Finset.mem_biUnion.mpr
        refine ⟨e.1,(mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩,?_⟩
        exact Finset.mem_image.mpr ⟨e.2,(Set.Finite.mem_toFinset _).mpr
          (P.1.2.1 e (P.2.1.mem_toFinset.mp he)),rfl⟩
    have hb := Set.ncard_le_ncard_of_injOn hmsosRgPlanarEdges hcode
      (fun P _ Q _ h => hmsosRgPlanarEdges_injective h)
      (ht := (rootedHoneycombPatternCodes root (2*s)).finite_toSet)
    rw [Set.ncard_coe_finset] at hb
    have hc := rootedHoneycombPatternCodes_card root (2*s) (by omega)
    exact hb.trans (by simpa [pow_mul,show (144 : ℕ)^2 = 20736 by norm_num] using hc)

/-- A translated pattern is translated by the corresponding inverse-rotated vector
in sorting coordinates. -/
theorem hmsosRgInverseRotate_translation (P Q : RGPlanarPattern)
    (h : rgPlanarTranslationRelated P Q) :
    rgPlanarTranslationRelated (hmsosRgInverseRotate P) (hmsosRgInverseRotate Q) := by
  obtain ⟨t,ht⟩ := h
  let u : HexCoord := (t.2-t.1,-t.1)
  have hrot (v : HexVertex) :
      sortingRotateHex (sortingRotateHex (translateHex t v)) =
        translateHex u (sortingRotateHex (sortingRotateHex v)) := by
    rcases v with ⟨⟨a,b⟩,c⟩
    cases c <;> ext <;> simp [sortingRotateHex,translateHex,u,Prod.add_def] <;> omega
  have hedges (S : RGPlanarPattern) : (hmsosRgInverseRotate S).1.1 =
      (fun e => sortingRotateEdge (sortingRotateEdge e)) '' S.1.1 := by
    rw [← hmsosRgPlanarEdges_coe (hmsosRgInverseRotate S),hmsosRgInverseRotate_edges,
      Finset.coe_image,hmsosRgPlanarEdges_coe]
  refine ⟨u,?_⟩
  rw [hedges Q,hedges P,ht,Set.image_image,Set.image_image]
  congr 1
  funext e
  exact Prod.ext (hrot e.1) (hrot e.2)

/-- Roots are transported with the exact inverse rotation of their triangle. -/
theorem hmsosRgInverseRotate_root (P : RGPlanarPattern) (root : HexVertex)
    (hr : root ∈ rgPlanarPatternSupport P.1) :
    sortingRotateHex (sortingRotateHex root) ∈
      rgPlanarPatternSupport (hmsosRgInverseRotate P).1 := by
  have hs : triangleSupport (hmsosRgPlanarEdges (hmsosRgInverseRotate P)) =
      (triangleSupport (hmsosRgPlanarEdges P)).image
        (fun v => sortingRotateHex (sortingRotateHex v)) := by
    rw [hmsosRgInverseRotate_edges]
    change triangleSupport ((hmsosRgPlanarEdges P).image
      (fun e => (sortingRotateHex (sortingRotateHex e.1),sortingRotateHex (sortingRotateHex e.2)))) = _
    exact triangleSupport_image_endpoints (fun v => sortingRotateHex (sortingRotateHex v))
      (hmsosRgPlanarEdges P)
  have hr' : root ∈ triangleSupport (hmsosRgPlanarEdges P) := by
    simpa only [← hmsosRgPlanarEdges_support,Finset.mem_coe] using hr
  have ht : sortingRotateHex (sortingRotateHex root) ∈
      triangleSupport (hmsosRgPlanarEdges (hmsosRgInverseRotate P)) := by
    rw [hs]
    exact Finset.mem_image.mpr ⟨root,hr',rfl⟩
  simpa only [← hmsosRgPlanarEdges_support,Finset.mem_coe] using ht

namespace HmsosRgAssemblyData
variable {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}

/-- R1 covariance for the physical-chart planar coefficient. -/
theorem planar_translation (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (P Q : RGPlanarPattern) (h : rgPlanarTranslationRelated P Q) :
    planarCoefficient D β ξ P = planarCoefficient D β ξ Q := by
  have hparts := (D.positive (temperature D β) (le_max_left _ _)).planarTranslation _ _
    (hmsosRgInverseRotate_translation P Q h)
  exact congrArg Prod.fst hparts

/-- Actual nonzero real fat envelopes have nonzero physical ENNReal fat parts. -/
theorem planarFat_nonzero (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (P : RGPlanarPattern) (hf : planarFat D β ξ P) :
    (hmsosRgPlanarParts (temperature D β) (D.radiusTwo _ (le_max_left _ _))
      (hmsosRgInverseRotate P)).2.2 ≠ 0 := by
  intro he
  exact hf (by simp [planarFatEnvelope,planarParts,hmsosRgPlanarRealParts,he])

/-- The planar fat shape is in the generic chart, with unchanged parameters. -/
theorem planar_fat_geometry (D : HmsosRgVerifiedCore K hK) (β : ℝ)
    (hβ : β ∈ betaRange D) (ξ : Unit) (P : RGPlanarPattern) (hf : planarFat D β ξ P) :
    historyBudget β ≤ rgPlanarPatternSize P ∧
      IsFatSupportPattern ⟨D.epsilon β,D.epsilon_pos β hβ⟩
        ⟨historyRadius β/2,D.radius_pos β hβ⟩ P.1 := by
  have hg := ((D.envelopes (temperature D β) (le_max_left _ _)).planar
    (hmsosRgInverseRotate P)).2.2.2 (planarFat_nonzero D β ξ P hf)
  have ht : temperature D β = β := max_eq_right hβ
  simp only [ht,hmsosRgInverseRotate_size] at hg
  exact ⟨hg.1,by simpa only [hmsosRgRotate_inverse] using
    hmsosRgRotate_fat (hmsosRgInverseRotate P) _ _ hg.2⟩

/-- Rooted fat entropy transfers by an injection of the entire generic pattern carrier. -/
theorem planar_fat_count (D : HmsosRgVerifiedCore K hK) (β : ℝ)
    (hβ : β ∈ betaRange D) (ξ : Unit) (root : HexVertex) (s : ℕ) :
    ((rgPlanarRootedPatterns root s (planarFat D β ξ)).ncard : ℝ) ≤
      Real.exp (D.epsilon β * (s : ℝ)) := by
  by_cases hs : s = 0
  · subst s
    have he : rgPlanarRootedPatterns root 0 (planarFat D β ξ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hh := rgPlanarPatternSize_pos P
      have hz := hP.1
      omega
    simp [he]
  · let root' := sortingRotateHex (sortingRotateHex root)
    have ht : temperature D β = β := max_eq_right hβ
    have hg := (D.envelopes (temperature D β) (le_max_left _ _)).planarFatCount root' ⟨s,Nat.pos_of_ne_zero hs⟩
    have hb := Set.ncard_le_ncard_of_injOn hmsosRgInverseRotate
      (s := rgPlanarRootedPatterns root s (planarFat D β ξ))
      (t := rgPlanarRootedPatterns root' s (fun P =>
        (hmsosRgPlanarParts (temperature D β) (D.radiusTwo _ (le_max_left _ _)) P).2.2 ≠ 0))
      (fun P hP => ⟨(hmsosRgInverseRotate_size P).trans hP.1,
        planarFat_nonzero D β ξ P hP.2.1,hmsosRgInverseRotate_root P root hP.2.2⟩)
      (fun P _ Q _ h => hmsosRgRotationEquiv.symm.injective h) (ht := hg.1)
    apply ((Nat.cast_le (α := ℝ)).mpr hb).trans
    exact hg.2.trans_eq (by rw [ht]; rfl)

end HmsosRgAssemblyData
end
end TiltedIsing.Impl.RG

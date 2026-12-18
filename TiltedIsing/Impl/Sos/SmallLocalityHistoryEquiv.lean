-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryInverse

/-! # Inverse operations on the complete two-step history families

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Connected supports and separation make both planar
families canonical. Hence the copying and lifting maps constructed above
are inverse on the complete histories, including their dependent inner data.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- A planar family's patch determines its entire unordered family. The
periodic uniqueness theorem is applied only after proving the exact copying
and patch equations; the copying encoding is injective. -/
theorem sosSmallLocality_planarFamily_eq_of_patch
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint i '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (F G : Finset (SosLocalPlanarDefect i φ S τ))
    (hF : SosLocalPlanarFamilySeparated F) (hG : SosLocalPlanarFamilySeparated G)
    (hpF : SosLocalPlanarFamilyRealizes F σ) (hpG : SosLocalPlanarFamilyRealizes G σ) :
    F = G := by
  let copy := sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ
  let family := sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ
  have hmap (A : Finset (SosLocalPlanarDefect i φ S τ)) : family A = A.image copy := by
    ext d
    exact (sosSmallLocality_mem_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ A d).trans
      (Finset.mem_image.symm)
  have hpatch := (sosSmallLocality_copy_family_patch i φ hφ S T hS hST hT hnb
    V hSV hstar hV τ F hF σ hpF).trans
    (sosSmallLocality_copy_family_patch i φ hφ S T hS hST hT hnb
      V hSV hstar hV τ G hG σ hpG).symm
  have he := sosSmallLocality_axisFamily_eq_of_patch_eq (family F) (family G)
    (sosSmallLocality_copiedFamily_separated i φ hφ S T hS hST hT hnb V hSV hstar hV τ F hF)
    (sosSmallLocality_copiedFamily_separated i φ hφ S T hS hST hT hnb V hSV hstar hV τ G hG)
    (sosSmallLocality_forgetLocalFamily_nonempty i φ S τ _)
    (sosSmallLocality_forgetLocalFamily_nonempty i φ S τ _) hpatch
  rw [hmap, hmap] at he
  exact Finset.image_injective
    (sosSmallLocality_copyDefect_injective i φ hφ S T hS hST hT hnb V hSV hV τ) he

section Geometry
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' S,
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))

include hφ hS hST hT hnb hSV hstar hV in
/-- Both planar spin states determine the whole planar history. -/
theorem sosSmallLocality_planarHistory_eq_of_states
    (h k : SosLocalPlanarHistory φ S)
    (hH : h.intermediate = k.intermediate) (hF : h.finalState = k.finalState) : h = k := by
  rcases h with ⟨H, F, hs, O, hO, pO, I, hI, pI⟩
  rcases k with ⟨H', F', hs', O', hO', pO', I', hI', pI'⟩
  dsimp only at hH hF
  cases hH
  cases hF
  have hOO := sosSmallLocality_planarFamily_eq_of_patch 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) H O O' hO hO' pO pO'
  subst O'
  have hII := sosSmallLocality_planarFamily_eq_of_patch 1 φ hφ S T hS hST hT (hnb 2)
    (V 1) (hSV 1) (hstar 1) (hV 1) H F I I' hI hI' pI pI'
  subst I'
  rfl

/-- Copying complete planar histories is injective. Family labels introduce
no additional multiplicity, including at the changed inner reference. -/
theorem sosSmallLocality_copyHistory_injective :
    Function.Injective (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV) := by
  intro h k he
  apply sosSmallLocality_planarHistory_eq_of_states φ hφ S T hS hST hT hnb V hSV hstar hV h k
  · apply (LocalCopy.equiv _ _ S (hT.mono hST)).injective
    apply Subtype.ext
    funext q
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    exact congrFun (congrArg (fun h : SosEmbeddedHistory φ hφ S => h.1.intermediate) he) c
  · apply (LocalCopy.equiv _ _ S (hT.mono hST)).injective
    apply Subtype.ext
    funext q
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    exact congrFun (congrArg (fun h : SosEmbeddedHistory φ hφ S => h.1.finalSurface) he) c

/-- The explicit complete history equivalence: copy each actual planar
defect family, or lift each actual periodic family on the selected sheet. -/
def sosSmallLocality_historyEquiv : SosLocalPlanarHistory φ S ≃ SosEmbeddedHistory φ hφ S :=
  Equiv.ofBijective (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV)
    ⟨sosSmallLocality_copyHistory_injective φ hφ S T hS hST hT hnb V hSV hstar hV,
      sosSmallLocality_copyHistory_surjective φ hφ S T hS hST hT hnb V hSV hstar hV⟩

/-- The inverse equivalence is the actual selected-sheet history lift. -/
theorem sosSmallLocality_historyEquiv_symm (h : SosEmbeddedHistory φ hφ S) :
    (sosSmallLocality_historyEquiv φ hφ S T hS hST hT hnb V hSV hstar hV).symm h =
      sosSmallLocality_liftHistory φ hφ S T hS hST hT hnb V hSV hstar hV h := by
  apply (sosSmallLocality_historyEquiv φ hφ S T hS hST hT hnb V hSV hstar hV).injective
  exact ((sosSmallLocality_historyEquiv φ hφ S T hS hST hT hnb V hSV hstar hV).apply_symm_apply h).trans
    (sosSmallLocality_copy_liftHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).symm

end Geometry

end
end TiltedIsing.Impl.Sos
end

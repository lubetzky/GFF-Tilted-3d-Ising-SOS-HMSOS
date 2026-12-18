-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityPlanarHistory

/-! # Lifting the full patch family

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The inverse family map retains the actual patch equation;
localization of every member follows from localization of the combined state.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Localization and the retained order of every member of an actual patch. -/
def SosAxisFamilyPatch.Localized {i : Fin 3} {τ σ : Cube → Bool}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) : Prop :=
  ∀ d ∈ F.defects, AntitoneIn 2 d.configuration ∧
    ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S →
      d.configuration c = φ.1 c

/-- Identify the resulting surfaces of equal patch packages. -/
def SosAxisFamilyPatch.retarget {i : Fin 3} {τ σ ρ : Cube → Bool}
    (h : σ = ρ) (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) :
    SosAxisFamilyPatch n Θ₁ Θ₂ i τ ρ := h ▸ F

theorem SosAxisFamilyPatch.localized_rebase {i : Fin 3} {τ ρ σ : Cube → Bool}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube) (h : τ = ρ)
    (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) (hF : F.Localized φ S) :
    (F.rebase h).Localized φ S := by
  subst ρ
  exact hF

theorem SosAxisFamilyPatch.localized_retarget {i : Fin 3} {τ σ ρ : Cube → Bool}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube) (h : σ = ρ)
    (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) (hF : F.Localized φ S) :
    (F.retarget h).Localized φ S := by
  subst ρ
  exact hF

/-- Package the actual members of a localized periodic patch. -/
def sosSmallLocality_localFamily {i : Fin 3}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (F : SosAxisFamilyPatch n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
      (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)))
    (hF : F.Localized φ S) : Finset (SosLocalPeriodicDefect i φ S τ) :=
  F.defects.attach.map ⟨fun d => ⟨d.1, F.nonempty d.1 d.2, hF d.1 d.2⟩, by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun d : SosLocalPeriodicDefect i φ S τ => d.1) h⟩

/-- Every actual family member is represented once. -/
theorem sosSmallLocality_forget_localFamily {i : Fin 3}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (F : SosAxisFamilyPatch n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
      (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)))
    (hF : F.Localized φ S) :
    sosSmallLocality_forgetLocalFamily i φ S τ (sosSmallLocality_localFamily φ S τ σ F hF) =
      F.defects := by
  ext d
  constructor
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact b.2
  · intro hd
    exact Finset.mem_map.mpr ⟨_, Finset.mem_map.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩

/-- Separation of the actual family is unaffected by localization proofs. -/
theorem sosSmallLocality_localFamily_separated {i : Fin 3}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (F : SosAxisFamilyPatch n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
      (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)))
    (hF : F.Localized φ S) :
    SosLocalPeriodicFamilySeparated (sosSmallLocality_localFamily φ S τ σ F hF) := by
  intro a ha b hb hab q hq r hr hqr
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
  apply F.separated a'.1 a'.2 b'.1 b'.2 _ q hq r hr hqr
  intro he
  apply hab
  exact Subtype.ext he

/-- An actual planar family with its prescribed patched state. -/
structure SosLocalPlanarFamilyPatch (i : Fin 3)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) where
  defects : Finset (SosLocalPlanarDefect i φ S τ)
  separated : SosLocalPlanarFamilySeparated defects
  patch : SosLocalPlanarFamilyRealizes defects σ

/-- Lift a localized actual periodic family, retaining its actual patched
surface. This is the converse family construction used by history lifting. -/
def sosSmallLocality_liftFamilyPatch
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
    (F : SosAxisFamilyPatch n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
      (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)))
    (hF : F.Localized φ S) : SosLocalPlanarFamilyPatch i φ S τ σ := by
  let e := sosSmallLocality_defectFamilyEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ
  let G := sosSmallLocality_localFamily φ S τ σ F hF
  let hG := sosSmallLocality_localFamily_separated φ S τ σ F hF
  let A := e.symm ⟨G, hG⟩
  have hmap : A.1.map
      (sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ).toEmbedding = G :=
    congrArg Subtype.val (e.apply_symm_apply ⟨G, hG⟩)
  have hforget : sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ A.1 =
      F.defects := by
    change sosSmallLocality_forgetLocalFamily i φ S τ (A.1.map _) = F.defects
    rw [hmap]
    exact sosSmallLocality_forget_localFamily φ S τ σ F hF
  refine ⟨A.1, A.2, ?_⟩
  apply (sosSmallLocality_copy_family_patch_iff i φ hφ S T hS hST hT hnb
    V hSV hstar hV τ A.1 A.2 σ).mpr
  have hcongr (A B : Finset (AxisTorusDefect n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))))
      (hA : AxisDefectFamilySeparated A) (hB : AxisDefectFamilySeparated B) (he : A = B) :
      combineAxisDefectFamily n Θ₁ Θ₂ i _ A hA =
        combineAxisDefectFamily n Θ₁ Θ₂ i _ B hB := by
    cases he
    rfl
  exact (hcongr _ _ _ _ hforget).trans F.patch

end
end TiltedIsing.Impl.Sos
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityDefectEquiv

/-! # Unordered separated families under local copying

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The equivalence acts on actual finite families, with no
ordering or duplicate encodings. Embedded neighboring transverse squares
exclude all extra wraparound contacts.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Planar compatibility is separation of the actual changed-fiber supports. -/
def SosLocalPlanarFamilySeparated {i : Fin 3}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    {τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S}
    (F : Finset (SosLocalPlanarDefect i φ S τ)) : Prop :=
  ∀ d ∈ F, ∀ e ∈ F, d ≠ e →
    ∀ x ∈ axisDefectSupport i d.1.1 τ.1, ∀ y ∈ axisDefectSupport i e.1.1 τ.1,
      ¬ (x = y ∨ SqStarAdj x y)

/-- Periodic compatibility is separation on the actual transverse quotient. -/
def SosLocalPeriodicFamilySeparated {i : Fin 3}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    {τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S}
    (F : Finset (SosLocalPeriodicDefect i φ S τ)) : Prop :=
  ∀ d ∈ F, ∀ e ∈ F, d ≠ e →
    ∀ q ∈ d.1.support, ∀ r ∈ e.1.support,
      ¬ (q = r ∨ AxisQuotientSqStarAdj i q r)

section Geometry
variable (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint i '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)

/-- The state equivalence retains the exact actual support. -/
theorem sosSmallLocality_defectEquiv_support (d : SosLocalPlanarDefect i φ S τ) :
    ((sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ) d).1.support =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i d.1.1 τ.1 := rfl

/-- A pair is separated in the plane exactly when its copied pair is
separated on the quotient, with both equality and star adjacency retained. -/
theorem sosSmallLocality_defectEquiv_separated_pair
    (d e : SosLocalPlanarDefect i φ S τ) :
    (∀ x ∈ axisDefectSupport i d.1.1 τ.1, ∀ y ∈ axisDefectSupport i e.1.1 τ.1,
      ¬ (x = y ∨ SqStarAdj x y)) ↔
    (∀ q ∈ ((sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ) d).1.support,
      ∀ r ∈ ((sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ) e).1.support,
        ¬ (q = r ∨ AxisQuotientSqStarAdj i q r)) := by
  rw [sosSmallLocality_defectEquiv_support, sosSmallLocality_defectEquiv_support]
  let U := axisPlanePoint i '' S
  have hUV : U ⊆ V := by
    rintro x ⟨c, hc, rfl⟩
    exact hSV hc
  have hdU := sosSmallLocality_lifted_pair_support_subset φ S i d.1 τ
  have heU := sosSmallLocality_lifted_pair_support_subset φ S i e.1 τ
  constructor
  · intro h q hq r hr hqr
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨y, hy, rfl⟩ := hr
    apply h x hx y hy
    rcases hqr with heq | hadj
    · exact Or.inl (hV (hUV (hdU hx)) (hUV (heU hy)) heq)
    · exact Or.inr ((sosSmallLocality_axisAdj_iff n Θ₁ Θ₂ i U V hUV hstar hV
        (hdU hx) (heU hy)).mp hadj)
  · intro h x hx y hy hxy
    apply h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases hxy with rfl | hxy
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, rfl, rfl, hxy⟩

/-- Finite-family copying preserves the complete compatibility predicate. -/
theorem sosSmallLocality_defectFamilies_separated_iff
    (F : Finset (SosLocalPlanarDefect i φ S τ)) :
    SosLocalPlanarFamilySeparated F ↔
      SosLocalPeriodicFamilySeparated
        (F.map (sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ).toEmbedding) := by
  let e := sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ
  constructor
  · intro h d hd f hf hdf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hf
    apply (sosSmallLocality_defectEquiv_separated_pair i φ hφ S T hS hST hT hnb
      V hSV hstar hV τ a b).mp
    exact h a ha b hb (fun hab => hdf (congrArg e hab))
  · intro h a ha b hb hab
    apply (sosSmallLocality_defectEquiv_separated_pair i φ hφ S T hS hST hT hnb
      V hSV hstar hV τ a b).mpr
    exact h (e a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      (e b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (fun heq => hab (e.injective heq))

/-- Copying and lifting give inverse operations on all unordered compatible
families over the embedded reference, including modified inner references. -/
def sosSmallLocality_defectFamilyEquiv :
    {F : Finset (SosLocalPlanarDefect i φ S τ) // SosLocalPlanarFamilySeparated F} ≃
      {F : Finset (SosLocalPeriodicDefect i φ S τ) // SosLocalPeriodicFamilySeparated F} :=
  (sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ).finsetCongr.subtypeEquiv
    (fun F => sosSmallLocality_defectFamilies_separated_iff i φ hφ S T hS hST hT hnb
      V hSV hstar hV τ F)

/-- The actual periodic defect finset underlying a localized family. -/
def sosSmallLocality_forgetLocalFamily
    (F : Finset (SosLocalPeriodicDefect i φ S τ)) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))) :=
  F.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Forgetting the localization proofs keeps source compatibility exactly. -/
theorem sosSmallLocality_forgetLocalFamily_separated
    (F : Finset (SosLocalPeriodicDefect i φ S τ))
    (hF : SosLocalPeriodicFamilySeparated F) :
    AxisDefectFamilySeparated (sosSmallLocality_forgetLocalFamily i φ S τ F) := by
  intro d hd e he hde q hq r hr hqr
  obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
  exact hF d' hd' e' he' (fun h => hde (congrArg Subtype.val h)) q hq r hr hqr

/-- Nonempty-support data survives forgetting the localization proofs. -/
theorem sosSmallLocality_forgetLocalFamily_nonempty
    (F : Finset (SosLocalPeriodicDefect i φ S τ)) :
    ∀ d ∈ sosSmallLocality_forgetLocalFamily i φ S τ F, d.support.Nonempty := by
  intro d hd
  obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
  exact d'.2.1

end Geometry

end
end TiltedIsing.Impl.Sos
end

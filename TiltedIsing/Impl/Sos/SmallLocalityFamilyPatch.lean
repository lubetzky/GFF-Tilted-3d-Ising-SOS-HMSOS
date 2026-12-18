-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityDefectFamilies

/-! # The family patch identity under copying

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The family equivalence must retain the patched surface,
not only compatibility. This module checks that identity at every cube,
including the full sorting lines outside the finite modification sheet.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The actual planar patch equation: on a member's support use that member;
on all remaining fibers use the intermediate reference. -/
def SosLocalPlanarFamilyRealizes {i : Fin 3}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    {τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S}
    (F : Finset (SosLocalPlanarDefect i φ S τ))
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) : Prop :=
  (∀ d ∈ F, ∀ c, axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ.1 → σ.1 c = d.1.1 c) ∧
    (∀ c, (∀ d ∈ F, axisPlanePoint i c ∉ axisDefectSupport i d.1.1 τ.1) → σ.1 c = τ.1 c)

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

/-- The actual copied family, forgetting only localization proof fields. -/
def sosSmallLocality_copiedFamily
    (F : Finset (SosLocalPlanarDefect i φ S τ)) :=
  sosSmallLocality_forgetLocalFamily i φ S τ
    (F.map (sosSmallLocality_defectEquiv i φ hφ S T hS hST hT hnb V hSV hstar hV τ).toEmbedding)

/-- Membership retains the unique original planar member. -/
theorem sosSmallLocality_mem_copiedFamily
    (F : Finset (SosLocalPlanarDefect i φ S τ))
    (d : AxisTorusDefect n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))) :
    d ∈ sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F ↔
      ∃ a ∈ F, sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ a = d := by
  constructor
  · intro hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨_, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩

/-- The copied unordered family has the source's actual separation proof. -/
theorem sosSmallLocality_copiedFamily_separated
    (F : Finset (SosLocalPlanarDefect i φ S τ)) (hF : SosLocalPlanarFamilySeparated F) :
    AxisDefectFamilySeparated
      (sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F) :=
  sosSmallLocality_forgetLocalFamily_separated i φ S τ _
    ((sosSmallLocality_defectFamilies_separated_iff i φ hφ S T hS hST hT hnb
      V hSV hstar hV τ F).mp hF)

/-- Patching copied members is exactly copying the planar patched state. -/
theorem sosSmallLocality_copy_family_patch
    (F : Finset (SosLocalPlanarDefect i φ S τ)) (hF : SosLocalPlanarFamilySeparated F)
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (hp : SosLocalPlanarFamilyRealizes F σ) :
    combineAxisDefectFamily n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
      (sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F)
      (sosSmallLocality_copiedFamily_separated i φ hφ S T hS hST hT hnb V hSV hstar hV τ F hF) =
        (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)) := by
  let G := sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F
  let hG := sosSmallLocality_copiedFamily_separated i φ hφ S T hS hST hT hnb
    V hSV hstar hV τ F hF
  let f := sosSmallLocality_surfaceSpin φ
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  have hmem := sosSmallLocality_mem_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F
  have hinj := sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV
  funext c
  by_cases hc : ∃ d ∈ G, axisPlanePoint i c ∈ axisSupportLift i d.support
  · obtain ⟨d, hd, hc⟩ := hc
    rw [combineAxisDefectFamily_eq_on_support G hG d hd c hc]
    obtain ⟨a, ha, rfl⟩ := (hmem d).mp hd
    change (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i a.1.1 τ.1 at hc
    obtain ⟨v, hv, hvc⟩ := hc
    have hvV : v ∈ V := by
      obtain ⟨x, hx, rfl⟩ := sosSmallLocality_lifted_pair_support_subset φ S i a.1 τ hv
      exact hSV hx
    obtain ⟨p, b, hb, hcb⟩ := sosSmallLocality_fiber_representative n Θ₁ Θ₂ i {v} c
      ⟨v, Set.mem_singleton v, hvc⟩
    have hbv : axisPlanePoint i b = v := hb
    have hbV : b ∈ axisPlanePoint i ⁻¹' V := by simpa only [Set.mem_preimage, hbv] using hvV
    have hσ := sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy π f S σ).1 p b
    have ha' := sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy π f S a.1).1 p b
    change (LocalCopy.copy π f S a.1).1 (π c) = (LocalCopy.copy π f S σ).1 (π c)
    rw [hcb, ha', hσ,
      LocalCopy.copy_on_neighborhood π f S hSV hinj a.1 hbV,
      LocalCopy.copy_on_neighborhood π f S hSV hinj σ hbV]
    exact (hp.1 a ha b (hbv.symm ▸ hv)).symm
  · rw [combineAxisDefectFamily_eq_off_support G hG c (by
      intro d hd hdq
      exact hc ⟨d, hd, hdq⟩)]
    by_contra hne
    have hm : π c ∈ π '' {x | σ.1 x ≠ τ.1 x} := by
      rw [← LocalCopy.copy_pair_disagreement_support π f S (hT.mono hST) σ τ]
      exact Ne.symm hne
    obtain ⟨x, hx, hxc⟩ := hm
    have hown : ∃ a ∈ F, axisPlanePoint i x ∈ axisDefectSupport i a.1.1 τ.1 := by
      by_contra hn
      push_neg at hn
      exact hx (hp.2 x hn)
    obtain ⟨a, ha, hxa⟩ := hown
    let d := sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ a
    have hd : d ∈ G := (hmem d).mpr ⟨a, ha, rfl⟩
    apply hc
    refine ⟨d, hd, ?_⟩
    change (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i a.1.1 τ.1
    exact ⟨axisPlanePoint i x, hxa, physicalQuotient_eq_implies_axisQuotient_eq n Θ₁ Θ₂ i x c hxc⟩

/-- The patched-surface equation is retained in both directions. In particular,
a copied periodic family cannot realize a different planar patched state. -/
theorem sosSmallLocality_copy_family_patch_iff
    (F : Finset (SosLocalPlanarDefect i φ S τ)) (hF : SosLocalPlanarFamilySeparated F)
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :
    SosLocalPlanarFamilyRealizes F σ ↔
      combineAxisDefectFamily n Θ₁ Θ₂ i
        (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
        (sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F)
        (sosSmallLocality_copiedFamily_separated i φ hφ S T hS hST hT hnb
          V hSV hstar hV τ F hF) =
          (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)) := by
  constructor
  · exact sosSmallLocality_copy_family_patch i φ hφ S T hS hST hT hnb V hSV hstar hV τ F hF σ
  · intro he
    let G := sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F
    let hG := sosSmallLocality_copiedFamily_separated i φ hφ S T hS hST hT hnb
      V hSV hstar hV τ F hF
    let f := sosSmallLocality_surfaceSpin φ
    let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
    have hinj := sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV
    have hmem := sosSmallLocality_mem_copiedFamily i φ hφ S T hS hST hT hnb
      V hSV hstar hV τ F
    constructor
    · intro a ha c hc
      let d := sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ a
      have hd : d ∈ G := (hmem d).mpr ⟨a, ha, rfl⟩
      have hq : axisPlanePoint i c ∈ axisSupportLift i d.support :=
        ⟨axisPlanePoint i c, hc, rfl⟩
      have hbV : c ∈ axisPlanePoint i ⁻¹' V := by
        obtain ⟨x, hx, heq⟩ := sosSmallLocality_lifted_pair_support_subset φ S i a.1 τ hc
        change axisPlanePoint i c ∈ V
        rw [← heq]
        exact hSV hx
      have hh := (congrFun he c).symm.trans
        (combineAxisDefectFamily_eq_on_support G hG d hd c hq)
      change (LocalCopy.copy π f S σ).1 (π c) = (LocalCopy.copy π f S a.1).1 (π c) at hh
      rwa [LocalCopy.copy_on_neighborhood π f S hSV hinj σ hbV,
        LocalCopy.copy_on_neighborhood π f S hSV hinj a.1 hbV] at hh
    · intro c hc
      by_cases hcs : c ∈ S
      · have hoff : ∀ d ∈ G, axisPlanePoint i c ∉ axisSupportLift i d.support := by
          intro d hd hq
          obtain ⟨a, ha, rfl⟩ := (hmem d).mp hd
          obtain ⟨v, hv, hvc⟩ := hq
          have hvV : v ∈ V := by
            obtain ⟨x, hx, rfl⟩ := sosSmallLocality_lifted_pair_support_subset φ S i a.1 τ hv
            exact hSV hx
          have hvc' : v = axisPlanePoint i c := hV hvV (hSV hcs) hvc
          exact hc a ha (hvc' ▸ hv)
        have hh := (congrFun he c).symm.trans
          (combineAxisDefectFamily_eq_off_support G hG c hoff)
        change (LocalCopy.copy π f S σ).1 (π c) = (LocalCopy.copy π f S τ).1 (π c) at hh
        rwa [LocalCopy.copy_on_patch π f S (hT.mono hST) σ hcs,
          LocalCopy.copy_on_patch π f S (hT.mono hST) τ hcs] at hh
      · exact (σ.2 c hcs).trans (τ.2 c hcs).symm

end Geometry

end
end TiltedIsing.Impl.Sos
end

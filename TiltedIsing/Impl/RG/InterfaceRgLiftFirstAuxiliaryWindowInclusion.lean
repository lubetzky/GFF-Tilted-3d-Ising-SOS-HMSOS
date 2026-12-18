-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTorusWindowGas
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLabelEligibility
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryMarkedBlockCopy

/-! # Ambient normalized terms are supported on the anchored window carrier -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
local notation "G" => auxiliaryLiftFirstTorusWindowGas U hn M P root
local notation "K" => auxiliaryLiftFirstNormalizedGasData U s₀
local notation "f" => auxiliaryLiftFirstWindowBlockEmbedding U hn M P
local notation "label" => auxiliaryLiftFirstWindowMarkLabel U hn M P root
local notation "decoration" => auxiliaryLiftFirstWindowMarkDecoration U hn M P root

private theorem windowMarkLabel_injective : Function.Injective label := by
  rintro (⟨x, p⟩ | x) (⟨y, q⟩ | y) he
  · obtain rfl : x = y := Subtype.ext (congrArg Sigma.fst (Sum.inl.inj he))
    have h : p = q := by simpa using Sum.inl.inj he
    rw [h]
  · cases he
  · cases he
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))

private theorem windowMarkDecoration_injective (m : (G 0).Lab) : Function.Injective (decoration m) := by
  rcases m with r | x
  · rintro ⟨⟩ ⟨⟩ _
    rfl
  · intro A B h
    apply Subtype.ext
    exact (Finset.mapEmbedding f).injective (congrArg Subtype.val h)

/-- The ambient object of each block or decorated mark of the window. -/
def auxiliaryLiftFirstWindowObjectEmbedding (t : ℝ) : (G t).Obj ↪ (K t).Obj :=
  (f).sumMap ((⟨label, by exact windowMarkLabel_injective U hn M P root⟩ :
      (G t).Lab ↪ (K t).Lab).sigmaMap
    (fun m => ⟨decoration m, by exact windowMarkDecoration_injective U hn M P root m⟩))

private theorem connectedWindow_rebase {A B : InterfaceMatchingSector} (h : A = B)
    (Q : TorusPartialMatching (diagonalLattice A.n A.Θ₁ A.Θ₂)) :
    let QB := cast (congrArg (fun S : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) h) Q
    ((quotientHoneycomb _).induce Q.support).Connected →
      ((quotientHoneycomb _).induce QB.support).Connected := by
  subst B
  exact id

private theorem blockWindow_of_cast {A B : InterfaceMatchingSector} (h : A = B)
    (X : AuxiliaryLiftFirstNormalizedBlock A)
    (P : TorusPartialMatching (diagonalLattice B.n B.Θ₁ B.Θ₂)) :
    let Q := cast (congrArg (fun S : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) h.symm) P
    let Y := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) X
    auxiliaryLiftFirstTriangleWindow X.val ⊆ Q.liftSupport →
      auxiliaryLiftFirstTriangleWindow Y.val ⊆ P.liftSupport := by
  subst B
  exact id

/-- Every object of a valid ambient term contained in the torus window is
the image of a window object. Validity ensures that an interaction
decoration's required blocks are among the same term's objects. -/
theorem auxiliaryLiftFirstWindowObjectEmbedding_support (t : ℝ)
    (g : (K t).Config) (hv : (K t).Valid g) :
    let S := U.sectorEquiv s₀
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) P
    (hP : ((quotientHoneycomb _).induce P.support).Connected) →
    (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆
      Q.support →
    (↑g.support : Set (K t).Obj) ⊆ Set.range (auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t) := by
  intro S Q hP hW
  let h := U.sectorEquiv.apply_symm_apply S₀
  have connected : ((quotientHoneycomb _).induce Q.support).Connected :=
    connectedWindow_rebase h.symm P hP
  have block (B : (K t).Comp) (hB : Sum.inl B ∈ g.support) : B ∈ Set.range f := by
    let B' := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) B
    have hB' : auxiliaryLiftFirstTriangleWindow B'.val ⊆ P.liftSupport := by
      exact blockWindow_of_cast h B P
        (auxiliaryLiftFirstGas_historyBlock_window_subset U s₀ t g B hB Q hW)
    refine ⟨⟨B', hB'⟩, ?_⟩
    exact (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h.symm)).apply_symm_apply B
  intro o ho
  rcases o with B | ⟨m, k⟩
  · obtain ⟨C, hC⟩ := block B ho
    exact ⟨.inl C, congrArg Sum.inl hC⟩
  · let x := m.elim (fun r => r.1) id
    have hx : ∃ d : diagonalLattice n a b,
        interfaceTranslateHexSet d.val (U.projectedCarrier (some s₀) x) ⊆ P.liftComponent root := by
      -- The diagonal data are transported together with the partial matching.
      let Λ (D : InterfaceMatchingSector) := diagonalLattice D.n D.Θ₁ D.Θ₂
      have rebase {A B : InterfaceMatchingSector} (h : A = B)
          (P : TorusPartialMatching (Λ B)) (root : P.liftSupport)
          (C : Set HexVertex) :
          let Q := cast (congrArg (fun D => TorusPartialMatching (Λ D)) h.symm) P
          ∃ r : Q.liftSupport, (∃ d : Λ A, interfaceTranslateHexSet d.val C ⊆ Q.liftComponent r) →
            ∃ d : Λ B, interfaceTranslateHexSet d.val C ⊆ P.liftComponent root := by
        subst A
        exact ⟨root, id⟩
      obtain ⟨r, hr⟩ := rebase h P root (U.projectedCarrier (some s₀) x)
      exact hr (auxiliaryLiftFirstGas_supportedLabelOverPattern U s₀ t g ⟨m, k⟩ ho Q connected r hW)
    rcases m with a | a
    · cases k
      exact ⟨.inr ⟨.inl ⟨⟨a.1, hx⟩, a.2⟩, PUnit.unit⟩, rfl⟩
    · let J := k.val.preimage f (f).injective.injOn
      have hJ : J.map f = k.val := by
        ext B
        rw [Finset.mem_map]
        constructor
        · rintro ⟨A, hA, rfl⟩
          exact Finset.mem_preimage.mp hA
        · intro hB
          obtain ⟨A, rfl⟩ := block B (Finsupp.mem_support_iff.mpr
            (hv.2.2 ⟨.inr a, k⟩ (Finsupp.mem_support_iff.mp ho) B hB))
          exact ⟨A, Finset.mem_preimage.mpr hB, rfl⟩
      let k' : (G t).Mk (.inr ⟨a, hx⟩) := ⟨J, hJ.symm ▸ k.property⟩
      have hd : decoration (.inr ⟨a, hx⟩) k' = k := Subtype.ext hJ
      exact ⟨.inr ⟨.inr ⟨a, hx⟩, k'⟩, congrArg (fun d => (Sum.inr ⟨.inr a, d⟩ : (K t).Obj)) hd⟩

end
end TiltedIsing.Impl.RG

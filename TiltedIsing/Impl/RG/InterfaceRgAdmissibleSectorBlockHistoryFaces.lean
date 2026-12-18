-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryProjection
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Oriented faces of the actual copied history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- On every bond meeting the common lift, the oriented face test is
the same on the two references and on each of the three actual copied
stages. The test includes the occupied-side label (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_faces
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    let agrees (σ τ : Cube → Bool) := ∀ f : OrientedReferenceFace,
      (∃ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) →
        ((interfaceTranslateBond (-A) f.1, f.2) ∈ orientedReferenceFaces σ ↔
          (interfaceTranslateBond (-D) f.1, f.2) ∈ orientedReferenceFaces τ)
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      (quotientHex Λ '' projectCubeSet {c | T c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.lower.intermediate c ≠ auxiliaryReference N₀ c}) ∧
      (quotientHex Λ '' projectCubeSet {c | S c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.lower.finalSurface c ≠ auxiliaryReference N₀ c}) ∧
      (quotientHex Λ '' projectCubeSet {c | I c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.interface c ≠ auxiliaryReference N₀ c}) ∧
      agrees φ (auxiliaryReference N₀) ∧
      agrees T X.history.lower.intermediate ∧
      agrees S X.history.lower.finalSurface ∧
      agrees I X.history.interface := by
  intro N₀ N' a b A D W T S I φ agrees
  obtain ⟨X, hcopy, hT, hS, hI, hE, hpT, hpS, hpI⟩ :=
    auxiliaryGas_historyBlock_copy_projection U s h₃M t g B hB P hP root hM hWin N hTiles hN height
  have translateCompare {σ τ : Cube → Bool}
      (h : ∀ c, MeetsW W c → σ (c - A) = τ (c - D)) : agrees σ τ := by
    rintro ⟨⟨c, i⟩, tag⟩ ⟨v, hv, hvW⟩
    obtain ⟨k, hk⟩ := face_mem_hexTri c i v hv
    obtain ⟨j, hj⟩ := face_mem_hexTri_succ c i v hv
    have hbase := h c ⟨k, hk ▸ hvW⟩
    have hnext := h (c + TiltedIsing.unitVec i) ⟨j, hj ▸ hvW⟩
    have hAeq : c - A + TiltedIsing.unitVec i = c + TiltedIsing.unitVec i - A := by abel
    have hDeq : c - D + TiltedIsing.unitVec i = c + TiltedIsing.unitVec i - D := by abel
    change σ (c - A) ≠ σ (c - A + TiltedIsing.unitVec i) ∧ σ (c - A) = tag ↔
      τ (c - D) ≠ τ (c - D + TiltedIsing.unitVec i) ∧ τ (c - D) = tag
    rw [hAeq, hDeq, hbase, hnext]
  exact ⟨X, hcopy, hT, hS, hI, hE, hpT, hpS, hpI,
    translateCompare (auxiliaryRootedReference_spin_eq_of_meets (S₀).planeMatching N' P hM hN root height),
    translateCompare (fun c hc => (hcopy c hc).1.symm),
    translateCompare (fun c hc => (hcopy c hc).2.1.symm),
    translateCompare (fun c hc => (hcopy c hc).2.2.symm)⟩

end TiltedIsing.Impl.RG

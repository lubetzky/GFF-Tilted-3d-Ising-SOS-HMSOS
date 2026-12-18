-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockNoBubble
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockEnds
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds

/-! # The copied third inverse stage on an active auxiliary cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The periodized changed cubes determine a copied stage spin at every cube. -/
theorem auxiliaryStageCopy_eq_of_support {L : AddSubgroup HexCoord}
    (N : PeriodicHoneycombMatching L) (W : Set HexVertex) (A D : Cube)
    (φ σ τ τ' : Cube → Bool)
    (h : AuxiliaryStageCopySupport N W A D φ σ τ)
    (h' : AuxiliaryStageCopySupport N W A D φ σ τ') : τ = τ' := by
  funext x
  have he := (h (x + D)).trans (h' (x + D)).symm
  rw [add_sub_cancel_right] at he
  cases hn : matchingSurface N x <;> cases ht : τ x <;> cases ht' : τ' x <;> simp_all

private theorem spinPath_with_initial {I : Cube → Bool} {s : Bool} {x e : Cube}
    (hs : I x = s)
    (h : Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ I v = s) x e) :
    Relation.ReflTransGen (fun u v => I u = s ∧ I v = s ∧ TiltedIsing.StarAdj u v) x e ∧ I e = s := by
  induction h with
  | refl => exact ⟨.refl, hs⟩
  | tail _ h ih => exact ⟨ih.1.tail ⟨ih.2, h.2, h.1⟩, h.2⟩

private theorem planeNoBubble_of_reaches_tails {I : Cube → Bool}
    (hends : HasVerticalEnds I)
    (h : ∀ x, ∃ e, Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ I v = I x) x e ∧
      InterfaceColumnTail I e) : PlaneNoBubble I := by
  refine ⟨hends, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, hp, ht⟩ := h x
    rw [hx] at hp
    obtain ⟨hp', he⟩ := spinPath_with_initial hx hp
    obtain ⟨l, hl, htail⟩ := ht.1 he
    exact ⟨e, hp', (e.1, e.2.1), l, rfl, rfl, hl, htail⟩
  · intro x hx
    obtain ⟨e, hp, ht⟩ := h x
    rw [hx] at hp
    obtain ⟨hp', he⟩ := spinPath_with_initial hx hp
    obtain ⟨r, hr, htail⟩ := ht.2 he
    exact ⟨e, hp', (e.1, e.2.1), r, rfl, rfl, hr, htail⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The actual copied third inverse stage on an active matching cylinder is
bubble-free and sorts back to the copied lower graph. Both stages have
vertical ends. The change relation records precisely the original changes
placed on the common lift and extended periodically (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_cylInterface_with_support
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylSurface (matchingPeriodHom N') S' ∧ CylInterface (matchingPeriodHom N') I' ∧
      AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N' d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      AuxiliaryStageCopySupport N' W (a, a, a) (b, b, b) (auxiliaryReference S₀) S S' ∧
      AuxiliaryStageCopySupport N' W (a, a, a) (b, b, b) (auxiliaryReference S₀) I I' := by
  intro N' a b W S I
  obtain ⟨S', I', hS', hI', horder, hcopy, hchanges, hSdiff, hIdiff, htail⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_reaches_tails U s B P hP root hM hW N' hN height
  have transported {L L' : AddSubgroup HexCoord} (e : L = L')
      (M : PeriodicHoneycombMatching L) (hno : CylNoVerticalPeriod (matchingPeriodHom M))
      (hends : HasVerticalEnds (matchingSurface M)) :
      CylNoVerticalPeriod (matchingPeriodHom (e ▸ M)) ∧ HasVerticalEnds (matchingSurface (e ▸ M)) := by
    cases e
    exact ⟨hno, hends⟩
  obtain ⟨hNno, hNends⟩ := transported hL N.planeMatching
    (cylNoVerticalPeriod_auxiliary N h₃N) (auxiliaryReference_hasVerticalEnds N h₃N)
  have hSe := auxiliaryNormalizedBlock_stage_verticalEnds_of_copySupport U s B P hP root hM N' hN
    h₃M hNno hNends S S' (Or.inr (Or.inl rfl)) (a, a, a) (b, b, b) hSdiff
  have hIe := auxiliaryNormalizedBlock_stage_verticalEnds_of_copySupport U s B P hP root hM N' hN
    h₃M hNno hNends I I' (Or.inr (Or.inr rfl)) (a, a, a) (b, b, b) hIdiff
  refine ⟨S', I', ⟨hS', hSe⟩, ⟨hI', planeNoBubble_of_reaches_tails hIe htail⟩, horder, ?_, hcopy, hchanges, hSdiff, hIdiff⟩
  obtain ⟨S'', I'', _, _, _, _, _, hSdiff', hIdiff', hsort⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_sorts_on_changedColumns U s B P hP root hM hW N' hN height
  have hS'' := auxiliaryStageCopy_eq_of_support N' W (a, a, a) (b, b, b) (auxiliaryReference S₀) S S'' S'
    hSdiff' hSdiff
  have hI'' := auxiliaryStageCopy_eq_of_support N' W (a, a, a) (b, b, b) (auxiliaryReference S₀) I I'' I'
    hIdiff' hIdiff
  rw [hS'', hI''] at hsort
  funext x
  by_cases hc : ∃ y, squareOfCube x = squareOfCube y ∧ I' y ≠ S' y
  · obtain ⟨y, hy, hd⟩ := hc
    exact hsort x y hy hd
  have hf : fiber 2 I' x = fiber 2 S' x := by
    funext z
    exact not_ne_iff.mp (fun hn => hc ⟨(x.1, x.2.1, z), rfl, hn⟩)
  change sorted (fiber 2 I' x) x.2.2 = S' x
  rw [hf]
  exact congrFun (tetris_eq_self_of_antitone 2 S' (hasFiberEndsTwo_iff.mpr hSe) horder) x

/-- The copied third stage is a bubble-free inverse sort on the destination cylinder. -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_cylInterface
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylSurface (matchingPeriodHom N') S' ∧ CylInterface (matchingPeriodHom N') I' ∧
      AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N' d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) := by
  obtain ⟨S', I', hS, hI, horder, hsort, hcopy, hchanges, _, _⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_cylInterface_with_support
      U s B P hP root hM hW N hL hN h₃M h₃N height
  exact ⟨S', I', hS, hI, horder, hsort, hcopy, hchanges⟩

end
end TiltedIsing.Impl.RG

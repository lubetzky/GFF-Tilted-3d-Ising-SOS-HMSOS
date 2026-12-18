-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryVerticalSorting
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryNoBubble
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnds
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # An admissible inverse vertical step for the lift-first copy -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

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

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)

local notation "Λ" => diagonalLattice S₀.n S₀.Θ₁ S₀.Θ₂

/-- The actual copied third inverse stage on an active matching cylinder is
bubble-free and sorts back to the copied lower graph. Both stages have
vertical ends. The change relation records precisely the original changes
placed on the common lift and extended periodically (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_thirdStageCopy_cylInterface
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let W := P.liftComponent root
    let S := X.history.lower.finalSurface
    let I := X.history.interface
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
    auxiliaryLiftFirst_thirdStageCopy_reaches_tails X P hP root hM hW N' hN height
  have transported {L L' : AddSubgroup HexCoord} (e : L = L')
      (M : PeriodicHoneycombMatching L) (hno : CylNoVerticalPeriod (matchingPeriodHom M))
      (hends : HasVerticalEnds (matchingSurface M)) :
      CylNoVerticalPeriod (matchingPeriodHom (e ▸ M)) ∧ HasVerticalEnds (matchingSurface (e ▸ M)) := by
    cases e
    exact ⟨hno, hends⟩
  obtain ⟨hNno, hNends⟩ := transported hL N.planeMatching
    (cylNoVerticalPeriod_auxiliary N h₃N) (auxiliaryReference_hasVerticalEnds N h₃N)
  have hSe := auxiliaryLiftFirst_stage_verticalEnds_of_copySupport X P hP root hM N' hN
    h₃M hNno hNends S S' (Or.inr (Or.inl rfl)) (a, a, a) (b, b, b) hSdiff
  have hIe := auxiliaryLiftFirst_stage_verticalEnds_of_copySupport X P hP root hM N' hN
    h₃M hNno hNends I I' (Or.inr (Or.inr rfl)) (a, a, a) (b, b, b) hIdiff
  refine ⟨S', I', ⟨hS', hSe⟩, ⟨hI', planeNoBubble_of_reaches_tails hIe htail⟩, horder, ?_, hcopy, hchanges, hSdiff, hIdiff⟩
  obtain ⟨S'', I'', _, _, _, _, _, hSdiff', hIdiff', hsort⟩ :=
    auxiliaryLiftFirst_thirdStageCopy_sorts_on_changedColumns X P hP root hM hW N' hN height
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

end TiltedIsing.Impl.RG

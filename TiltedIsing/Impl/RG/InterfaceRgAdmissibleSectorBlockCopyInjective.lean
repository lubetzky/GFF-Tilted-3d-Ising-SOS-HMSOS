-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryCopy
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback

/-! # Injective copying of actual blocks on a common pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- An actual normalized block in a connected pattern is determined by
its interface spins on the anchored cubes of the pattern lift. Every
changed cube has such a representative, even for a winding block
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_eq_of_interface_eq_on_lift
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (B C : AuxiliaryNormalizedBlock S₀)
    (hB : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (hC : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s C) ⊆ P.support)
    (a : ℤ)
    (h : ∀ c, IsWCube (P.liftComponent root) c →
      B.val.history.interface (c - (a, a, a)) = C.val.history.interface (c - (a, a, a))) :
    B = C := by
  apply Subtype.ext
  apply auxiliaryHistory_interface_injective S₀
  funext x
  by_contra hne
  let φ := auxiliaryReference S₀
  let I := B.val.history.interface
  let J := C.val.history.interface
  let G := auxiliaryPeriodMap S₀
  change I x ≠ J x at hne
  have hlift : ∃ d : Λ, IsWCube (P.liftComponent root) (x + G d + (a, a, a)) := by
    by_cases hIx : I x = φ x
    · exact auxiliaryNormalizedBlock_stageChange_lifts U s C P hP root hC
        J (Or.inr (Or.inr rfl)) x (fun hJ => hne (hIx.trans hJ.symm)) a
    · exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hB
        I (Or.inr (Or.inr rfl)) x hIx a
  obtain ⟨d, hd⟩ := hlift
  have he := h _ hd
  change I (x + G d + (a, a, a) - (a, a, a)) = J (x + G d + (a, a, a) - (a, a, a)) at he
  rw [add_sub_cancel_right] at he
  exact hne ((B.val.history.interfaceAdmissible.1 d x).symm.trans
    (he.trans (C.val.history.interfaceAdmissible.1 d x)))

/-- Copying actual normalized blocks into a containing active matching is
injective on histories, with all three stage spins preserved on the
common lift (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_historyCopy_exists_injective
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N₀.planeMatching root.val.1
    let Blocks := {B : AuxiliaryNormalizedBlock S₀ //
      auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support}
    ∃ copy : Blocks → AuxiliaryInterfaceHistory N₀, Function.Injective copy ∧
      ∀ (B : Blocks) c, MeetsW (P.liftComponent root) c →
        (copy B).history.lower.intermediate (c - (b, b, b)) =
          B.val.val.history.lower.intermediate (c - (a, a, a)) ∧
        (copy B).history.lower.finalSurface (c - (b, b, b)) =
          B.val.val.history.lower.finalSurface (c - (a, a, a)) ∧
        (copy B).history.interface (c - (b, b, b)) =
          B.val.val.history.interface (c - (a, a, a)) := by
  intro N₀ a b Blocks
  have hcopy (B : Blocks) := auxiliaryNormalizedBlock_historyCopy U s B.val P hP root hM B.property
    N hN h₃M h₃N height
  let copy (B : Blocks) : AuxiliaryInterfaceHistory N₀ := (hcopy B).choose
  refine ⟨copy, ?_, fun B => (hcopy B).choose_spec.1⟩
  intro B C he
  apply Subtype.ext
  apply auxiliaryNormalizedBlock_eq_of_interface_eq_on_lift U s P hP root B.val C.val
    B.property C.property a
  intro c hc
  have hB := ((hcopy B).choose_spec.1 c ⟨0, hc 0⟩).2.2
  have hC := ((hcopy C).choose_spec.1 c ⟨0, hc 0⟩).2.2
  change (copy B).history.interface (c - (b, b, b)) = _ at hB
  rw [he] at hB
  exact hB.symm.trans hC

end TiltedIsing.Impl.RG

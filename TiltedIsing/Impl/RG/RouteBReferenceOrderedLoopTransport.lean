-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedLoop
public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
public import TiltedIsing.Impl.Reference.PlaneWordPermute

/-! # Transport of sourced loop integrals through the ordered lattice words -/

public section

open scoped BigOperators
open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Connectivity of the actual lattice family agrees with connectivity on the sorted plane
cut after exchanging the fast blocks and transporting the matching. -/
theorem routeB_orderedMatching_connected_iff
    {r q f Q F : ℕ} (hq : q = Q) (hf : f = F)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (B : GaussianOccurrenceFamily (Fin (r+1)) (Q+Q+F))
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length))
    (b w σ : Equiv.Perm (Fin Q)) (p : Equiv.Perm (Fin F))
    (hA : HEq (permuteWords A π) (exchangedFamily (relabelledFamily B b w p))) :
    let τ := (finCongr hq).symm.permCongr (((wickRelabel b w).symm σ)⁻¹)
    ((diracWickContractionGraph A.blackVertex A.whiteVertex τ).reachableSetoid = ⊤) ↔
      (diracWickContractionGraph B.blackVertex B.whiteVertex σ).reachableSetoid = ⊤ := by
  subst Q F
  have hA := eq_of_heq hA
  let σ' := ((wickRelabel b w).symm σ)⁻¹
  change ((diracWickContractionGraph (permuteWords A π).blackVertex
    (permuteWords A π).whiteVertex σ').reachableSetoid = ⊤) ↔ _
  rw [hA, diracWickContractionGraph_exchanged]
  simp only [σ', inv_inv, show (relabelledFamily B b w p).blackVertex = B.blackVertex ∘ b
      from funext (relabelledFamily_blackVertex B b w p),
    show (relabelledFamily B b w p).whiteVertex = B.whiteVertex ∘ w
      from funext (relabelledFamily_whiteVertex B b w p),
    diracWickContractionGraph_relabel, Equiv.apply_symm_apply]

/-- The source charge is attached to the vertex. Transporting the slot counts and reordering
the field words leaves the connected loop integral unchanged when each new word is read back
in its original order. -/
theorem routeB_orderedLoop_eq_of_permuteWords_heq
    {r q f Q F : ℕ} (hq : q = Q) (hf : f = F)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (A' : GaussianOccurrenceFamily (Fin (r+1)) (Q+Q+F))
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length))
    (hA : HEq (permuteWords A π) A') (d : Fin (r+1) → ℕ)
    (hd : ∀ v, (A.words v).length = d v+2) (hd' : ∀ v, (A'.words v).length = d v+2)
    (σ' : Equiv.Perm (Fin Q)) (ω' : Fin Q → Fin 2)
    (α' : Fin F → Fin 4) (u' : Fin F → ℝ × ℝ)
    (p₀ : Fin 2 → ℝ × ℝ) (sourceCharge : Fin (r+1) → ReferenceSamplingPlane)
    (line : Fin 2 → ReferenceSamplingPlane → ℂ)
    (leaf : ∀ v, (Fin (d v+2) → Fin 4) → (Fin (d v+2) → ℝ × ℝ) → ℂ)
    (hc' : (diracWickContractionGraph A'.blackVertex A'.whiteVertex σ').reachableSetoid = ⊤) :
    let eq := finCongr hq
    let ef := finCongr hf
    let σ := eq.symm.permCongr σ'
    let ω := ω' ∘ eq
    let α := α' ∘ ef
    let u := u' ∘ ef
    ∃ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤,
      let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
      let G' := diracWickConnectedIncidence 0 A'.blackVertex A'.whiteVertex σ' hc'
      let charge := A.wickCenterCharges σ p₀ ω α u + sourceCharge
      let charge' := A'.wickCenterCharges σ' p₀ ω' α' u' + sourceCharge
      (∫ k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        let mm := G.routeMomenta charge k
        (∏ i, line (ω i) (mm i)) * ∏ v,
          let slot (l : Fin (d v+2)) := A.routedSlotsEquiv d hd ⟨v,l⟩
          leaf v (routedSlotLabels σ ω α ∘ slot)
            (routedSlotMomenta σ (referenceWickAngularMomentum ∘ mm) u ∘ slot)) =
      ∫ k : {i : Fin Q // i ∉ Set.range G'.parentLine} → ReferenceSamplingPlane,
        let mm := G'.routeMomenta charge' k
        (∏ i, line (ω' i) (mm i)) * ∏ v,
          let slot (l : Fin (d v+2)) :=
            A'.routedSlotsEquiv d hd' ⟨v,(wordPosPerm π d hd v).symm l⟩
          leaf v (routedSlotLabels σ' ω' α' ∘ slot)
            (routedSlotMomenta σ' (referenceWickAngularMomentum ∘ mm) u' ∘ slot) := by
  subst Q F
  have hA := eq_of_heq hA
  subst A'
  have hcharge := funext (wickCenterCharges_permuteWords A π σ' p₀ ω' α' u')
  have hslot (v : Fin (r+1)) (l : Fin (d v+2)) :
      (permuteWords A π).routedSlotsEquiv d hd' ⟨v,(wordPosPerm π d hd v).symm l⟩ =
        A.routedSlotsEquiv d hd ⟨v,l⟩ := by
    rw [routedSlotsEquiv_permuteWords, Equiv.apply_symm_apply]
  change ∃ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ').reachableSetoid = ⊤, _
  refine ⟨hc', ?_⟩
  simp only [hcharge, hslot, Function.comp_def]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

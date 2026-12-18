-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrderedLoopTransport
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedCharge
public import TiltedIsing.Impl.Reference.PlaneDatumTransfer

/-! # The sourced lattice loop on the reversed retained matching -/

public section

open scoped BigOperators
open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The loop on the original lattice words uses the retained charge and the ordered
child slots of the reversed plane cut. The local field permutation reads each child
in its plane order and leaves the ordered sources fixed. -/
theorem routeB_orderedLoop_eq_retainedMatching
    {r q f Q F m : ℕ} (hq : q = Q) (hf : f = F) {src : Fin (r+1) → ℕ}
    (d : Fin (r+1) → ℕ) (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (B : GaussianOccurrenceFamily (Fin (r+1)) (Q+Q+F))
    (pick : Fin Q ⊕ (Fin Q ⊕ Fin F) ≃ Σ v, Fin (d v+2))
    (hwords : ∀ v, B.words v = List.ofFn (fun l => slotEnum Q F (pick.symm ⟨v,l⟩)))
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length)) (hd : ∀ v, (A.words v).length = d v+2)
    (slot : Fin m → Σ v, Fin (src v)) (b w σ : Equiv.Perm (Fin Q)) (p : Equiv.Perm (Fin F))
    (hA : HEq (permuteWords A π) (exchangedFamily (relabelledFamily B b w p)))
    (hc : (diracWickContractionGraph B.blackVertex B.whiteVertex σ).reachableSetoid = ⊤)
    (ω : Fin Q → Fin 2) (α : Fin F → Fin 4) (u : Fin F → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (p₀ : Fin 2 → ℝ × ℝ) (line : Fin 2 → ReferenceSamplingPlane → ℂ)
    (leaf : ∀ v, (Fin (d v+2) → Fin 4) → (Fin (d v+2) → ℝ × ℝ) → ℂ) :
    let B' := exchangedFamily (relabelledFamily B b w p)
    let pick' := exchangedPick (relabelPick pick b w p)
    let τ := ((wickRelabel b w).symm σ)⁻¹
    let ω' := ω ∘ (σ.trans b.symm).symm
    let τ₀ := (finCongr hq).symm.permCongr τ
    let ω₀ := ω' ∘ finCongr hq
    let α₀ := (α ∘ p) ∘ finCongr hf
    let u₀ := (u ∘ p) ∘ finCongr hf
    let κ : Fin F ⊕ Fin m → ReferenceSamplingPlane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    let a := retainedCharge (retainedVertex pick slot) κ
    let extra (v : Fin (r+1)) :=
      referenceWickCenterMomentum (∑ l, if (slot l).1 = v then η l else 0)
    (∀ v, ∑ l, referenceFlavorCharge
      (routedSlotLabels τ ω' (α ∘ p) (slotEnum Q F (pick'.symm ⟨v,l⟩))) = 0) →
    ∃ (h₀ : (diracWickContractionGraph A.blackVertex A.whiteVertex τ₀).reachableSetoid = ⊤)
      (h₁ : (diracWickContractionGraph B'.blackVertex B'.whiteVertex τ).reachableSetoid = ⊤),
      let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex τ₀ h₀
      let H := diracWickConnectedIncidence 0 B'.blackVertex B'.whiteVertex τ h₁
      (∫ k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        let mm := G.routeMomenta (A.wickCenterCharges τ₀ p₀ ω₀ α₀ u₀ + extra) k
        (∏ i, line (ω₀ i) (mm i)) * ∏ v,
          let s (l : Fin (d v+2)) := A.routedSlotsEquiv d hd ⟨v,l⟩
          leaf v (routedSlotLabels τ₀ ω₀ α₀ ∘ s)
            (routedSlotMomenta τ₀ (referenceWickAngularMomentum ∘ mm) u₀ ∘ s)) =
      ∫ k : {i : Fin Q // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane,
        let mm := H.routeMomenta a k
        (∏ i, line (ω' i) (mm i)) * ∏ v,
          let s (l : Fin (d v+2)) :=
            slotEnum Q F (pick'.symm ⟨v,(wordPosPerm π d hd v).symm l⟩)
          leaf v (routedSlotLabels τ ω' (α ∘ p) ∘ s)
            (routedSlotMomenta τ (referenceWickAngularMomentum ∘ mm) (u ∘ p) ∘ s) := by
  intro B' pick' τ ω' τ₀ ω₀ α₀ u₀ κ a extra hNeutral
  have h₀ : (diracWickContractionGraph A.blackVertex A.whiteVertex τ₀).reachableSetoid = ⊤ :=
    (routeB_orderedMatching_connected_iff hq hf A B π b w σ p hA).2 hc
  have h₁ : (diracWickContractionGraph B'.blackVertex B'.whiteVertex τ).reachableSetoid = ⊤ := by
    obtain ⟨h, _⟩ := retainedMatching_integral_reverse B b w p σ 0 0 hc
      (fun _ => 0) (by simp) (fun _ => 0)
    exact h
  refine ⟨h₀, h₁, ?_⟩
  intro G H
  have hWords' (v : Fin (r+1)) :
      B'.words v = List.ofFn (fun l => slotEnum Q F (pick'.symm ⟨v,l⟩)) :=
    exchanged_words _ _ (relabelledFamily_words B pick hwords b w p) v
  have hd' (v : Fin (r+1)) : (B'.words v).length = d v+2 := by rw [hWords', List.length_ofFn]
  have hRead (v : Fin (r+1)) (l : Fin (d v+2)) :
      (B'.words v).get (Fin.cast (hd' v).symm l) = slotEnum Q F (pick'.symm ⟨v,l⟩) := by
    have h := congrArg (fun L : List (Fin (Q+Q+F)) => L[l.val]?) (hWords' v)
    have hl : l.val < (B'.words v).length := (Fin.cast (hd' v).symm l).isLt
    simpa only [List.getElem?_eq_getElem hl,
      List.getElem?_ofFn, l.isLt, dite_true, Option.some.injEq, List.get_eq_getElem,
      Fin.val_cast] using h
  have hNeutral' (v : Fin (r+1)) :
      ∑ l, referenceFlavorCharge (routedSlotLabels τ ω' (α ∘ p) ((B'.words v).get l)) = 0 := by
    rw [← hNeutral v]
    exact Fintype.sum_equiv (finCongr (hd' v)) _ _ fun l => by
      have h := hRead v (Fin.cast (hd' v) l)
      rw [Fin.cast_cast, Fin.cast_eq_self] at h
      rw [h]
      rfl
  have ha : a = B'.wickCenterCharges τ p₀ ω' (α ∘ p) (u ∘ p) + extra :=
    routeB_retainedMatching_charge_eq_of_orderedWords B' pick slot b w σ p p₀ ω α u η
      (fun v => (hd' v).symm) (fun _ => Equiv.refl _) hRead hNeutral'
  obtain ⟨_, hLoop⟩ := routeB_orderedLoop_eq_of_permuteWords_heq hq hf A B' π hA d hd hd'
    τ ω' (α ∘ p) (u ∘ p) p₀ extra line leaf h₁
  rw [ha]
  have hSlot (v : Fin (r+1)) (l : Fin (d v+2)) :
      B'.routedSlotsEquiv d hd' ⟨v,l⟩ = slotEnum Q F (pick'.symm ⟨v,l⟩) :=
    hRead v l
  simp only [hSlot] at hLoop
  exact hLoop

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

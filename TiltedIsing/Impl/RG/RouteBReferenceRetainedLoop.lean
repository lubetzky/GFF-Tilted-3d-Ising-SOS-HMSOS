-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLoopCoordinates
public import TiltedIsing.Impl.Reference.PlaneInputPhase
public import TiltedIsing.Impl.Reference.PlaneOrientation
public import TiltedIsing.Impl.Reference.PlaneRelabel
import Mathlib.Tactic

/-! # Routed momenta of an exchanged retained matching -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem inverseRelabel_line {q : ℕ} (b w σ : Equiv.Perm (Fin q)) (i : Fin q) :
    ((wickRelabel b w).symm σ) (w.symm i) = b.symm (σ i) := by
  have h := wickRelabel_apply b w ((wickRelabel b w).symm σ) (w.symm i)
  simp only [Equiv.apply_symm_apply] at h
  exact b.injective (by simpa only [Equiv.apply_symm_apply] using h.symm)

private theorem exchangedMatching_line {q : ℕ} (b w σ : Equiv.Perm (Fin q)) (i : Fin q) :
    ((wickRelabel b w).symm σ)⁻¹ (b.symm (σ i)) = w.symm i :=
  ((wickRelabel b w).symm σ).injective (by simp [inverseRelabel_line])

/-- Invert the matching after undoing the block relabelling. Each reversed fast line then
has the original vertex pair in reverse order, so the loop measure transport applies to
the two actual Wick incidences. -/
theorem retainedMatching_integral_reverse
    {r q t : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin t))
    (σ : Equiv.Perm (Fin q)) (root root' : Fin (r+1))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (a : Fin (r+1) → ReferenceSamplingPlane) (ha : ∑ v, a v = 0)
    (F : (Fin q → ReferenceSamplingPlane) → ℂ) :
    let A' := exchangedFamily (relabelledFamily A b w p)
    let σ' := ((wickRelabel b w).symm σ)⁻¹
    let e := σ.trans b.symm
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    ∃ hc' : (diracWickContractionGraph A'.blackVertex A'.whiteVertex σ').reachableSetoid = ⊤,
      let H := diracWickConnectedIncidence root' A'.blackVertex A'.whiteVertex σ' hc'
      (∫ k : {i : Fin q // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane,
        F (H.routeMomenta a k)) =
        ∫ k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          F (fun i => -G.routeMomenta a k (e.symm i)) := by
  intro A' σ' e G
  have hc' : (diracWickContractionGraph A'.blackVertex A'.whiteVertex σ').reachableSetoid = ⊤ := by
    change (diracWickContractionGraph (exchangedFamily (relabelledFamily A b w p)).blackVertex
      (exchangedFamily (relabelledFamily A b w p)).whiteVertex
      ((wickRelabel b w).symm σ)⁻¹).reachableSetoid = ⊤
    rw [diracWickContractionGraph_exchanged]
    simp only [show (relabelledFamily A b w p).blackVertex = A.blackVertex ∘ b from
        funext (relabelledFamily_blackVertex A b w p),
      show (relabelledFamily A b w p).whiteVertex = A.whiteVertex ∘ w from
        funext (relabelledFamily_whiteVertex A b w p),
      diracWickContractionGraph_relabel, Equiv.apply_symm_apply, hc]
  refine ⟨hc', ?_⟩
  intro H
  apply G.integral_routeMomenta_reverse H e _ _ a ha F
  · intro i
    change A'.blackVertex (σ' (b.symm (σ i))) = A.whiteVertex i
    rw [show σ' (b.symm (σ i)) = w.symm i from exchangedMatching_line b w σ i]
    simp only [A', exchangedFamily_blackVertex, relabelledFamily_whiteVertex, Equiv.apply_symm_apply]
  · intro i
    change A'.whiteVertex (b.symm (σ i)) = A.blackVertex (σ i)
    simp only [A', exchangedFamily_whiteVertex, relabelledFamily_blackVertex, Equiv.apply_symm_apply]

/-- The signed momenta presented to the incoming plane word are preserved on every slot
after relabelling the blocks, reversing the fast lines, and moving the retained momenta
with their occurrences. This includes every ordered source slot. -/
theorem retainedMatching_planeLegMomentum_reverse
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (slot : Fin m → Σ i, Fin (src i))
    (b w : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin t)) (σ : Equiv.Perm (Fin q))
    (mm : Fin q → ReferenceSamplingPlane) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (v : Fin (r+1)) :
    let pick' := exchangedPick (relabelPick pick b w p)
    let σ' := ((wickRelabel b w).symm σ)⁻¹
    let e := σ.trans b.symm
    let κ' := κ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))
    planeLegMomentum pick' slot σ' (fun i => -mm (e.symm i)) κ' v =
      planeLegMomentum pick slot σ mm κ v := by
  intro pick' σ' e κ'
  funext l
  rcases l with l | l
  · obtain ⟨i, hi⟩ := pick'.surjective ⟨v,l⟩
    simp only [planeLegMomentum, ← hi, Equiv.symm_apply_apply]
    rcases i with i | i | i
    · have h : pick.symm (pick' (.inl i)) = Sum.inr (Sum.inl (w i)) := by simp [pick']
      rw [h]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [show σ'.symm i = b.symm (σ (w i)) from by
        change ((wickRelabel b w).symm σ) i = _
        simpa only [Equiv.symm_apply_apply] using inverseRelabel_line b w σ (w i)]
      simp [e]
    · have h : pick.symm (pick' (.inr (.inl i))) = Sum.inl (b i) := by simp [pick']
      rw [h]
      simp [e]
    · have h : pick.symm (pick' (.inr (.inr i))) = Sum.inr (Sum.inr (p i)) := by simp [pick']
      rw [h]
      rfl
  · rfl

end TiltedIsing.Impl.Reference.Packet7R1

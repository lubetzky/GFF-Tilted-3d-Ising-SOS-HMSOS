-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatMarkedSeedRead
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving

/-! # Bare marked UV fibres on the incoming vertex index -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open PlaneContract

/-- Before the first Taylor trim the positive marked UV coefficients
carry zero derivative labels. The table is indexed by the same ordered
vertex words used by the outgoing Wick expansion. -/
@[expose] noncomputable def finiteWindowBareMarkedVertex {m : ℕ}
    (V : ∀ f : {f : ℕ // Even f ∧ 0 < f}, (Fin f.val → Bool × Bool) → VM f.val m)
    (p : SelectedScalarInputWord) : VM p.1.val m := by
  classical
  exact if ∀ i, (p.2 i).2 = JetMultiIndex.zero then V p.1 (Prod.fst ∘ p.2) else 0

private theorem hasSum_bareVertexSupport
    (f : {f : ℕ // Even f ∧ 0 < f}) (read : SelectedScalarInputWord → ℂ)
    (x : ℂ)
    (hZero : ∀ p : SelectedScalarInputWord,
      (f.val ≠ p.1.val ∨ ¬ ∀ i, (p.2 i).2 = JetMultiIndex.zero) → read p = 0)
    (hRead : (∑ β : Fin f.val → Bool × Bool,
      read ⟨f,fun i => (β i,JetMultiIndex.zero)⟩) = x) :
    HasSum read x := by
  classical
  let incl (β : Fin f.val → Bool × Bool) : SelectedScalarInputWord :=
    ⟨f,fun i => (β i,JetMultiIndex.zero)⟩
  have hInj : Function.Injective incl := by
    intro α β h
    exact congrArg (fun d : Fin f.val → SelectedPlaneLeg => Prod.fst ∘ d)
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hSupport : Function.support read ⊆ range incl := by
    rintro ⟨⟨d,hd⟩,β⟩ hβ
    have hD : f.val = d := by
      by_contra h
      exact hβ (hZero _ (Or.inl h))
    have hL : ∀ i, (β i).2 = JetMultiIndex.zero := by
      by_contra h
      exact hβ (hZero _ (Or.inr h))
    cases f with
    | mk f hf =>
      change f = d at hD
      subst d
      refine ⟨Prod.fst ∘ β,?_⟩
      change (⟨⟨f,hf⟩, fun i => ((β i).1,JetMultiIndex.zero)⟩ : SelectedScalarInputWord) = _
      congr 1
      funext i
      exact Prod.ext rfl (hL i).symm
  have hFinite : HasSum (read ∘ incl) (∑ β : Fin f.val → Bool × Bool, read (incl β)) :=
    hasSum_fintype _
  change (∑ β : Fin f.val → Bool × Bool, read (incl β)) = x at hRead
  rw [hRead] at hFinite
  let e := Equiv.ofInjective incl hInj
  have hSubtype : HasSum (fun y : range incl => read y.val) x := e.hasSum_iff.mp hFinite
  exact (hasSum_subtype_iff_of_support_subset hSupport).mp hSubtype

/-- The tested marked UV fibre sum on an invariant positive coordinate
is the incoming masked `HasSum` over the full vertex index. -/
theorem finiteWindowBareMarkedVertex_hasSum_of_coordinate
    (w : Window) {m : ℕ} (q : Fin m → ℤ × ℤ)
    (V : ∀ f : {f : ℕ // Even f ∧ 0 < f}, (Fin f.val → Bool × Bool) → VM f.val m)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (hu : u.Nonempty) (he : Even u.card)
    (hMask : ∀ Y, (basis _).coord u (nativeReceivingLowModeProjection
      (packet7InitialRadius w.D) w.L 0 Y) = (basis _).coord u Y)
    (x : ℂ)
    (hx : (∑ β, (basis _).coord u
      (finiteWindowTransferWord w β (fun _ => []) q (V ⟨u.card,he,Finset.card_pos.mpr hu⟩ β))) = x) :
    HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
      (nativeReceivingLowModeProjection (packet7InitialRadius w.D) w.L 0
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          q (finiteWindowBareMarkedVertex V p)))) x := by
  classical
  let F : {f : ℕ // Even f ∧ 0 < f} := ⟨u.card,he,Finset.card_pos.mpr hu⟩
  let read (p : SelectedScalarInputWord) := (basis _).coord u
    (nativeReceivingLowModeProjection (packet7InitialRadius w.D) w.L 0
      (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        q (finiteWindowBareMarkedVertex V p)))
  change HasSum read x
  apply hasSum_bareVertexSupport F read x
  · intro p hp
    unfold read
    rw [hMask]
    rcases hp with hp | hp
    · exact finiteWindowTransferWord_coord_eq_zero_of_card_ne w _ _ q _ u hp
    · simp only [finiteWindowBareMarkedVertex, if_neg hp, finiteWindowTransferWord_zero, map_zero]
  · refine (Finset.sum_congr rfl fun β _ => ?_).trans hx
    dsimp only [read, finiteWindowBareMarkedVertex]
    rw [hMask, if_pos (fun _ => rfl)]
    simp only [selectedPlaneDirections, JetMultiIndex.zero, Pi.zero_apply,
      List.replicate_zero, List.nil_append, Function.comp_def] <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

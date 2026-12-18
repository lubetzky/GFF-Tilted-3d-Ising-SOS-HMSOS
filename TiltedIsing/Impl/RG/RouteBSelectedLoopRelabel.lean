-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TiltedIsing.Impl.RG.RouteBReferenceLoopCoordinates

/-! # Oriented line relabelling in the selected Wick route -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A permutation of the contraction lines preserves the routed loop
integral, even when it changes the chosen routing tree. -/
theorem DiracConnectedIncidence.integral_routeMomenta_relabel
    {V : Type*} [Fintype V] {q : ℕ} (G H : DiracConnectedIncidence V q)
    (e : Equiv.Perm (Fin q))
    (hs : ∀ i, H.source (e i) = G.source i) (ht : ∀ i, H.target (e i) = G.target i)
    (a : V → ReferenceSamplingPlane) (ha : ∑ v, a v = 0)
    (F : (Fin q → ReferenceSamplingPlane) → ℂ) :
    (∫ k : {i : Fin q // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane,
      F (H.routeMomenta a k)) =
    ∫ k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      F (fun i => G.routeMomenta a k (e.symm i)) := by
  classical
  have hConnected (u v : V)
      (h : Relation.EqvGen (fun x y => ∃ i, G.source i = x ∧ G.target i = y) u v) :
      Relation.EqvGen (fun x y => ∃ i, G.target i = x ∧ G.source i = y) u v := by
    induction h with
    | rel x y h =>
      obtain ⟨i, hi, hj⟩ := h
      have hRev : ∃ l, G.target l = y ∧ G.source l = x := ⟨i, hj, hi⟩
      exact Relation.EqvGen.symm y x (Relation.EqvGen.rel y x hRev)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm x y ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans x y z ih₁ ih₂
  let G' : DiracConnectedIncidence V q :=
    ⟨G.root, G.target, G.source, fun v => hConnected G.root v (G.connected v)⟩
  calc
    _ = ∫ k : {i : Fin q // i ∉ Set.range G'.parentLine} → ReferenceSamplingPlane,
        F (fun i => -G'.routeMomenta a k (e.symm i)) :=
      G'.integral_routeMomenta_reverse H e hs ht a ha F
    _ = _ := by
      simpa only [Equiv.refl_symm, Equiv.refl_apply, neg_neg] using
        G.integral_routeMomenta_reverse G' (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
          a ha (fun p => F (fun i => -p (e.symm i)))

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTreeLifts
import Mathlib.Tactic

/-! # Changing variables from line images to vertex and external lifts -/

public section

namespace TiltedIsing.Impl.RG

variable {G : Type*} [AddCommGroup G] {r d : ℕ}

/-- With the first external site pinned, the lifted input vertices and
the remaining lifted external sites are equivalent to the independent
tree and external line shifts. The root external line sets the common
translation of all vertices. Thus the lift changes variables across
the external lines as well as through the contraction tree. -/
@[expose] def torusFirstStep_rootedLineLiftEquiv
    {P : Fin r → Fin (r + 1)} (R : FirstTreeTopologicalRelabelling P)
    (owner : Fin (d + 1) → Fin (r + 1)) :
    ((Fin (r + 1) → G) × (Fin d → G)) ≃ ((Fin r → G) × (Fin (d + 1) → G)) := by
  let e : (Fin r → G) ≃ (Fin r → G) := torusFirstStep_labelledTreeShiftEquiv R
  let forward (p : (Fin (r + 1) → G) × (Fin d → G)) :
      (Fin r → G) × (Fin (d + 1) → G) :=
    (fun i => p.1 i.succ - p.1 (P i), fun j => Fin.cons (α := fun _ => G) 0 p.2 j - p.1 (owner j))
  let full (p : (Fin r → G) × (Fin (d + 1) → G)) :=
    Fin.cons (α := fun _ => G) 0 (e p.1)
  let vert (p : (Fin r → G) × (Fin (d + 1) → G)) (i : Fin (r + 1)) :=
    full p i - (p.2 0 + full p (owner 0))
  let backward (p : (Fin r → G) × (Fin (d + 1) → G)) :
      (Fin (r + 1) → G) × (Fin d → G) :=
    (vert p, fun j => p.2 j.succ + vert p (owner j.succ))
  refine ⟨forward, backward, ?_, ?_⟩
  · intro p
    let rel (i : Fin r) := p.1 i.succ - p.1 0
    have hrel (i : Fin (r + 1)) :
        Fin.cons (α := fun _ => G) 0 rel i = p.1 i - p.1 0 := by
      refine Fin.cases ?_ (fun _ => rfl) i
      exact (sub_self _).symm
    have he : e.symm rel = (forward p).1 := by
      funext i
      change (torusFirstStep_labelledTreeShiftEquiv R).symm rel i =
        p.1 i.succ - p.1 (P i)
      rw [torusFirstStep_labelledTreeShiftEquiv_symm_apply, hrel]
      unfold rel
      abel
    have he' : e (forward p).1 = rel := by rw [← he, e.apply_symm_apply]
    have hfull i : full (forward p) i = p.1 i - p.1 0 := by
      dsimp only [full]
      rw [he', hrel]
    have hvert i : vert (forward p) i = p.1 i := by
      simp only [vert, hfull, forward, Fin.cons_zero]
      abel
    apply Prod.ext
    · exact funext hvert
    · funext j
      change (forward p).2 j.succ + vert (forward p) (owner j.succ) = p.2 j
      rw [hvert]
      simp [forward]
  · intro p
    have he (i : Fin r) :
        -(full p (P i)) + full p i.succ = p.1 i := by
      have h := torusFirstStep_labelledTreeShiftEquiv_symm_apply R (e p.1) i
      change e.symm (e p.1) i = -full p (P i) + full p i.succ at h
      rw [e.symm_apply_apply] at h
      exact h.symm
    apply Prod.ext
    · funext i
      change vert p i.succ - vert p (P i) = p.1 i
      rw [← he]
      unfold vert
      abel
    · funext j
      change Fin.cons (α := fun _ => G) 0 (fun l => p.2 l.succ + vert p (owner l.succ)) j
        - vert p (owner j) = p.2 j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, vert]
        abel
      · simp

/-- The forward map gives the actual edge displacement increments.
This records the orientation of every lifted contraction and external
line, including the first external leg at the root. -/
theorem torusFirstStep_rootedLineLiftEquiv_apply
    {P : Fin r → Fin (r + 1)} (R : FirstTreeTopologicalRelabelling P)
    (owner : Fin (d + 1) → Fin (r + 1))
    (p : (Fin (r + 1) → G) × (Fin d → G)) :
    torusFirstStep_rootedLineLiftEquiv R owner p =
      (fun i => p.1 i.succ - p.1 (P i), fun j => Fin.cons (α := fun _ => G) 0 p.2 j - p.1 (owner j)) :=
  rfl

end TiltedIsing.Impl.RG

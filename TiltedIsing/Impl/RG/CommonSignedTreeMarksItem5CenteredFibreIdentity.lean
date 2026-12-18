-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredMarks

import Mathlib.Tactic

/-! # Complete signed fibres of the recursive finite evaluator -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A chronological switch can change the scalar of a component while
keeping the occurrence orientation fixed. This includes zero coefficients. -/
theorem item5_centeredChild_orientation_congr {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U U' : Item5InputComponent.Value) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt)
    (h : U.slope.map Prod.fst = U'.slope.map Prod.fst) :
    (item5CenteredChild a mask U i z).1 = (item5CenteredChild a mask U' i z).1 := by
  rcases U with ⟨K, _ | ⟨⟨w, ax⟩, c⟩⟩ <;>
    rcases U' with ⟨K', _ | ⟨⟨w', ax'⟩, c'⟩⟩
  · rfl
  · cases h
  · cases h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    unfold item5CenteredChild
    dsimp only
    split <;> rfl

/-- At each selected label, the signed Wick telescope is the complete
signed displacement sum with both old and new component coefficients.
No displacement choice occurs in the selection of the center. -/
theorem item5_centeredRowChange_eq_fibre {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (ho : ∀ i, (U i).slope.map Prod.fst = (U' i).slope.map Prod.fst) :
    let child i := item5CenteredChild a mask (U i) i z
    let L i := (child i).1
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let A := wickSineAxis L ∘ b
    let B := wickSineAxis L ∘ w
    let C (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (u v : Fin q → Bool) :
        Matrix (Fin q) (Fin q) ℂ := fun i j =>
      G ((z (b i)).1, sineWickSite (A i) (z (b i)).2 (u i))
        ((z (w j)).1, sineWickSite (B j) (z (w j)).2 (v j))
    item5CenteredRowChange a h mask g g' U U' z =
      ∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
        ((∏ i, (sineWickWeight (A i) (u i) : ℂ)) *
          (∏ j, (sineWickWeight (B j) (v j) : ℂ))) *
        item5SignedChannelChange a h (C g u v) (C g' u v)
          (fun i => (child i).2) (fun i => (item5CenteredChild a mask (U' i) i z).2) := by
  intro child L b w A B C
  have hd : (fun i => (item5CenteredChild a mask (U' i) i z).1) = L :=
    funext fun i => (item5_centeredChild_orientation_congr a mask (U i) (U' i) i z (ho i)).symm
  have hsum := item5_signedChannelChange_sum_displacements a h A B (z ∘ b) (z ∘ w)
    g g' (fun i => (child i).2) (fun i => (item5CenteredChild a mask (U' i) i z).2)
  refine Eq.trans ?_ hsum.symm
  unfold item5CenteredRowChange
  dsimp only
  rw [hd]
  rfl

end TiltedIsing.Impl.RG.Packet3

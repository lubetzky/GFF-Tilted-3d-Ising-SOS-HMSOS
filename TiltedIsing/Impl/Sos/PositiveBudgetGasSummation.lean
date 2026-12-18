-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CompatibleFamily

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- Finite-index product/series interchange for nonnegative gas weights. This is the finite
product of one-defect activity sums used at Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]. -/
theorem sosBudget_tsum_pi_prod {ι : Type*} [Fintype ι]
    (α : ι → Type*) (w : ∀ i, α i → ENNReal) :
    (∑' f : ∀ i, α i, ∏ i, w i (f i)) = ∏ i, ∑' a, w i a := by
  let e := (Fintype.equivFin ι).symm
  let E := Equiv.piCongrLeft α e
  calc
    _ = ∑' f : ∀ j : Fin (Fintype.card ι), α (e j), ∏ j, w (e j) (f j) := by
      rw [← E.tsum_eq]
      apply tsum_congr
      intro f
      rw [← e.prod_comp]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Equiv.piCongrLeft_apply_apply]
    _ = ∏ j : Fin (Fintype.card ι), ∑' a, w (e j) a :=
      ennreal_tsum_finPi_prod _ _ _
    _ = _ := e.prod_comp (fun i => ∑' a : α i, w i a)

/-- Group an arbitrary restricted gas of finite families by their distinct supports and bound
its candidate sum by the product of the full one-defect sums. The hypotheses describe only the
index map and its allowed support families; no summability premise is necessary. -/
theorem sosBudget_familySum_le_activityGas
    {α β : Type*} [DecidableEq α] [DecidableEq β] (support : α → β) (w : α → ENNReal)
    (S : Finset (Finset β)) (P : Finset α → Prop)
    (hinj : ∀ F, P F → Set.InjOn support (F : Set α))
    (hvalid : ∀ F, P F → F.image support ∈ S) :
    (∑' F : {F : Finset α // P F}, ∏ a ∈ F.1, w a) ≤
      ∑ B ∈ S, ∏ b ∈ B, ∑' a : {a : α // support a = b}, w a.1 := by
  classical
  let A := {F : Finset α // P F}
  let B := {B : Finset β // B ∈ S}
  let C : B → Type _ := fun B => ∀ b : {b : β // b ∈ B.1},
    {a : α // support a = b.1}
  let pick (F : A) (b : {b : β // b ∈ F.1.image support}) : α :=
    Classical.choose (Finset.mem_image.mp b.2)
  have hpick (F : A) (b : {b : β // b ∈ F.1.image support}) :
      pick F b ∈ F.1 ∧ support (pick F b) = b.1 :=
    Classical.choose_spec (Finset.mem_image.mp b.2)
  let enc : A → Σ B : B, C B := fun F =>
    ⟨⟨F.1.image support, hvalid F.1 F.2⟩, fun b => ⟨pick F b, (hpick F b).2⟩⟩
  let recover : (Σ B : B, C B) → Finset α := fun p =>
    Finset.univ.image fun b => (p.2 b).1
  have hrecover (F : A) : recover (enc F) = F.1 := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
      subst a
      exact (hpick F b).1
    · intro ha
      let b : {b : β // b ∈ F.1.image support} :=
        ⟨support a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
      refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩
      exact hinj F.1 F.2 (hpick F b).1 ha (hpick F b).2
  have henc : Function.Injective enc := by
    intro F G he
    apply Subtype.ext
    exact (hrecover F).symm.trans ((congrArg recover he).trans (hrecover G))
  let weight : (Σ B : B, C B) → ENNReal := fun p => ∏ b, w (p.2 b).1
  have hweight (F : A) : weight (enc F) = ∏ a ∈ F.1, w a := by
    change (∏ b : {b : β // b ∈ F.1.image support}, w (pick F b)) = _
    apply Finset.prod_bij (fun b _ => pick F b)
    · intro b hb
      exact (hpick F b).1
    · intro b hb c hc he
      apply Subtype.ext
      exact (hpick F b).2.symm.trans ((congrArg support he).trans (hpick F c).2)
    · intro a ha
      let b : {b : β // b ∈ F.1.image support} :=
        ⟨support a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
      exact ⟨b, Finset.mem_univ _, hinj F.1 F.2 (hpick F b).1 ha (hpick F b).2⟩
    · intro b hb
      rfl
  calc
    _ = ∑' F : A, weight (enc F) := by
      apply tsum_congr
      intro F
      exact (hweight F).symm
    _ ≤ ∑' p : Σ B : B, C B, weight p :=
      ENNReal.tsum_comp_le_tsum_of_injective henc weight
    _ = ∑' B : B, ∏ b : {b : β // b ∈ B.1},
        ∑' a : {a : α // support a = b.1}, w a.1 := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro B
      exact sosBudget_tsum_pi_prod
        (fun b : {b : β // b ∈ B.1} => {a : α // support a = b.1})
        (fun _ a => w a.1)
    _ = _ := by
      letI : Fintype B := Finset.Subtype.fintype S
      rw [tsum_fintype]
      have hu : (Finset.univ : Finset B) = S.attach := by ext x; simp [B]
      rw [hu]
      change (∑ X ∈ S.attach, ∏ b : {b : β // b ∈ X.1},
        ∑' a : {a : α // support a = b.1}, w a.1) = _
      calc
        _ = ∑ X ∈ S, ∏ b : {b : β // b ∈ X},
            ∑' a : {a : α // support a = b.1}, w a.1 :=
          Finset.sum_attach S _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro X hX
          exact Finset.prod_attach X (fun b => ∑' a : {a : α // support a = b}, w a.1)

end TiltedIsing.Impl.Sos

end

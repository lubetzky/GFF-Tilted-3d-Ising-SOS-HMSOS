-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityCoefficientReindex

/-! # Coefficient reindexing with the thin/fat mass test

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The thin/fat decision is an additive statistic of the
base atoms. Reindexing preserves that statistic as well as product weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α κ δ : Type*} [DecidableEq α] [DecidableEq κ] [DecidableEq δ]

/-- A coefficient with a test on the total mass of its actual atoms. -/
def massTestCoefficient (base Q : α → Finset δ) (w : α → ENNReal)
    (mass : α → ℝ) (test : ℝ → Prop) (P : Finset δ) : ENNReal :=
  ∑' B : SummandFiber base Q P,
    if test (∑ a ∈ B.1, mass a) then ∏ a ∈ B.1, w a else 0

/-- The mass-filtered coefficient on the compatible-family presentation. -/
theorem massTestCoefficient_eq_compatible_tsum (base Q : α → Finset δ)
    (w : α → ENNReal) (mass : α → ℝ) (test : ℝ → Prop) (P : Finset δ) :
    massTestCoefficient base Q w mass test P =
      ∑' F : {F : Finset α // Compatible base F},
        if (F.1.Nonempty ∧ ((overlapGraph Q).induce (F.1 : Set α)).Connected ∧
            mixedFamilyPattern Q F.1 = P) ∧ test (∑ a ∈ F.1, mass a) then
          ∏ a ∈ F.1, w a else 0 := by
  let A : Set {F : Finset α // Compatible base F} :=
    {F | F.1.Nonempty ∧ ((overlapGraph Q).induce (F.1 : Set α)).Connected ∧
      mixedFamilyPattern Q F.1 = P}
  let e : SummandFiber base Q P ≃ A :=
    { toFun B := ⟨⟨B.1, B.2.1.2.1⟩, B.2.1.1, B.2.1.2.2, B.2.2⟩
      invFun F := ⟨F.1.1, ⟨F.2.1, F.1.2, F.2.2.1⟩, F.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  unfold massTestCoefficient
  calc
    _ = ∑' F : A, if test (∑ a ∈ F.1.1, mass a) then ∏ a ∈ F.1.1, w a else 0 :=
      e.tsum_eq _
    _ = ∑' F : {F : Finset α // Compatible base F},
        if F ∈ A then (if test (∑ a ∈ F.1, mass a) then ∏ a ∈ F.1, w a else 0)
          else 0 := by
      simpa only [Set.indicator] using tsum_subtype A
        (fun F => if test (∑ a ∈ F.1, mass a) then ∏ a ∈ F.1, w a else 0)
    _ = _ := by
      apply tsum_congr
      intro F
      simp only [A, Set.mem_setOf_eq, ite_and]

/-- Exact transport of the coefficient with either source mass test. -/
theorem massTestCoefficient_eq_of_atomEquiv (e : α ≃ κ) (base Q : α → Finset δ)
    (base' R : κ → Finset δ) (hb : ∀ a, base' (e a) = base a)
    (hQ : ∀ a, R (e a) = Q a) (w : α → ENNReal) (v : κ → ENNReal)
    (hw : ∀ a, v (e a) = w a) (mass : α → ℝ) (mass' : κ → ℝ)
    (hm : ∀ a, mass' (e a) = mass a) (test : ℝ → Prop) (P : Finset δ) :
    massTestCoefficient base Q w mass test P =
      massTestCoefficient base' R v mass' test P := by
  let E := summandFiberEquiv e base Q base' R hb hQ P
  unfold massTestCoefficient
  rw [← E.tsum_eq]
  apply tsum_congr
  intro B
  change (if test (∑ a ∈ B.1, mass a) then ∏ a ∈ B.1, w a else 0) =
    if test (∑ b ∈ B.1.map e.toEmbedding, mass' b) then
      ∏ b ∈ B.1.map e.toEmbedding, v b else 0
  simp only [Finset.sum_map, Finset.prod_map, Equiv.toEmbedding_apply, hm, hw]

/-- Restrict actual atoms forced by the union test, retaining the mass classifier. -/
theorem massTestCoefficient_eq_restrict (base Q : α → Finset δ)
    (w : α → ENNReal) (mass : α → ℝ) (test : ℝ → Prop) (P : Finset δ)
    (p : α → Prop) (hp : ∀ B : SummandFiber base Q P, ∀ a ∈ B.1, p a) :
    massTestCoefficient base Q w mass test P =
      massTestCoefficient (fun a : Subtype p => base a.1) (fun a => Q a.1)
        (fun a => w a.1) (fun a => mass a.1) test P := by
  let E := summandFiberRestrictEquiv base Q P p hp
  unfold massTestCoefficient
  rw [← E.tsum_eq]
  apply tsum_congr
  intro B
  change (if test (∑ a ∈ B.1.map (Function.Embedding.subtype p), mass a) then
    ∏ a ∈ B.1.map (Function.Embedding.subtype p), w a else 0) = _
  simp only [Finset.sum_map, Finset.prod_map]
  rfl

end
end TiltedIsing.Impl.Sos.EnlargedGas
end

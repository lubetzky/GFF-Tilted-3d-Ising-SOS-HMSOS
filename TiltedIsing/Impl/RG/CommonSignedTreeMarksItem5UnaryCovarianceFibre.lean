-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceGeometry

import Mathlib.Tactic

/-! # The original common-cutoff cofactor rows indexed by their recursive operand -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem exists_cofactorCutoffOperands (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (k : Item5UnaryCofactorProbeLabel D m) :
    let r := k.1
    let π := k.2.1
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    let d := k.2.2
    let new := Y.addressRemainder j
    let B := fieldMarksChildIx X Y j (X.addressRemainder j) new (X.addressRemainderChange Y j)
      p d.address
    let q := k.exterior.1.predecessor
    let A := X.sourceWickAddresses Y j true
    let T := D.item5PositiveAddressTransport.wick X Y j true m
    ∃ E : Unit ⊕ (new (q.atAnchor 0)).Ix ≃ B,
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (κ b s t : ℝ) (i : Unit),
        item5RelativeOccurrenceRow A T F w κ b s t u ⟨r, ⟨π, ⟨d.address, E (.inl i)⟩⟩⟩ = 0 := by
  intro r π p d new B q A T
  let h := d.degree_eq.trans (congrArg Item5RemainderSlot.degree (r.exteriorProbe_atAnchor_zero_slot D π))
  let q' := r.unaryInput d.color h π d.centers
  have hp : q = q' :=
    congrArg (fun ρ => r.unaryInput d.color h ρ d.centers) k.exterior_parentPermutation
  have hcarrier : (new (q.atAnchor 0)).Ix = (new (q'.atAnchor 0)).Ix :=
    congrArg (fun x : Item5RelativeSourceSlot m => (new (x.atAnchor 0)).Ix) hp
  obtain ⟨E₀, hE₀⟩ := X.exists_unaryCofactor_relative_le Y j m r π d
  let P : (new (q.atAnchor 0)).Ix ≃ (new (q'.atAnchor 0)).Ix := Equiv.cast hcarrier
  let E : Unit ⊕ (new (q.atAnchor 0)).Ix ≃ B := (Equiv.sumCongr (Equiv.refl Unit) P).trans E₀
  refine ⟨E, ?_⟩
  intro u F w κ b s t i
  have hzero := hE₀ u F w κ b s t (Sum.inl i)
  have of_local {I : Type} {a price : ENNReal} {g : I → ENNReal} {i : Unit}
      (h : a ≤ price * (Sum.elim (fun _ => 0) g (.inl i))) : a = 0 := by
    rw [Sum.elim_inl, mul_zero] at h
    exact le_antisymm h zero_le
  with_reducible exact of_local hzero

private theorem sigma_recursive_embedding {P L : Type} {B : P → Type} {C : L → Type}
    (G : P ≃ L) (E : ∀ k, Unit ⊕ C (G k) ≃ B k) :
    ∃ f : (Σ l, C l) ↪ (Σ k, B k),
      (∀ v, (∃ k i, v = ⟨k, E k (.inl i)⟩) ∨ ∃ a, f a = v) ∧
      ∀ k i, f ⟨G k, i⟩ = ⟨k, E k (.inr i)⟩ := by
  let E' : (Σ k, B k) ≃ Σ l, Unit ⊕ C l :=
    Equiv.sigmaCongr G fun k => (E k).symm
  let inject : (Σ l, C l) ↪ (Σ l, Unit ⊕ C l) :=
    ⟨fun ⟨l, i⟩ => ⟨l, .inr i⟩, by
      rintro ⟨l, i⟩ ⟨l', i'⟩ hi
      have hl := (Sigma.mk.inj hi).1
      subst l'
      exact congrArg (Sigma.mk l) (Sum.inr.inj (eq_of_heq (Sigma.mk.inj hi).2))⟩
  refine ⟨inject.trans E'.symm.toEmbedding, ?_, ?_⟩
  · rintro ⟨k, b⟩
    cases h : (E k).symm b with
    | inl i =>
      exact Or.inl ⟨k, i, congrArg (Sigma.mk k) (((E k).apply_symm_apply b).symm.trans
        (congrArg (E k) h))⟩
    | inr i =>
      refine Or.inr ⟨⟨G k, i⟩, E'.injective ?_⟩
      exact (E'.apply_symm_apply ⟨G k, .inr i⟩).trans (congrArg (Sigma.mk (G k)) h.symm)
  · intro k i
    apply E'.injective
    change E' (E'.symm ⟨G k, .inr i⟩) = ⟨G k, (E k).symm (E k (.inr i))⟩
    rw [E'.apply_symm_apply, (E k).symm_apply_apply]

private theorem row_le_recursive_fibre {I J : Type} (f : I ↪ J) (row : J → ENNReal)
    (v : J) (h : row v = 0 ∨ ∃ a, f a = v) :
    row v ≤ ∑' a : {a : I // f a = v}, row (f a.val) := by
  rcases h with h | ⟨a, ha⟩
  · exact h.trans_le zero_le
  · exact (congrArg row ha).symm.trans_le (ENNReal.le_tsum (f := fun i : {a : I // f a = v} => row (f i.val)) ⟨a, ha⟩)

/-- Remove the zero local request from every canonical cofactor label.
The remaining relative cofactor columns cover the entire original
cutoff mass, with their recursive occurrence and tags preserved. -/
theorem exists_unaryCofactor_cutoff_fibre
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) :
    let A := X.sourceWickAddresses Y j true
    let T := D.item5PositiveAddressTransport.wick X Y j true m
    let I := Item5UnaryCofactorRelativeIndex m (Y.addressRemainder j)
    let J := UnaryCofactorCutoffColumn X Y j m
    ∃ f : I ↪ J, ∀ (u : Pt) (F : Item5Cutoff)
      (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ)
      (v : J),
      item5RelativeOccurrenceRow A T F w κ b s t u v.original ≤
        ∑' a : {a : I // f a = v},
          item5RelativeOccurrenceRow A T F w κ b s t u ((f a.val).original) := by
  classical
  intro A T I J
  let P := Item5UnaryCofactorProbeLabel D m
  let L := Item5UnaryCofactorExteriorLabel m
  let G : P ≃ L := Item5UnaryCofactorProbeLabel.exteriorEquiv D m
  let C (l : L) := ((Y.addressRemainder j) (l.1.predecessor.atAnchor 0)).Ix
  let B (k : P) := fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j) ((k.1.atAnchor 0).exteriorProbe D k.2.1).slot k.2.2.address
  choose E hE using fun k : P => X.exists_cofactorCutoffOperands Y j m k
  let E₁ : J ≃ Σ k : P, (B k) :=
    ⟨fun ⟨r, π, d, i⟩ => ⟨⟨r, π, d⟩, i⟩, fun ⟨⟨r, π, d⟩, i⟩ => ⟨r, π, d, i⟩,
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
  let E₃ : I ≃ Σ l : L, C l :=
    ⟨fun ⟨⟨l, i⟩, h, p⟩ => ⟨⟨l, h, p⟩, i⟩, fun ⟨⟨l, h, p⟩, i⟩ => ⟨⟨l, i⟩, h, p⟩,
      fun ⟨⟨_, _⟩, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
  obtain ⟨f₀, hf₀, _⟩ := sigma_recursive_embedding G (B := B) (C := C) E
  let f : I ↪ J := (E₃.toEmbedding.trans f₀).trans E₁.symm.toEmbedding
  refine ⟨f, ?_⟩
  intro u F w κ b s t v
  let row (v : J) := item5RelativeOccurrenceRow A T F w κ b s t u v.original
  apply row_le_recursive_fibre f row v
  rcases hf₀ (E₁ v) with ⟨k, i, hv⟩ | ⟨i, hv⟩
  · left
    have hv' := (E₁.symm_apply_apply v).symm.trans (congrArg E₁.symm hv)
    have h := hE k u F w κ b s t i
    have hrow : row (E₁.symm ⟨k, E k (.inl i)⟩) = 0 := h
    exact (congrArg row hv').trans hrow
  · right
    refine ⟨E₃.symm i, E₁.injective ?_⟩
    have hEq : E₁ (f (E₃.symm i)) = f₀ (E₃ (E₃.symm i)) :=
      E₁.apply_symm_apply _
    exact (hEq.trans (congrArg f₀ (E₃.apply_symm_apply i))).trans hv

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

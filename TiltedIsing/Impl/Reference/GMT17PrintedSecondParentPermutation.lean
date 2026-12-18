-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondResolveParent
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopVertexPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import Mathlib.Tactic

/-! # Alternating the slots of a point child inside the fast parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem parentOrderedSymbol_eq_signed_placed {s d : ℕ}
    (C : Leg → Leg → ℂ) (D : PlaneWickDatum (s + 1) d)
    (w : Fin (2 * (d + 1)) → Leg)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    parentOrderedSymbol C (fun b => planeFieldAt (planeDatumLeg D w b)) D.external c k =
      if (planeInternalSlots D).isEmpty then 0 else
        (planeExternalSign D * planeConnectedPfaffian C D w) *
          ∏ i, fieldSymbol (c i) (k i) (planeFieldAt (w i)) := by
  unfold parentOrderedSymbol
  change (if (planeInternalSlots D).isEmpty then 0 else
    (planeExternalSign D * planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D)
      (fun b => planeFieldAt (planeDatumLeg D w b))) * _) = _
  rw [planeGroupedConnectedPfaffian_at]
  simp only [planeDatumLeg_external]

private theorem parentOrderedSymbol_permute_inputs {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : ∀ x y, C x y = -C y x)
    (u : PlaneSlot degree → Leg) (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1))))
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let p := Equiv.sigmaCongrRight σ
    parentOrderedSymbol C (fun b => planeFieldAt (u (p b))) e c k =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
        parentOrderedSymbol C (fun b => planeFieldAt (u b)) (e.trans p.toEmbedding) c k := by
  intro p
  let D := planeTopContourWick ((u ∘ p), e)
  let E := planeWickDatumPermute D σ
  let w := planeTopContourOutput (u ∘ p, e)
  have hD : planeDatumLeg D w = u ∘ p :=
    planeTopContourWick_restore (u ∘ p, e)
  have hE : planeDatumLeg E w = u := by
    funext b
    obtain ⟨a, rfl⟩ := p.surjective b
    simpa only [hD, Function.comp_apply] using planeDatumLeg_permute D σ w a
  have hdeg (D' : PlaneWickDatum (s + 1) d) (hd : D'.degree = degree) :
      (planeInternalSlots D').length + 2 * (d + 1) = 2 * (∑ i, (degree i + 1)) := by
    have h := selection_fast_length D'.external
    change (planeInternalSlots D').length + 2 * (d + 1) =
      2 * (∑ i, (D'.degree i + 1)) at h
    simpa only [hd] using h
  have hlen : (planeInternalSlots D).length = (planeInternalSlots E).length :=
    Nat.add_right_cancel ((hdeg D rfl).trans (hdeg E rfl).symm)
  have hempty : (planeInternalSlots D).isEmpty = (planeInternalSlots E).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hlen]
  let S := ∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)
  have hd := parentOrderedSymbol_eq_signed_placed C D w c k
  have he := parentOrderedSymbol_eq_signed_placed C E w c k
  simp only [hD] at hd
  simp only [hE] at he
  change parentOrderedSymbol C (fun b => planeFieldAt ((u ∘ p) b)) D.external c k = _
  rw [hd, ← show E.external = e.trans p.toEmbedding from rfl, he, hempty]
  split_ifs
  · simp
  · rw [planeSignedConnectedPfaffian_permute D σ w C hC]
    change (S * (planeExternalSign E * planeConnectedPfaffian C E w)) * _ = _
    rw [mul_assoc]

/-- The complete parent fast test is alternating in the field slots
of each point child. Reindexing an input word uses the same permutation
for the fast complement and for the retained external embedding. -/
theorem secondParent_sum_ordered_permute_inputs {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : ∀ x y, C x y = -C y x)
    (u : PlaneSlot degree → Leg) (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1))))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let p := Equiv.sigmaCongrRight σ
    (∑ e, parentOrderedSymbol C (fun b => planeFieldAt (u (p b))) e c k) =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
        ∑ e, parentOrderedSymbol C (fun b => planeFieldAt (u b)) e c k := by
  classical
  intro p
  have he (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
      parentOrderedSymbol C (fun b => planeFieldAt (u (p b))) e c k =
        (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
          parentOrderedSymbol C (fun b => planeFieldAt (u b)) (e.trans p.toEmbedding) c k :=
    parentOrderedSymbol_permute_inputs C hC u σ e c k
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply congrArg (_ * ·)
  let F := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let π : F ≃ F :=
    ⟨fun e => e.trans p.toEmbedding, fun e => e.trans p.symm.toEmbedding,
      fun e => Function.Embedding.ext fun _ => p.symm_apply_apply _,
      fun e => Function.Embedding.ext fun _ => p.apply_symm_apply _⟩
  exact Fintype.sum_equiv π _ _ fun _ => rfl

end TiltedIsing.Impl.Reference.GMT17Printed

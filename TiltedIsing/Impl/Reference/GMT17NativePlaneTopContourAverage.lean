-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopVertexPermutation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # The determinant averages at fixed incoming degrees

A complete word and its external embedding are permuted together.
For every determinant permutation the absolute term has the same
mass as the term with each contour in its original order. The
signed sum also agrees, since the two signatures cancel.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- Complete restored input word and selected occurrences, at fixed
incoming degrees. -/
abbrev PlaneTopContourDatum {s : ℕ} (degree : Fin s → ℕ) (m : ℕ) :=
  (PlaneSlot degree → Leg) × (Fin (2 * (m + 1)) ↪ PlaneSlot degree)

/-- The external legs read in the order of the selected embedding. -/
def planeTopContourOutput {s m : ℕ} {degree : Fin s → ℕ} (q : PlaneTopContourDatum degree m) :
    Fin (2 * (m + 1)) → Leg :=
  q.1 ∘ q.2

/-- Restrict the restored word to the fast slots of the Wick datum. -/
abbrev planeTopContourWick {s m : ℕ} {degree : Fin s → ℕ} (q : PlaneTopContourDatum degree m) :
    PlaneWickDatum s m :=
  ⟨degree, q.2, fun b => q.1 b.1⟩

/-- Restoring the Wick datum and its selected output recovers the word. -/
theorem planeTopContourWick_restore {s m : ℕ} {degree : Fin s → ℕ}
    (q : PlaneTopContourDatum degree m) :
    planeDatumLeg (planeTopContourWick q) (planeTopContourOutput q) = q.1 := by
  funext b
  by_cases h : b ∈ Set.range q.2
  · obtain ⟨j, rfl⟩ := h
    exact planeDatumLeg_external (planeTopContourWick q) (planeTopContourOutput q) j
  · exact planeDatumLeg_internal (planeTopContourWick q) (planeTopContourOutput q) ⟨b, h⟩

/-- Relabel each vertex's positions and its output embedding by the
same permutation, letting the complete word carry all colors. -/
def planeTopContourPermute {s m : ℕ} {degree : Fin s → ℕ}
    (p : Equiv.Perm (PlaneSlot degree)) :
    Equiv.Perm (PlaneTopContourDatum degree m) where
  toFun q := ⟨q.1 ∘ p.symm, q.2.trans p.toEmbedding⟩
  invFun q := ⟨q.1 ∘ p, q.2.trans p.symm.toEmbedding⟩
  left_inv q := Prod.ext (funext fun _ => by simp) (Function.Embedding.ext fun _ => by simp)
  right_inv q := Prod.ext (funext fun _ => by simp) (Function.Embedding.ext fun _ => by simp)

/-- The physical term of one fixed permutation family, with the signs
from both the bare determinants and the selected Wick contraction.
The weight is on the complete outgoing word and can impose the
root and either readout's color conditions. -/
noncomputable def planeTopContourTerm {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1))))
    (q : PlaneTopContourDatum degree m) : ℂ :=
  let w := planeTopContourOutput q
  let D := planeTopContourWick q
  let p := Equiv.sigmaCongrRight σ
  if ∃ anchor : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = anchor b.1 + offset (p b) then
    (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
      (weight w * (planeExternalSign D * planeConnectedPfaffian C D w) *
        ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2)
  else 0

/-- The determinant signature cancels the joint fast and external
signature. Reindexing preserves the original ordered physical output. -/
theorem planeTopContourTerm_permute {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hskew : ∀ a b, C a b = -C b a)
    (offset : PlaneSlot degree → Position) (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1))))
    (q : PlaneTopContourDatum degree m) :
    planeTopContourTerm C offset weight σ q =
      planeTopContourTerm C offset weight (fun _ => 1)
        (planeTopContourPermute (Equiv.sigmaCongrRight σ) q) := by
  let p := Equiv.sigmaCongrRight σ
  let q' := planeTopContourPermute p q
  have hp (b : PlaneSlot degree) : q'.1 (p b) = q.1 b := by
    simp [q', planeTopContourPermute]
  have hw : planeTopContourOutput q' = planeTopContourOutput q := by
    funext i
    exact hp (q.2 i)
  have hD : planeTopContourWick q' = planeWickDatumPermute (planeTopContourWick q) σ := rfl
  have hsupport :
      (∃ t : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = t b.1 + offset (p b)) ↔
        ∃ t : Fin (s + 1) → Position, ∀ b, (q'.1 b).1 = t b.1 + offset b := by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      intro b
      obtain ⟨a, rfl⟩ := p.surjective b
      rw [hp]
      exact ht a
    · rintro ⟨t, ht⟩
      refine ⟨t, fun b => ?_⟩
      rw [← hp]
      exact ht (p b)
  have hc := Fintype.prod_equiv p (fun b => constantSiteVector (q.1 b).1 (q.1 b).2)
    (fun b => constantSiteVector (q'.1 b).1 (q'.1 b).2) (fun b => by rw [hp])
  let A := ∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)
  have hA : A * A = 1 := by
    rw [show A * A = ∏ i, (((Equiv.Perm.sign (σ i) : ℤ) : ℂ) *
        ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) from
      (Finset.prod_mul_distrib.symm : _)]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with h | h <;> simp [h]
  have hsign := planeSignedConnectedPfaffian_permute (planeTopContourWick q) σ
    (planeTopContourOutput q) C hskew
  change _ = A * _ at hsign
  rw [← hD] at hsign
  let H (u : PlaneTopContourDatum degree m) :=
    weight (planeTopContourOutput u) * (planeExternalSign (planeTopContourWick u) *
      planeConnectedPfaffian C (planeTopContourWick u) (planeTopContourOutput u)) *
      ∏ b, constantSiteVector (u.1 b).1 (u.1 b).2
  change (if ∃ t : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = t b.1 + offset (p b)
      then A * H q else 0) =
    if ∃ t : Fin (s + 1) → Position, ∀ b, (q'.1 b).1 = t b.1 + offset b
      then (∏ i : Fin (s + 1), ((Equiv.Perm.sign (1 : Equiv.Perm
        (Fin (2 * (degree i + 1)))) : ℤ) : ℂ)) * H q' else 0
  simp only [map_one, Units.val_one, Int.cast_one, Finset.prod_const_one, one_mul]
  dsimp only [H]
  rw [← hsupport, hw, ← hc]
  split_ifs
  · rw [hsign]
    calc
      _ = (A * A) * (weight (planeTopContourOutput q) *
          (planeExternalSign (planeTopContourWick q') *
            planeConnectedPfaffian C (planeTopContourWick q') (planeTopContourOutput q)) *
          ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2) := by ring
      _ = _ := by rw [hA, one_mul]
  · rfl

/-- The normalized finite determinant average pays exactly the product
of the vertex factorials whenever the canonical expanded order is
summable. Each permuted summand inherits its summability by reindexing. -/
theorem planeTopContourAverage_of_summable {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hskew : ∀ a b, C a b = -C b a)
    (offset : PlaneSlot degree → Position) (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hs : Summable (fun q : PlaneTopContourDatum degree m =>
      planeTopContourTerm C offset weight (fun _ => 1) q)) :
    (∏ i, ((2 * (degree i + 1)).factorial : ℂ)⁻¹) *
      (∑' q : PlaneTopContourDatum degree m, ∑ σ, planeTopContourTerm C offset weight σ q) =
      ∑' q : PlaneTopContourDatum degree m, planeTopContourTerm C offset weight (fun _ => 1) q := by
  let F := planeTopContourTerm C offset weight (fun _ => 1)
  have hp (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
      planeTopContourTerm C offset weight σ =
        F ∘ planeTopContourPermute (Equiv.sigmaCongrRight σ) :=
    funext (planeTopContourTerm_permute C hskew offset weight σ)
  rw [Summable.tsum_finsetSum (fun σ _ => by
    rw [hp]
    exact (Equiv.summable_iff _).mpr hs)]
  have he (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
      (∑' q : PlaneTopContourDatum degree m, planeTopContourTerm C offset weight σ q) =
      ∑' q, F q := by
    calc
      _ = ∑' q, F (planeTopContourPermute (Equiv.sigmaCongrRight σ) q) :=
        tsum_congr (fun q => congrFun (hp σ) q)
      _ = _ := (planeTopContourPermute (Equiv.sigmaCongrRight σ)).tsum_eq F
  change (∏ i, ((2 * (degree i + 1)).factorial : ℂ)⁻¹) *
    (∑ σ, ∑' q : PlaneTopContourDatum degree m, planeTopContourTerm C offset weight σ q) = _
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_prod]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  have hh (i : Fin (s + 1)) : ((2 * (degree i + 1)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  simp only [inv_mul_cancel₀ (hh _), Finset.prod_const_one, one_mul]

end TiltedIsing.Impl.Reference.GMT17Native

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernel
public import TiltedIsing.Impl.RG.RenormalizedTreeFields
import Mathlib.Tactic

/-! # Power counting for the sampled quadratic displacement defect -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

private theorem witnessEndpoint_wordDerivativeSum
    {m l : ℕ} (a : GaussianOccurrenceFamily (Fin m) l) (label : Fin l → JetLeg) :
    (∑ i : Fin m, ∑ k : Fin (a.words i).length, (label ((a.words i).get k)).2.order) =
      ∑ k : Fin l, (label k).2.order := by
  calc
    _ = ∑ j : Σ i : Fin m, Fin (a.words i).length, (label (a.wordSlotsEquiv j)).2.order := by
      rw [Fintype.sum_sigma]
      rfl
    _ = _ := a.wordSlotsEquiv.sum_comp fun k => (label k).2.order

private theorem witnessEndpoint_wordLengthSum
    {m l : ℕ} (a : GaussianOccurrenceFamily (Fin m) l) :
    (∑ i : Fin m, (a.words i).length) = l := by
  simpa [Fintype.card_sigma] using Fintype.card_congr a.wordSlotsEquiv

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The quadratic defect at scale `s` has one
factor `s / V` after the input rows are expressed in their
dimensionless units. Every contracted slot contributes the Gram
reserve `√cΓ / ρ`. The only remaining momentum loss is bounded by
`max 1 U ^ 4` for the two outgoing derivative labels. -/
theorem witnessEndpoint_sampledQuadraticUnits_le
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 2))
    (label : Fin (q + q + 2) → JetLeg) (order : Equiv.Perm (Fin 2))
    (s ρ cΓ : ℝ) (hs : 0 < s) (hρ : 0 < ρ) (hc : 0 < cΓ)
    (U Λ : ℝ) (hU : 0 ≤ U) (hΛ : 0 ≤ Λ) (V : ℝ) (hV : 0 ≤ V) :
    let b (i : Fin q) := Fin.castAdd 2 (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd 2 (Fin.natAdd q i)
    let e (i : Fin 2) := Fin.natAdd (q + q) (order i)
    let dout := (label (e 0)).2.order + (label (e 1)).2.order
    let din := (∑ i, (label (b i)).2.order) + ∑ i, (label (w i)).2.order
    let rowScale (i : Fin (r + 1)) :=
      (s ^ 2)⁻¹ * (ρ * Real.sqrt s) ^ (a.words i).length *
        s ^ (∑ k : Fin (a.words i).length, (label ((a.words i).get k)).2.order)
    (cΓ * s) ^ q * s ^ din * (V⁻¹ * (U * s) ^ dout) * (Λ / s ^ 2) ^ r ≤
      (s / V * ((max 1 U) ^ 4 / ρ ^ 2) * Λ ^ r * (Real.sqrt cΓ / ρ) ^ (q + q)) *
        ∏ i, rowScale i := by
  intro b w e dout din rowScale
  have hderiv : din + dout = ∑ k, (label k).2.order := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hout := Equiv.sum_comp order (fun i => (label (Fin.natAdd (q + q) i)).2.order)
    simpa only [b, w, e, din, dout, Fin.sum_univ_two, add_assoc] using
      congrArg (fun x => ((∑ i, (label (b i)).2.order) + ∑ i, (label (w i)).2.order) + x) hout
  have hUout : U ^ dout ≤ (max 1 U) ^ 4 := by
    have hd : dout ≤ 4 := Nat.add_le_add (label (e 0)).2.property (label (e 1)).2.property
    exact (pow_le_pow_left₀ hU (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hd)
  have hrs : (∏ i, rowScale i) =
      ((s ^ 2)⁻¹) ^ (r + 1) * ((ρ * Real.sqrt s) ^ (q + q + 2) * s ^ (din + dout)) := by
    unfold rowScale
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      witnessEndpoint_wordLengthSum, witnessEndpoint_wordDerivativeSum, ← hderiv]
    ring
  have hsqrt (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
      Real.sqrt x ^ (n + n) = x ^ n := by
    rw [← two_mul, pow_mul, Real.sq_sqrt hx]
  have hcGram : (Real.sqrt cΓ / ρ) ^ (q + q) = cΓ ^ q / (ρ ^ q * ρ ^ q) := by
    rw [div_pow, hsqrt cΓ hc.le, pow_add]
  have hl : (ρ * Real.sqrt s) ^ (q + q + 2) =
      ρ ^ q * ρ ^ q * ρ ^ 2 * (s ^ q * s) := by
    rw [mul_pow, pow_add _ (q + q) 2, pow_add ρ q q, pow_add (Real.sqrt s) (q + q) 2,
      hsqrt s hs.le, Real.sq_sqrt hs.le]
  calc
    _ = (s / V * (U ^ dout / ρ ^ 2) * Λ ^ r * (Real.sqrt cΓ / ρ) ^ (q + q)) *
        ∏ i, rowScale i := by
      rw [hrs, hcGram, hl, mul_pow cΓ s, mul_pow U s, div_pow, inv_pow, pow_succ, pow_add s din dout]
      field_simp
      ring
    _ ≤ _ := by gcongr

end TiltedIsing.Impl.Transfer

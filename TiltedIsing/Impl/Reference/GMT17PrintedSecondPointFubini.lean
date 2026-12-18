-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointSeries
import Mathlib.Tactic

/-! # Absolute reassembly over the rooted parent data and child coefficient fibers -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

private theorem ennreal_tsum_fin_product {n : ℕ} {I : Fin n → Type}
    (f : ∀ i, I i → ℝ≥0∞) :
    (∑' k : ∀ i, I i, ∏ i, f i (k i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero =>
    let : Fintype (∀ i : Fin 0, I i) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv I).tsum_eq (fun k => ∏ i, f i (k i)), ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ← ih (fun i => f i.succ), ← ENNReal.tsum_mul_right]

/-- The parent insertion count, rooted test word, and full internal datum. -/
abbrev SecondParentDatum (d : ℕ) := Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d

/-- Restore the complete point word of a selected parent child. -/
noncomputable def secondParentInputWord {d : ℕ} (i : SecondParentDatum d) (j : Fin (i.1 + 1)) :
    Fin (2 * (i.2.2.degree j + 1)) → Leg :=
  fun k => planeDatumLeg i.2.2 i.2.1.val ⟨j, k⟩

private theorem secondOrderedWickSymbol_factor (K : PlaneKernel) (z : ℂ)
    {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (i : SecondParentDatum d) :
    secondOrderedWickSymbol K z c i k =
      secondOrderedWickSymbol (fun _ _ => 1) z c i k *
        ∏ j, K (i.2.2.degree j) (secondParentInputWord i j) := by
  unfold secondOrderedWickSymbol planeWickTerm
  split_ifs
  · simp
  · simp only [one_mul, Finset.prod_mul_distrib]
    rw [show (∏ j, K (i.2.2.degree j) (secondParentInputWord i j)) =
      ∏ j, K (i.2.2.degree j) (fun b => planeDatumLeg i.2.2 i.2.1.val ⟨j, b⟩) from rfl]
    ring

private theorem complex_enorm_prod {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖∏ i, f i‖ₑ = ∏ i, ‖f i‖ₑ := by
  simp only [← ofReal_norm, norm_prod]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg _

/-- A resolved preparation of each incoming point kernel may be expanded
through the entire ordered signed second-shell series. A finite joint
Wick mass of an absolute coefficient envelope controls the outer
parent sum, including every valence and all placements. -/
theorem secondOrderedWickSymbol_hasSum_expanded_of_jointMass {d : ℕ}
    (K Q : PlaneKernel) (z : ℂ)
    (I : ∀ m, (Fin (2 * (m + 1)) → Leg) → Type)
    (a : ∀ m w, I m w → ℂ)
    (ha : ∀ m w, HasSum (a m w) (K m w))
    (hQ : ∀ m w, (∑' t, ‖a m w t‖ₑ) ≤ ‖Q m w‖ₑ)
    (hMass : (∑' s : ℕ, ∑' i, planeSecondWickMass Q z s d i) < ⊤)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let J (i : SecondParentDatum d) :=
      ∀ j : Fin (i.1 + 1), I (i.2.2.degree j) (secondParentInputWord i j)
    let term (i : SecondParentDatum d) (t : J i) :=
      secondOrderedWickSymbol (fun _ _ => 1) z c i k *
        ∏ j, a (i.2.2.degree j) (secondParentInputWord i j) (t j)
    Summable (fun u : Σ i, J i => ‖term u.1 u.2‖) ∧
      HasSum (fun u : Σ i, J i => term u.1 u.2)
        (∑' i : SecondParentDatum d, secondOrderedWickSymbol K z c i k) ∧
      (∑' u : Σ i, J i, ‖term u.1 u.2‖ₑ) ≤ ((2 * (d + 1)).factorial : ℝ≥0∞) *
        ∑' s : ℕ, ∑' i, planeSecondWickMass Q z s d i := by
  intro J term
  let B (i : SecondParentDatum d) := ((2 * (d + 1)).factorial : ℝ≥0∞) *
    planeSecondWickMass Q z i.1 d i.2
  have hB : (∑' i, B i) < ⊤ := by
    simp only [B, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_sigma' (fun i : SecondParentDatum d => planeSecondWickMass Q z i.1 d i.2)]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hMass
  have hAbs (i : SecondParentDatum d) : (∑' t : J i, ‖term i t‖ₑ) ≤ B i := by
    calc
      _ = ‖secondOrderedWickSymbol (fun _ _ => 1) z c i k‖ₑ *
          ∏ j : Fin (i.1 + 1), ∑' t, ‖a (i.2.2.degree j) (secondParentInputWord i j) t‖ₑ := by
        simp only [term, enorm_mul, complex_enorm_prod, ENNReal.tsum_mul_left]
        exact congrArg (‖secondOrderedWickSymbol (fun _ _ => 1) z c i k‖ₑ * ·)
          (ennreal_tsum_fin_product
            (fun j : Fin (i.1 + 1) => fun t => ‖a (i.2.2.degree j) (secondParentInputWord i j) t‖ₑ))
      _ ≤ ‖secondOrderedWickSymbol (fun _ _ => 1) z c i k‖ₑ *
          ∏ j : Fin (i.1 + 1), ‖Q (i.2.2.degree j) (secondParentInputWord i j)‖ₑ :=
        mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ => hQ _ _)
      _ = ‖secondOrderedWickSymbol Q z c i k‖ₑ := by
        have h := congrArg (fun v : ℂ => ‖v‖ₑ) (secondOrderedWickSymbol_factor Q z c k i)
        rw [enorm_mul, complex_enorm_prod] at h
        exact h.symm
      _ ≤ B i := enorm_secondOrderedWickSymbol_le Q z c i k
  have hJoint : (∑' u : Σ i, J i, ‖term u.1 u.2‖ₑ) ≤ ∑' i, B i := by
    rw [ENNReal.tsum_sigma' (fun u : Σ i, J i => ‖term u.1 u.2‖ₑ)]
    exact ENNReal.tsum_le_tsum hAbs
  have hNorm := hJoint.trans_lt hB
  have hSummable : Summable fun u : Σ i, J i => ‖term u.1 u.2‖ := by
    simpa only [toReal_enorm] using ENNReal.summable_toReal hNorm.ne
  have hFiber (i : SecondParentDatum d) :
      HasSum (term i) (secondOrderedWickSymbol K z c i k) := by
    let g (j : Fin (i.1 + 1)) := a (i.2.2.degree j) (secondParentInputWord i j)
    have hg (j : Fin (i.1 + 1)) : Summable fun t => ‖g j t‖ := by
      have hf := (hQ (i.2.2.degree j) (secondParentInputWord i j)).trans_lt enorm_lt_top
      simpa only [g, toReal_enorm] using ENNReal.summable_toReal hf.ne
    have hv (j : Fin (i.1 + 1)) : (∑' t, g j t) =
        K (i.2.2.degree j) (secondParentInputWord i j) := (ha _ _).tsum_eq
    rw [secondOrderedWickSymbol_factor, ← show (∏ j, ∑' t, g j t) =
      ∏ j, K (i.2.2.degree j) (secondParentInputWord i j) from Finset.prod_congr rfl fun j _ => hv j]
    exact (hasSum_fin_product g hg).mul_left _
  have hsum := hSummable.of_norm.hasSum
  refine ⟨hSummable, (hsum.sigma hFiber).tsum_eq ▸ hsum, hJoint.trans_eq ?_⟩
  simp only [B, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_sigma' (fun i : SecondParentDatum d => planeSecondWickMass Q z i.1 d i.2)]

end TiltedIsing.Impl.Reference.GMT17Printed

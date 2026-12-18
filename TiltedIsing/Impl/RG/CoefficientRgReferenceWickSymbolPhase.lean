-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactIntegral
import Mathlib.Tactic

/-! # Cancellation of contracted leg phases in the complete spectral product -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A product of single-leg factors over all the vertex words splits
into the factors for the matched pairs and those for the retained
legs. This is a partition of occurrences, including self-lines and
multiple lines between the same vertices. -/
theorem GaussianOccurrenceFamily.routedLegPhase_prod
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin n → Fin 4) (c : Fin 4 → ℂ) :
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    (∏ v, ∏ i, c (b (A.routedSlotsEquiv d hd ⟨v, i⟩))) =
      (∏ e, c (jetBlackLabel (w e)) * c (jetWhiteLabel (w e))) * ∏ i, c (α i) := by
  intro b
  rw [← Fintype.prod_sigma']
  change (∏ i : Σ v, Fin (d v + 2), c (b (A.routedSlotsEquiv d hd i))) = _
  rw [Equiv.prod_comp (A.routedSlotsEquiv d hd) (fun i => c (b i))]
  simp only [b, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply]
  rw [← Equiv.prod_comp σ (fun e => c (jetBlackLabel (w (σ.symm e)))),
    ← Finset.prod_mul_distrib]
  simp only [Equiv.symm_apply_apply]

/-- When an adapted symmetry transforms the incoming symbols by
products of their single-leg phases, only the retained phases survive.
Each actual line cancels the phases of its black and white
occurrences. The input phases need only hold on the nonzero line
support. The original color restrictions stay inside the product
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgReferenceRoutedSymbol_phase_of_vertexPhases
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (w w' : Fin q → Fin 2) (α α' : Fin n → Fin 4)
    (u u' : Fin n → ℝ × ℝ) (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (k k' : Fin q → ReferenceSamplingPlane) (c : Fin 4 → ℂ) :
    let L (f : Fin q → Fin 2) (x : Fin q → ReferenceSamplingPlane) (e : Fin q) :=
      criticalComplexShells D z true j (f e) (referenceWickAngularMomentum (x e))
    let b (f : Fin q → Fin 2) (a : Fin n → Fin 4) :=
      Fin.append (Fin.append (jetBlackLabel ∘ f ∘ σ.symm) (jetWhiteLabel ∘ f)) a
    let ℓ (x : Fin q → ReferenceSamplingPlane) (p : Fin n → ℝ × ℝ) :=
      Fin.append (Fin.append (referenceWickAngularMomentum ∘ x ∘ σ.symm)
        (referenceWickAngularMomentum ∘ x)) p
    let slot (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
    let B (f : Fin q → Fin 2) (a : Fin n → Fin 4) (p : Fin n → ℝ × ℝ)
        (x : Fin q → ReferenceSamplingPlane) (v : Fin r) :=
      if mask v (b f a ∘ slot v) then
        (K v).symbol (d v + 1) (b f a ∘ slot v) (ℓ x p ∘ slot v) else 0
    let phase (e : Fin q) := c (jetBlackLabel (w e)) * c (jetWhiteLabel (w e))
    (∀ e, L w' k' e = (phase e)⁻¹ * L w k e) →
    (∀ e, phase e ≠ 0) →
    ((∀ e, L w k e ≠ 0) → ∀ v,
      B w' α' u' k' v = (∏ i, c (b w α (slot v i))) * B w α u k v) →
    coefficientRgReferenceRoutedSymbol D z j A σ w' α' u' d hd K mask k' =
      (∏ i, c (α i)) * coefficientRgReferenceRoutedSymbol D z j A σ w α u d hd K mask k := by
  intro L b ℓ slot B phase hline hphase hvertex
  change (∏ e, L w' k' e) * (∏ v, B w' α' u' k' v) =
    (∏ i, c (α i)) * ((∏ e, L w k e) * ∏ v, B w α u k v)
  by_cases h : ∀ e, L w k e ≠ 0
  · simp only [hline, hvertex h, Finset.prod_mul_distrib]
    have hh := A.routedLegPhase_prod d hd σ w α c
    change (∏ v, ∏ i, c (b w α (slot v i))) =
      (∏ e, phase e) * ∏ i, c (α i) at hh
    rw [hh, Finset.prod_inv_distrib]
    have hp : (∏ e, phase e) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun e _ => hphase e)
    calc
      _ = (∏ e, phase e)⁻¹ * (∏ e, phase e) *
          ((∏ i, c (α i)) * ((∏ e, L w k e) * ∏ v, B w α u k v)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hp, one_mul]
  · push Not at h
    obtain ⟨e, he⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ e) he,
      Finset.prod_eq_zero (Finset.mem_univ e) (by rw [hline, he, mul_zero])]
    simp only [zero_mul, mul_zero]

end TiltedIsing.Impl.RG

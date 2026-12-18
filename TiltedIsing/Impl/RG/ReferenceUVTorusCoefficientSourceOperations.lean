-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
public import TiltedIsing.Impl.RG.ReferenceUVSourceTrace
import Mathlib.Tactic

/-! # Source traces on the lifted coefficient family

The deleted sources are the two appended slots of opposite
chirality. All remaining coordinate slots can provide the output anchor.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical

/-- Embed the surviving slots into the family with two appended sources. -/
@[expose] def referenceUV_keepSourcePair {f q : ℕ} :
    (Fin f ⊕ Fin q) → (Fin f ⊕ Fin (q+2)) :=
  Sum.map id (Fin.castAdd 2)

/-- Drop the appended sources while staying in the frame of the chosen
surviving slot. The source trace may charge either coincidence diagonal. -/
@[expose] def referenceUV_dropSourcePair {f q : ℕ} (j : Fin f ⊕ Fin q)
    (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) : (Fin f ⊕ Fin q) → ℝ × ℝ :=
  referenceUV_reanchor j (x ∘ referenceUV_keepSourcePair)

/-- The two appended sources enter the interaction through this periodic
displacement. The lifted field coordinates are untouched. -/
@[expose] def referenceUV_sourcePairDisplacement {f q : ℕ} (L : ℝ)
    (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) : ReferenceUVSquareTorus L :=
  referenceUV_toSquareTorus L
    (x (Sum.inr (Fin.natAdd q 0)) - x (Sum.inr (Fin.natAdd q 1)))

/-- Trace an opposite-chirality source pair against the torus potential.
The integers count sources of each chirality in the output monomial. -/
@[expose] noncomputable def referenceUV_torusSourcePairTrace
    {f q : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_traceSourcePair μ v (referenceUV_sourcePairDisplacement L)
    (referenceUV_dropSourcePair j)
    (Finset.univ.filter (fun i => χ i = true)).card
    (Finset.univ.filter (fun i => χ i = false)).card

/-- Change the source normalization from all ordered chirality words to
a single word of the specified chirality multidegree. -/
@[expose] noncomputable def referenceUV_torusCoefficientMultidegree
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (q.choose (Finset.univ.filter fun i => χ i = true).card : ℂ) •
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j

/-- The opposite-source trace of the degree-indexed cutoff family. The
input is anchored at the slot that survives in the specified output frame. -/
@[expose] noncomputable def referenceUV_torusCoefficientTrace
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_torusSourcePairTrace L v χ j
    (referenceUV_torusCoefficientMultidegree (r := r) L hL v
      (Fin.addCases χ (fun i : Fin 2 => decide (i = 0))) α M h n
      (referenceUV_keepSourcePair j))

/-- A trace evaluated on any measurable set of surviving positions is
the weighted integral over its entire preimage in the input measure. -/
theorem referenceUV_torusSourcePairTrace_apply
    {f q : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
    (B : Set ((Fin f ⊕ Fin q) → ℝ × ℝ)) (hB : MeasurableSet B)
    (F : ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) → ℂ)
    (hF : F = fun x =>
      (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
      (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
      v (referenceUV_sourcePairDisplacement L x))
    (hi : μ.Integrable F) :
    referenceUV_torusSourcePairTrace L v χ j μ B =
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.restrict (referenceUV_dropSourcePair j ⁻¹' B)] := by
  have hd : Measurable (referenceUV_dropSourcePair j) :=
    (referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_keepSourcePair i))
  unfold referenceUV_torusSourcePairTrace referenceUV_traceSourcePair
  rw [VectorMeasure.map_apply _ hd hB, ← hF, VectorMeasure.withDensity_apply hi]

/-- Restore two coefficient configurations with the two marked sources
at relative displacement `d`, remove those sources, and pin at `j`.
The two factors use their own marked sources as incoming anchors. -/
@[expose] def referenceUV_restoreSourceProduct {f₁ f₂ q₁ q₂ : ℕ}
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (p : ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ×
      ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) × (ℝ × ℝ)) :
    (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ :=
  referenceUV_reanchor j <| Sum.elim
    (Fin.addCases (fun i => p.1 (Sum.inl i)) (fun i => p.2.1 (Sum.inl i) + p.2.2))
    (Fin.addCases (fun i => p.1 (Sum.inr (Fin.castAdd 1 i)))
      (fun i => p.2.1 (Sum.inr (Fin.castAdd 1 i)) + p.2.2))

/-- The source product on a specified lifted chart. Haar displacement
is integrated against the periodic potential, and all surviving diagonal
mass of either factor is carried by the restored measure. -/
@[expose] noncomputable def referenceUV_torusSourceProductOnChart
    {f₁ f₂ q₁ q₂ : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_joinCoefficients μ ν (volume.restrict (Metric.closedBall 0 (L/2)))
    (fun d => v (referenceUV_toSquareTorus L (-d))) (referenceUV_restoreSourceProduct j)

theorem referenceUV_restoreSourceProduct_measurable {f₁ f₂ q₁ q₂ : ℕ}
    (j : Fin (f₁ + f₂) ⊕ Fin (q₁ + q₂)) :
    Measurable (referenceUV_restoreSourceProduct j) := by
  let P := ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ×
    ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) × (ℝ × ℝ)
  apply (referenceUV_reanchor_measurable j).comp
  apply Measurable.of_eval
  intro i
  rcases i with i | i
  · refine Fin.addCases (motive := fun i => Measurable (fun p : P =>
      (Fin.addCases (fun k => p.1 (Sum.inl k))
        (fun k => p.2.1 (Sum.inl k) + p.2.2) i : ℝ × ℝ))) ?_ ?_ i
    · intro k
      simpa only [P, Fin.addCases_left, Function.comp_def] using (measurable_pi_apply (Sum.inl k)).comp measurable_fst
    · intro k
      simpa only [P, Fin.addCases_right, Function.comp_def, Pi.add_apply] using
        (((measurable_pi_apply (Sum.inl k)).comp measurable_snd.fst).fun_add measurable_snd.snd)
  · refine Fin.addCases (motive := fun i => Measurable (fun p : P =>
      (Fin.addCases (fun k => p.1 (Sum.inr (Fin.castAdd 1 k)))
        (fun k => p.2.1 (Sum.inr (Fin.castAdd 1 k)) + p.2.2) i : ℝ × ℝ))) ?_ ?_ i
    · intro k
      simpa only [P, Fin.addCases_left, Function.comp_def] using
        (measurable_pi_apply (Sum.inr (Fin.castAdd 1 k))).comp measurable_fst
    · intro k
      simpa only [P, Fin.addCases_right, Function.comp_def, Pi.add_apply] using
        (((measurable_pi_apply (Sum.inr (Fin.castAdd 1 k))).comp measurable_snd.fst).fun_add
          measurable_snd.snd)

/-- Join two coefficients differentiated at their marked opposite
source slots. The coupling orders of the two factors are independent. -/
@[expose] noncomputable def referenceUV_torusCoefficientSourceProductOnChart
    {r₁ r₂ f₁ f₂ q₁ q₂ : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (α₁ : Fin f₁ → Bool × Bool) (α₂ : Fin f₂ → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  let W₁ := referenceUV_torusCoefficientMultidegree (r := r₁) L hL v
    (Fin.addCases χ₁ (fun _ : Fin 1 => true)) α₁ M h n (Sum.inr (Fin.natAdd q₁ 0))
  let W₂ := referenceUV_torusCoefficientMultidegree (r := r₂) L hL v
    (Fin.addCases χ₂ (fun _ : Fin 1 => false)) α₂ M h n (Sum.inr (Fin.natAdd q₂ 0))
  let m₁ := (Finset.univ.filter (fun i => χ₁ i = true)).card + 1
  let m₂ := (Finset.univ.filter (fun i => χ₂ i = false)).card + 1
  referenceUV_torusSourceProductOnChart L v j ((m₁ : ℂ) • W₁) ((m₂ : ℂ) • W₂)

end TiltedIsing.Impl.RG

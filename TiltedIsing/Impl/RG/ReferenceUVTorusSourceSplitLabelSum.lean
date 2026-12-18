-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTraceProductSpeciesSplit
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusLowProductIntegral
import TiltedIsing.Impl.RG.FirstSourcesSquarefreeConvolution
import Mathlib.Tactic

/-! # The exact coupling sum for one source-label split -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- A labeled block assigned its own unmarked source list gives the
single-marked cumulant of that list and of its number of coupling labels. -/
theorem referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock
    {r q q' d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (C : Finset (Fin r)) (J : Finset (Fin q)) (t : Fin q' ↪ Fin q)
    (ht : (Finset.univ : Finset (Fin q')).map t = J)
    (ω : Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let a := Fin.natAdd (r+q) (if ω then (1 : Fin 3) else 2)
    referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
      (insert a (referenceUV_bareLabelSubset C J)) z =
    referenceUV_torusOneMarkedCumulant (r := C.card) L hL M h n v (χ ∘ t) (φ ∘ t) P ω
      (if ω then z.1 else z.2) := by
  intro a
  have hC := referenceUV_finsetLabelEmbedding_map_univ C
  rw [referenceUV_bareLabelSubset_eq_map_of_restrictions C J (referenceUV_finsetLabelEmbedding C) t hC ht]
  exact referenceUV_torusMarkedLabeledCumulant_eq_oneMarked L hL M h n v hv hev χ φ hφ
    (referenceUV_finsetLabelEmbedding C) t P ω z

private theorem coupling_label_factor (r k q₁ q₂ : ℕ) (hk : k ≤ r) :
    (r.factorial : ℂ)⁻¹ * (r.choose k : ℂ) =
      (((q₁+1).factorial : ℂ) * ((q₂+1).factorial : ℂ)) *
      (((k.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹ *
       (((r-k).factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹) := by
  have hF : (((r.choose k) : ℕ) : ℂ) * (k.factorial : ℂ) * ((r-k).factorial : ℂ) =
      (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hx (x : ℕ) : (x.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero x
  field_simp [hx]
  linear_combination hF

set_option backward.isDefEq.respectTransparency false in
/-- For one fixed division of the source labels, the coupling labels
sum to the ordinary convolution of bare-coupling orders. The two
remaining factorials belong to the source lists including their marks. -/
theorem referenceUV_torusMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
    {r q q₁ q₂ f₁ f₂ d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (J : Finset (Fin q)) (t₁ : Fin q₁ ↪ Fin q) (t₂ : Fin q₂ ↪ Fin q)
    (ht₁ : (Finset.univ : Finset (Fin q₁)).map t₁ = J)
    (ht₂ : (Finset.univ : Finset (Fin q₂)).map t₂ = Finset.univ \ J)
    (u : Finset (Fin (2*d)))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ₁ := referenceUV_appendMarkedColor (χ ∘ t₁) true
    let χ₂ := referenceUV_appendMarkedColor (χ ∘ t₂) false
    let W₁ k (β : Fin f₁ → Bool × Bool) := referenceUV_torusRestoredCoefficient (r := k)
      L hL v χ₁ β M h n (.inr (Fin.last q₁))
    let W₂ k (β : Fin f₂ → Bool × Bool) := referenceUV_torusRestoredCoefficient (r := k)
      L hL v χ₂ β M h n (.inr (Fin.last q₂))
    let a := Fin.natAdd (r+q) (1 : Fin 3)
    let b := Fin.natAdd (r+q) (2 : Fin 3)
    let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
    let E := referenceUV_exteriorComponent (d := d)
    (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
      (∑ C : Finset (Fin r),
        ∫ z : T × T, v (z.1-z.2) •
          (E f₁ (K (insert a (referenceUV_bareLabelSubset C J)) z) *
            E f₂ (K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z))) =
    (((q₁+1).factorial : ℂ) * ((q₂+1).factorial : ℂ)) *
      ∑ k ∈ Finset.range (r+1), ∑ β₁, ∑ β₂,
        ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append (φ ∘ t₁) (φ ∘ t₂)) x
          ∂[B; referenceUV_restoredSourceProduct L v (W₁ k β₁) (W₂ (r-k) β₂)] := by
  classical
  intro T B Q χ₁ χ₂ W₁ W₂ a b K E
  let F (k : ℕ) := referenceUV_torusOneMarkedCumulant (r := k) L hL M h n v (χ ∘ t₁) (φ ∘ t₁) P true
  let G (k : ℕ) := referenceUV_torusOneMarkedCumulant (r := k) L hL M h n v (χ ∘ t₂) (φ ∘ t₂) P false
  have ha (C : Finset (Fin r)) (z : T × T) :
      K (insert a (referenceUV_bareLabelSubset C J)) z = F C.card z.1 :=
    referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P C J t₁ ht₁ true z
  have hb' (C : Finset (Fin r)) (z : T × T) :
      K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z =
        G (Finset.univ \ C).card z.2 :=
    referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P
      (Finset.univ \ C) (Finset.univ \ J) t₂ ht₂ false z
  simp_rw [ha, hb', map_sum]
  let D (k l : ℕ) := (monomialBasis d).coord u
    (∫ z : T × T, v (z.1-z.2) • (E f₁ (F k z.1) * E f₂ (G l z.2)))
  have hc := firstSource_subset_card_convolution (Finset.univ : Finset (Fin r)) D
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hc
  change (r.factorial : ℂ)⁻¹ * (∑ C : Finset (Fin r), D C.card (Finset.univ \ C).card) = _
  simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hc ⊢
  rw [hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have H := referenceUV_torusRestoredMarkedProduct_pair_exterior (r₁ := k) (r₂ := r-k)
    L hL M h n v hv hev (χ ∘ t₁) (χ ∘ t₂) (φ ∘ t₁) (φ ∘ t₂)
    (fun i => hφ (t₁ i)) (fun i => hφ (t₂ i)) (fun i => hb (t₁ i)) (fun i => hb (t₂ i)) u
    (.inr (Fin.last q₁) : Fin f₁ ⊕ Fin (q₁+1)) (.inr (Fin.last q₂) : Fin f₂ ⊕ Fin (q₂+1)) P
  change (∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append (φ ∘ t₁) (φ ∘ t₂)) x
    ∂[B; referenceUV_restoredSourceProduct L v (W₁ k β₁) (W₂ (r-k) β₂)]) =
    (((k.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹ *
      (((r-k).factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹) * D k (r-k) at H
  rw [H, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, coupling_label_factor r k q₁ q₂ (by have h' := Finset.mem_range.mp hk; omega)]

end TiltedIsing.Impl.RG

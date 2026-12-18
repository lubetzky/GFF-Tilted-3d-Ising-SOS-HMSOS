-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedLowSector
import Mathlib.Tactic

/-! # Summing retained label sectors of one marked Wick datum -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators Classical

/-- The localized Wick pairing over all compatible labels of one complete
datum. The label-sector norms sum to the product of the total spectral
masses of the retained fields, with the same centered mass budget
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearTest_lowPairing_norm_le_of_centeredMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    {R L M : ℝ} (hL : 1 ≤ L) (hR : R ≤ L * s)
    (φ : JetLowFamily R d.external)
    (hM : ∀ q : Fin d.external → ℂ, (∀ t, ‖q t‖ ≤ R) →
      Summable (sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U) ∧
        (∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U v) ≤ M) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let i : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 0)
    let l : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 1)
    let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
    let A := Fin (d.pairs + d.pairs + d.external) → JetLeg
    let z (α : A) (x : X) := fun j => (α j, x j)
    let w (α : A) (x : X) := sourceRGMarkedOccurrenceAssignment (z α x) i l 0
    let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
    let K (α : A) (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput a d.mask U root
      (fun j => α ((a.words root).get j)) (y ∘ b.symm)
    let J (α : A) (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a *
        ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput a d.mask U u
          (fun j => α ((a.words u).get j)) (fun j => (v ((a.words u).get j)).2)
    let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a (fun f j => g.value
        (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
    let Y (x : X) := x ∘ sourceRetainedBlock d.pairs d.external
    let order (α : A) (t : Fin d.external) := (α (sourceRetainedBlock d.pairs d.external t)).2
    let lead (α : A) (t : Fin d.external) := (α (sourceRetainedBlock d.pairs d.external t)).1
    let good (α : A) :=
      (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
        d.mask root (fun j => α ((a.words root).get j))
    let term (α : A) :=
      if good α then ∑' x, (K α (P x) - sourceBilinearLocal (K α) (P x)) *
        (J α (w α x) * V (z α x)) * ∏ t, φ.jetValue t (lead α t, order α t) (Y x t)
      else 0
    ‖∑ α, term α‖ ≤
      (L ^ (2 * d.external) * ((s ^ 2 * (d.external.factorial : ℝ)) * M)) *
        ∏ t, ∑ v : Fin 4, ∫ q, ‖(φ t v).density q‖ ∂(φ t v).spectralMeasure := by
  intro a i l X A z w P K J V Y order lead good term
  let c := L ^ (2 * d.external) * ((s ^ 2 * (d.external.factorial : ℝ)) * M)
  let mass (t : Fin d.external) (v : Fin 4) := ∫ q, ‖(φ t v).density q‖ ∂(φ t v).spectralMeasure
  let termAt (label : Fin d.external → Fin 4) (α : A) :=
    if lead α = label then term α else 0
  have hAt (label : Fin d.external → Fin 4) :
      ‖∑ α, termAt label α‖ ≤ c * ∏ t, mass t (label t) := by
    let F (α : A) (x : X) :=
      if good α ∧ lead α = label then
        (K α (P x) - sourceBilinearLocal (K α) (P x)) * (J α (w α x) * V (z α x))
      else 0
    have hterm (α : A) :
        termAt label α = ∑' x, F α x * ∏ t, φ.jetValue t (label t, order α t) (Y x t) := by
      by_cases he : lead α = label
      · by_cases ha : good α
        · have hyes : good α ∧ lead α = label := ⟨ha, he⟩
          simp only [termAt, term, F, ite_eq_left he, ite_eq_left ha, ite_eq_left hyes]
          exact tsum_congr fun x => by rw [he]
        · have hno : ¬(good α ∧ lead α = label) := fun h => ha h.1
          simp only [termAt, term, F, ite_eq_left he, ite_eq_right ha, ite_eq_right hno,
            zero_mul, tsum_zero]
      · have hno : ¬(good α ∧ lead α = label) := fun h => he h.2
        simp only [termAt, F, ite_eq_right he, ite_eq_right hno, zero_mul, tsum_zero]
    simp_rw [hterm]
    exact d.bilinearTest_lowSector_norm_le_of_centeredMass
      g G hs₁ root b U pivot hb₀ hU hL hR φ label hM
  have hsum : (∑ α, term α) = ∑ label : Fin d.external → Fin 4, ∑ α, termAt label α := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    simp [termAt, eq_comm]
  rw [hsum]
  calc
    _ ≤ ∑ label : Fin d.external → Fin 4, ‖∑ α, termAt label α‖ := norm_sum_le _ _
    _ ≤ ∑ label : Fin d.external → Fin 4, c * ∏ t, mass t (label t) :=
      Finset.sum_le_sum fun label _ => hAt label
    _ = _ := by rw [← Finset.mul_sum, ← Fintype.prod_sum]

end TiltedIsing.Impl.RG

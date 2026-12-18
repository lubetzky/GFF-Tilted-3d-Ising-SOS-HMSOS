-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularScalarProductMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedDifference
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVTorusScalarProjectionMass
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

/-! # The signed two-source split in the raw and half-smoothed scalar masses -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private abbrev ScalarTuple := (Fin 0 ⊕ Fin 2) → ℝ × ℝ

private theorem scalarDisplacement_project_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (R : VectorMeasure (ReferenceUVSquareTorus L) ℂ →ₗ[ℂ]
      VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    (hR : ∀ μ [IsFiniteMeasure μ.variation], R (μ.map Neg.neg) = (R μ).map Neg.neg)
    (W : (Fin 2 → Bool) → (Fin 0 → Bool × Bool) → (Fin 0 ⊕ Fin 2) → VectorMeasure ScalarTuple ℂ)
    (hW : ∀ c b a, IsFiniteMeasure (W c b a).variation)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) (E : ℝ≥0∞) :
    let D := referenceUV_torusScalarDisplacement L
    let mass U := packet7C3ScalarEdgeMass L κ (R (U.map D))
    (∀ c b a, mass (W c b a) ≤ E) → mass (referenceUV_symmetrizeCoefficient W χ α j) ≤ E := by
  classical
  intro D mass hmass
  let S : VectorMeasure ScalarTuple ℂ →ₗ[ℂ] VectorMeasure (ReferenceUVSquareTorus L) ℂ :=
    R.comp (VectorMeasure.mapₗ D)
  let v := referenceUV_torusScalarEdgeWeight L κ
  have hp (U : VectorMeasure ScalarTuple ℂ) [IsFiniteMeasure U.variation]
      (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) :
      mass (U.map (fun x => x ∘ p.sumCongr t)) ≤ mass U := by
    let P (x : ScalarTuple) := x ∘ p.sumCongr t
    have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr t i)
    have hD := referenceUV_torusScalarDisplacement_measurable L
    change packet7C3ScalarEdgeMass L κ (R ((U.map P).map D)) ≤ _
    rw [referenceUV_vectorMeasure_map_comp U P D hP hD]
    rcases finTwo_perm_choices t with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · have h : D ∘ P = D := by
        funext x
        simp [Function.comp_apply, D, P, referenceUV_torusScalarDisplacement, h₀, h₁]
      rw [h]
    · have h : D ∘ P = Neg.neg ∘ D := by
        funext x
        let Q := referenceUV_toSquareTorus L
        change Q (x (.inr (t 1))-x (.inr (t 0))) = -Q (x (.inr 1)-x (.inr 0))
        rw [h₀,h₁]
        change Q (x (.inr 0)-x (.inr 1)) = Q (-(x (.inr 1)-x (.inr 0)))
        rw [neg_sub]
      rw [h, ← referenceUV_vectorMeasure_map_comp U D Neg.neg hD measurable_neg, hR]
      exact referenceUV_torusScalarEdgeVariation_map_neg_le L κ _
  let B (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) :=
    (W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t)
  have he : referenceUV_symmetrizeCoefficient W χ α j =
      (2 : ℂ)⁻¹ • ∑ p : Equiv.Perm (Fin 0), ∑ t : Equiv.Perm (Fin 2), B p t := by
    have hs (p : Equiv.Perm (Fin 0)) : (p.sign : ℂ) = 1 := by
      rw [Subsingleton.elim p 1, Equiv.Perm.sign_one]
      simp
    simp [referenceUV_symmetrizeCoefficient, hs, Nat.factorial, B]
  rw [he]
  change (∫⁻ z, v z ∂(S ((2 : ℂ)⁻¹ • ∑ p, ∑ t, B p t)).variation) ≤ E
  simp only [map_smul, map_sum, VectorMeasure.variation_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul]
  have hB (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) : mass (B p t) ≤ E := by
    have := hW (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)
    exact (hp _ p t).trans (hmass _ _ _)
  calc
    _ ≤ ‖((2 : ℂ)⁻¹)‖ₑ * ∑ p, ∑ t, mass (B p t) :=
      mul_le_mul' le_rfl ((weightedVariation_finsetSum_le v _ _).trans
        (Finset.sum_le_sum fun _ _ => weightedVariation_finsetSum_le v _ _))
    _ ≤ ‖((2 : ℂ)⁻¹)‖ₑ * ∑ _ : Equiv.Perm (Fin 0), ∑ _ : Equiv.Perm (Fin 2), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hB _ _)
    _ = E := by
      have hc : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm, Complex.norm_two]; norm_num
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_zero, Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private theorem scalarSplitDifference_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (R : VectorMeasure (ReferenceUVSquareTorus L) ℂ →ₗ[ℂ]
      VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    (hR : ∀ μ [IsFiniteMeasure μ.variation], R (μ.map Neg.neg) = (R μ).map Neg.neg)
    (r : ℕ) (T T' : ℕ → (Fin 2 → Bool) → (Fin 0 → Bool × Bool) → (Fin 0 ⊕ Fin 2) →
      VectorMeasure ScalarTuple ℂ)
    (hfin : ∀ k c b a, IsFiniteMeasure (T k c b a).variation)
    (hfin' : ∀ k c b a, IsFiniteMeasure (T' k c b a).variation)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) (E : ℕ → ℝ≥0∞) :
    let D := referenceUV_torusScalarDisplacement L
    let mass U := packet7C3ScalarEdgeMass L κ (R (U.map D))
    (∀ k c b a, mass (T k c b a - T' k c b a) ≤ E k) →
    mass (referenceUV_symmetrizeCoefficient (fun c b a => ∑ k ∈ Finset.range (r+1), T k c b a) χ α j -
      referenceUV_symmetrizeCoefficient (fun c b a => ∑ k ∈ Finset.range (r+1), T' k c b a) χ α j) ≤
      ∑ k ∈ Finset.range (r+1), E k := by
  intro D mass hE
  let I := Finset.range (r+1)
  let U c b a k := T k c b a - T' k c b a
  let A c b a := ∑ k ∈ I, U c b a k
  have hU c b a k : IsFiniteMeasure (U c b a k).variation := by
    have := hfin k c b a
    have := hfin' k c b a
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hA c b a : IsFiniteMeasure (A c b a).variation := by
    have : IsFiniteMeasure (∑ k ∈ I, (U c b a k).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun k _ => (hU c b a k).measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  have he : referenceUV_symmetrizeCoefficient A χ α j =
      referenceUV_symmetrizeCoefficient (fun c b a => ∑ k ∈ I, T k c b a) χ α j -
        referenceUV_symmetrizeCoefficient (fun c b a => ∑ k ∈ I, T' k c b a) χ α j := by
    unfold A U
    simp_rw [Finset.sum_sub_distrib]
    exact referenceUV_symmetrizeCoefficient_sub _ _ χ α j
  change mass (_ - _) ≤ ∑ k ∈ I, E k
  rw [← he]
  apply scalarDisplacement_project_le L κ R hR A hA χ α j
  intro c b a
  let S : VectorMeasure ScalarTuple ℂ →ₗ[ℂ] VectorMeasure (ReferenceUVSquareTorus L) ℂ :=
    R.comp (VectorMeasure.mapₗ D)
  change (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
    ∂(S (∑ k ∈ I, U c b a k)).variation) ≤ _
  rw [map_sum]
  exact (weightedVariation_finsetSum_le _ _ _).trans (Finset.sum_le_sum fun k _ => hE k c b a)

/-- At a fixed coupling order, the projected scalar split obeys both
half-variance difference bounds. The sums over color and order are taken
after each difference of signed input coefficients. -/
theorem nativeUVC3TopScalarSplitProduct_difference_halfVariance_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hu : Continuous (nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))))
    (heu : ∀ z, nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) (-z) =
      nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) z)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let u := nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))
    let H := nativeUVC3TopSmoothedScalarMass L κ u hu
    let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
    let U k t n (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL hw t h n k c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    let F (A : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ → ℝ≥0∞) k l :=
      ∑ c : Fin 2 → Bool, ∑ d : Fin 2 → Bool,
        (H (U k top M c - U k top' M' c) * A (U l top M d) +
          H (U k top' M' c) * A (U l top M d - U l top' M' d))
    let P t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r L width hL hw t h n χ α j
    packet7C3ScalarEdgeMass L κ ((P top M-P top' M').map (referenceUV_torusScalarDisplacement L)) ≤
      ∑ k ∈ Finset.range (r+1), F H k (r-k) ∧
      H (P top M-P top' M') ≤ ∑ k ∈ Finset.range (r+1), F Y k (r-k) := by
  intro v u H Y U F P
  let D := referenceUV_torusScalarDisplacement L
  let q := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ u
  let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
  have : IsFiniteMeasure q.variation := referenceUV_torusContinuousDensity_finiteVariation L u hu
  have : IsFiniteMeasure ρ.variation := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let R := referenceUV_torusScalarRightConvolve L q
  have hR (V : VectorMeasure (ReferenceUVSquareTorus L) ℂ) [IsFiniteMeasure V.variation] :
      R (V.map Neg.neg) = (R V).map Neg.neg := by
    unfold R
    rw [referenceUV_torusScalarRightConvolve_apply, referenceUV_torusScalarRightConvolve_apply,
      referenceUV_torusScalarConvolution_map_neg, referenceUV_torusPotentialDensity_map_neg_eq L u hu heu]
  let T t n k := nativeUVC3TopPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r k L width hL hw t h n
  let left (c : Fin 2 → Bool) := referenceUV_appendMarkedColor (c ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true
  let right (c : Fin 2 → Bool) := referenceUV_appendMarkedColor (c ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false
  have hT t n k c (b : Fin 0 → Bool × Bool) a :
      T t n k c b a = referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
        L v a (U k t n (left c)) (U (r-k) t n (right c)) := by
    unfold T U nativeUVC3TopPinnedSourceSplitTerm
    rw [show b ∘ (Fin.castAdd 0 : Fin 0 → Fin 0) = Fin.elim0 from Subsingleton.elim _ _,
      show b ∘ (Fin.natAdd 0 : Fin 0 → Fin 0) = Fin.elim0 from Subsingleton.elim _ _]
    rfl
  have hU k t n c : IsFiniteMeasure (U k t n c).variation := by
    have : Nonempty (Fin (k+2)) := ⟨⟨0, by omega⟩⟩
    exact topCoefficient_finiteVariation L hL width hw hv t h n c _ (.inr 1)
  have hpin k t n c : ∀ᵐ x ∂(U k t n c).variation, x (.inr 1) = 0 :=
    nativeUVC3TopCoefficient_pin_ae L width hL hw hv t h n c _ (.inr 1)
  have hfin t n k c b a : IsFiniteMeasure (T t n k c b a).variation := by
    rw [hT]
    have := hU k t n (left c)
    have := hU (r-k) t n (right c)
    exact referenceUV_torusScalarProduct_finiteVariation L v hv a _ _
  have hcost A k c d :
      H (U k top M c - U k top' M' c) * A (U (r-k) top M d) +
        H (U k top' M' c) * A (U (r-k) top M d - U (r-k) top' M' d) ≤ F A k (r-k) := by
    let cost c d := H (U k top M c - U k top' M' c) * A (U (r-k) top M d) +
      H (U k top' M' c) * A (U (r-k) top M d - U (r-k) top' M' d)
    exact (Finset.single_le_sum (f := cost c) (fun _ _ => zero_le) (Finset.mem_univ d)).trans
      (Finset.single_le_sum (f := fun c => ∑ d, cost c d) (fun _ _ => zero_le) (Finset.mem_univ c))
  have order k c b a :
      let δ := T top M k c b a - T top' M' k c b a
      packet7C3ScalarEdgeMass L κ (δ.map D) ≤ F H k (r-k) ∧
        H δ ≤ F Y k (r-k) := by
    dsimp only
    rw [hT, hT]
    let A := U k top M (left c)
    let A' := U k top' M' (left c)
    let B := U (r-k) top M (right c)
    let B' := U (r-k) top' M' (right c)
    have := hU k top M (left c)
    have := hU k top' M' (left c)
    have := hU (r-k) top M (right c)
    have := hU (r-k) top' M' (right c)
    have Bnd := nativeUVTorusScalarSourceProduct_difference_halfVariance_le L width hL hw hside κ hκ a
      A A' B B' (hpin _ _ _ _) (hpin _ _ _ _) (hpin _ _ _ _) (hpin _ _ _ _)
    let Q := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v a
    let δ := Q A B-Q A' B'
    have hAQ : IsFiniteMeasure (Q A B).variation := referenceUV_torusScalarProduct_finiteVariation L v hv a A B
    have hAQ' : IsFiniteMeasure (Q A' B').variation := referenceUV_torusScalarProduct_finiteVariation L v hv a A' B'
    have : IsFiniteMeasure δ.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have : IsFiniteMeasure (A-A').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have : IsFiniteMeasure (B-B').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have hH (V : VectorMeasure ScalarTuple ℂ) [IsFiniteMeasure V.variation] :
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q (V.map D)) = H V :=
      congrArg (packet7C3ScalarEdgeMass L κ) (referenceUV_torusScalarConvolution_comm L q (V.map D))
    have hY (V : VectorMeasure ScalarTuple ℂ) [IsFiniteMeasure V.variation] :
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L ρ (V.map D)) = Y V :=
      congrArg (packet7C3ScalarEdgeMass L κ) (referenceUV_torusScalarConvolution_comm L ρ (V.map D))
    change packet7C3ScalarEdgeMass L κ (δ.map D) ≤ _ ∧ H δ ≤ _
    refine ⟨?_, ?_⟩
    · have h := Bnd.1
      dsimp only at h
      change _ ≤ packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q ((A-A').map D)) *
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q (B.map D)) +
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q (A'.map D)) *
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q ((B-B').map D)) at h
      rw [hH, hH, hH, hH] at h
      exact h.trans (hcost H k (left c) (right c))
    · have h := Bnd.2
      dsimp only at h
      change packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q (δ.map D)) ≤
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q ((A-A').map D)) *
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L ρ (B.map D)) +
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L q (A'.map D)) *
        packet7C3ScalarEdgeMass L κ (referenceUV_torusScalarConvolution L ρ ((B-B').map D)) at h
      rw [hH, hH, hY, hH, hY] at h
      exact h.trans (hcost Y k (left c) (right c))
  constructor
  · exact scalarSplitDifference_le L κ (LinearMap.id) (fun _ => rfl) r
      (T top M) (T top' M') (hfin top M) (hfin top' M') χ α j (fun k => F H k (r-k))
      (fun k c b a => (order k c b a).1)
  · exact scalarSplitDifference_le L κ R hR r
      (T top M) (T top' M') (hfin top M) (hfin top' M') χ α j (fun k => F Y k (r-k))
      (fun k c b a => (order k c b a).2)

end TiltedIsing.Impl.Reference

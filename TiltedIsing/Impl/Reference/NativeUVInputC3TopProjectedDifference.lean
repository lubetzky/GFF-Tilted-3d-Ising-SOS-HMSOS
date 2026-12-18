-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSourceSplitPinned
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedProductMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceSplitDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusActualScalarProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

/-! # Weighted cutoff differences of the projected transported source products -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The weighted mass on the pinned one-source quadratic sector. -/
@[expose] noncomputable def nativeUVC3TopOneSourceMass
    (L κ : ℝ) [Fact (0 < L)] (W : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂W.variation

/-- The weighted mass of the two-source displacement after smoothing. -/
@[expose] noncomputable def nativeUVC3TopSmoothedScalarMass
    (L κ : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (W : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
    ∂(referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v) W).variation

/-- The two projected cutoff products have the same linear
convolution bound, regardless of which input carries the fermions. -/
theorem nativeUVC3TopMixedSplitProduct_difference_mass_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    let U k t n (c : Fin 1 → Bool) (d : Fin 2 → Bool × Bool) :=
      nativeUVC3TopCoefficient L width hL hw t h n k c d (.inr (0 : Fin 1))
    let V l t n c := nativeUVC3TopCoefficient L width hL hw t h n l c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr (1 : Fin 2))
    let F (k l : ℕ) := ∑ c : Fin 1 → Bool, ∑ c' : Fin 2 → Bool, ∑ d : Fin 2 → Bool × Bool,
      (nativeUVC3TopOneSourceMass L κ (U k top M c d - U k top' M' c d) *
        nativeUVC3TopSmoothedScalarMass L κ v hv (V l top M c') +
      nativeUVC3TopOneSourceMass L κ (U k top' M' c d) *
        nativeUVC3TopSmoothedScalarMass L κ v hv (V l top M c' - V l top' M' c'))
    let P t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L width hL hw t h n χ α (.inl j)
    let Q t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L width hL hw t h n χ α (.inl j)
    (∫⁻ x, w x ∂(P top M-P top' M').variation) ≤ (∑ k ∈ Finset.range (r+1), F k (r-k)) ∧
      (∫⁻ x, w x ∂(Q top M-Q top' M').variation) ≤ (∑ k ∈ Finset.range (r+1), F k (r-k)) := by
  intro v w U V F P Q
  let K := Finset.range (r+1)
  let E := ∑ k ∈ K, F k (r-k)
  have H (G G' : ℕ → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
      (d : ℕ → ℝ≥0∞) (hd : ∀ k ∈ K, (∫⁻ x, w x ∂(G k-G' k).variation) ≤ d k) :
      (∫⁻ x, w x ∂((∑ k ∈ K, G k)-(∑ k ∈ K, G' k)).variation) ≤ ∑ k ∈ K, d k := by
    rw [← Finset.sum_sub_distrib]
    refine (lintegral_mono' (VectorMeasure.variation_finsetSum_le K _) le_rfl).trans ?_
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_le_sum hd
  have hs : (∑ k ∈ K, F (r-k) k) = E := by
    unfold E K
    let g (k : ℕ) := F (r-k) k
    rw [← Finset.sum_range_reflect g (r+1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    change F (r-(r+1-1-k)) (r+1-1-k) = _
    rw [Nat.add_sub_cancel, show r-(r-k) = k by omega]
  let cost k l c c' d :=
    nativeUVC3TopOneSourceMass L κ (U k top M c d - U k top' M' c d) *
      nativeUVC3TopSmoothedScalarMass L κ v hv (V l top M c') +
    nativeUVC3TopOneSourceMass L κ (U k top' M' c d) *
      nativeUVC3TopSmoothedScalarMass L κ v hv (V l top M c' - V l top' M' c')
  have hcost (k l : ℕ) (c : Fin 1 → Bool) (c' : Fin 2 → Bool) (d : Fin 2 → Bool × Bool) :
      cost k l c c' d ≤ F k l := by
    calc
      _ ≤ ∑ β, cost k l c c' β :=
        Finset.single_le_sum (f := fun β => cost k l c c' β) (fun _ _ => zero_le) (Finset.mem_univ d)
      _ ≤ ∑ b, ∑ β, cost k l c b β :=
        Finset.single_le_sum (f := fun b => ∑ β, cost k l c b β) (fun _ _ => zero_le) (Finset.mem_univ c')
      _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b, ∑ β, cost k l a b β)
        (fun _ _ => zero_le) (Finset.mem_univ c)
  constructor
  · unfold P nativeUVC3TopPinnedSourceSplitProduct
    apply oneSource_projectedDifference_le L κ _ _ E _ χ α j
    intro c d j'
    apply H _ _ (fun k => F k (r-k))
    intro k _
    unfold nativeUVC3TopPinnedSourceSplitTerm
    rw [show d ∘ (Fin.natAdd 2 : Fin 0 → Fin 2) = Fin.elim0 from Subsingleton.elim _ _]
    let c₁ := referenceUV_appendMarkedColor (c ∘ (Fin.castAdd 1 : Fin 0 → Fin 1)) true
    let c₂ := referenceUV_appendMarkedColor (c ∘ (Fin.natAdd 0 : Fin 1 → Fin 1)) false
    exact ((nativeUVC3TopMixedProduct_difference_mass_le k (r-k) L width hL hw
      top top' h M M' hv hev κ hκ c₁ c₂ (d ∘ Fin.castAdd 0) j').1).trans
      (hcost k (r-k) c₁ c₂ (d ∘ Fin.castAdd 0))
  · unfold Q nativeUVC3TopPinnedSourceSplitProduct
    apply oneSource_projectedDifference_le L κ _ _ E _ χ α j
    intro c d j'
    rw [← hs]
    apply H _ _ (fun k => F (r-k) k)
    intro k _
    unfold nativeUVC3TopPinnedSourceSplitTerm
    rw [show d ∘ (Fin.castAdd 2 : Fin 0 → Fin 2) = Fin.elim0 from Subsingleton.elim _ _]
    let c₁ := referenceUV_appendMarkedColor (c ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) false
    let c₂ := referenceUV_appendMarkedColor (c ∘ (Fin.castAdd 0 : Fin 1 → Fin 1)) true
    exact ((nativeUVC3TopMixedProduct_difference_mass_le (r-k) k L width hL hw
      top top' h M M' hv hev κ hκ c₁ c₂ (d ∘ Fin.natAdd 0) j').2).trans
      (hcost (r-k) k c₁ c₂ (d ∘ Fin.natAdd 0))

/-- The projected scalar product gives the same signed order convolution
in the Gaussian-smoothed displacement norm. Each summand changes only
one of its two incoming scalar kernels. -/
theorem nativeUVC3TopScalarSplitProduct_difference_smoothedMass_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
    let U k t n (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL hw t h n k c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    let F k l := ∑ c : Fin 2 → Bool, ∑ d : Fin 2 → Bool,
      (Y (U k top M c - U k top' M' c) * Y (U l top M d) +
        Y (U k top' M' c) * Y (U l top M d - U l top' M' d))
    let P t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) r L width hL hw t h n χ α j
    Y (P top M-P top' M') ≤ ∑ k ∈ Finset.range (r+1), F k (r-k) := by
  classical
  intro v Y U F P
  letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
  let w := referenceUV_torusScalarEdgeWeight L κ
  let K := Finset.range (r+1)
  let R t n k := nativeUVC3TopPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0)
    (q₁ := 1) (q₂ := 1) r k L width hL hw t h n
  let W c b a := ∑ k ∈ K, (R top M k c b a-R top' M' k c b a)
  let E := ∑ k ∈ K, F k (r-k)
  let left (c : Fin 2 → Bool) := referenceUV_appendMarkedColor (c ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true
  let right (c : Fin 2 → Bool) := referenceUV_appendMarkedColor (c ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false
  have hR t n k c (b : Fin 0 → Bool × Bool) a :
      R t n k c b a =
        referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v a
          (U k t n (left c)) (U (r-k) t n (right c)) := by
    unfold R U nativeUVC3TopPinnedSourceSplitTerm
    rw [show b ∘ (Fin.castAdd 0 : Fin 0 → Fin 0) = Fin.elim0 from Subsingleton.elim _ _,
      show b ∘ (Fin.natAdd 0 : Fin 0 → Fin 0) = Fin.elim0 from Subsingleton.elim _ _]
    rfl
  have hU k t n c : IsFiniteMeasure (U k t n c).variation := by
    have : Nonempty (Fin (k+2)) := ⟨⟨0, by omega⟩⟩
    exact topCoefficient_finiteVariation L hL width hw hv t h n c _ (.inr 1)
  have hfinite t n k c b a : IsFiniteMeasure (R t n k c b a).variation := by
    rw [hR]
    have := hU k t n (left c)
    have := hU (r-k) t n (right c)
    exact referenceUV_torusScalarProduct_finiteVariation L v hv a _ _
  have hf c b a : IsFiniteMeasure (W c b a).variation := by
    let D k := R top M k c b a - R top' M' k c b a
    have hD k : IsFiniteMeasure (D k).variation := by
      have := hfinite top M k c b a
      have := hfinite top' M' k c b a
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have : IsFiniteMeasure (∑ k ∈ K, (D k).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun k _ => (hD k).measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le K D)
  have he : referenceUV_symmetrizeCoefficient W χ α j = P top M - P top' M' := by
    unfold W P nativeUVC3TopPinnedSourceSplitProduct
    simp_rw [Finset.sum_sub_distrib]
    exact referenceUV_symmetrizeCoefficient_sub _ _ χ α j
  have hW c b a : (∫⁻ z, w z ∂(S (W c b a)).variation) ≤ E := by
    unfold W
    rw [map_sum]
    apply (lintegral_mono' (VectorMeasure.variation_finsetSum_le _ _) le_rfl).trans
    rw [lintegral_finsetSum_measure]
    apply Finset.sum_le_sum
    intro k _
    rw [hR, hR]
    let D (i l : Fin 2 → Bool) :=
      Y (U k top M i - U k top' M' i) * Y (U (r-k) top M l) +
        Y (U k top' M' i) * Y (U (r-k) top M l - U (r-k) top' M' l)
    have hd : D (left c) (right c) ≤ F k (r-k) := calc
      _ ≤ ∑ l, D (left c) l :=
        Finset.single_le_sum (f := D (left c)) (fun _ _ => zero_le) (Finset.mem_univ (right c))
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ l, D i l)
        (fun _ _ => zero_le) (Finset.mem_univ (left c))
    exact (nativeUVC3TopScalarProduct_difference_smoothedMass_le k (r-k) L width hL hw
      top top' h M M' hv hev κ hκ (left c) (right c) a).trans hd
  rw [← he]
  refine (referenceUV_torusScalarSmoothDisplacement_project_le L κ v hv hev W hf χ α j).trans ?_
  calc
    _ ≤ ‖((2 : ℂ)⁻¹)‖ₑ * ∑ _ : Equiv.Perm (Fin 0), ∑ _ : Equiv.Perm (Fin 2), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hW _ _ _)
    _ = E := by
      have hc : ‖(2 : ℂ)‖ₑ = 2 := by
        rw [← ofReal_norm, Complex.norm_two]
        norm_num
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_zero, Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end TiltedIsing.Impl.Reference

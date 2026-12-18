-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCofactors
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # Positive propagation marks at a BBF integrand -/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- At a fixed forest interpolation point, differentiating an integrand
marks either one tree line or one entry of the leftover determinant.
The cofactors remain signed determinants. -/
theorem jetBBFIntegrand_hasDerivAt {ι : Type*} {n : ℕ}
    (s : Finset ι) (g : ι → ℝ → ℂ) (dg : ι → ℂ)
    (M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (θ : ℝ)
    (hg : ∀ e ∈ s, HasDerivAt (g e) (dg e) θ)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (dM i j) θ) :
    HasDerivAt (fun t => (∏ e ∈ s, g e t) * (M t).det)
      ((∑ e ∈ s, ((∏ f ∈ s.erase e, g f θ) * dg e) * (M θ).det) +
       ∑ j, ∑ i, (∏ e ∈ s, g e θ) * jetGramEntryMark (M θ) dM i j) θ := by
  have hp := HasDerivAt.fun_finsetProd hg
  have hd := shortMemoryDeterminant_hasDerivAt M dM θ hM
  simpa only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← jetGramEntryMark_sum_eq_variation] using
    hp.fun_mul hd

/-- Count the individual residual marks without unfolding the Gram determinant
into Wick permutations. Each cofactor uses n left and n right vectors. -/
theorem jetGramEntryMark_sum_norm_le_of_uniform_rows
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : Fin (n + 1) → H) (dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {u d : ℝ} (hu : 0 ≤ u)
    (hA : ∀ i, ‖A i‖ ≤ u) (hB : ∀ j, ‖B j‖ ≤ u)
    (hM : ∀ i j, ‖dM i j‖ ≤ d * u ^ 2) :
    (∑ j, ∑ i, ‖jetGramEntryMark (Matrix.of fun i j => inner ℂ (A i) (B j)) dM i j‖) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * d * u ^ (2 * (n + 1)) := by
  refine (jetGramEntryMark_sum_norm_le A B dM).trans ?_
  have hp (v : Fin n → H) (hv : ∀ i, ‖v i‖ ≤ u) : (∏ i, ‖v i‖) ≤ u ^ n := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun (i : Fin n) _ => norm_nonneg (v i))
        (fun i _ => hv i) : (∏ i, ‖v i‖) ≤ ∏ _ : Fin n, u)
  have h (i j : Fin (n + 1)) :
      ‖dM i j‖ * ((∏ a : Fin n, ‖A (i.succAbove a)‖) *
        ∏ b : Fin n, ‖B (j.succAbove b)‖) ≤ d * u ^ (2 * (n + 1)) := by
    calc
      _ ≤ d * u ^ 2 * (u ^ n * u ^ n) :=
        mul_le_mul (hM i j)
          (mul_le_mul (hp _ (fun a => hA _)) (hp _ (fun b => hB _)) (by positivity)
            (pow_nonneg hu _))
          (by positivity) ((norm_nonneg _).trans (hM i j))
      _ = _ := by rw [← pow_add, mul_assoc, ← pow_add]; congr 2; omega
  calc
    _ ≤ ∑ _j : Fin (n + 1), ∑ _i : Fin (n + 1), d * u ^ (2 * (n + 1)) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h i j
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two]; ring

/-- Positive first-variation bound before integrating interpolation
parameters or summing vertex data. The line weights are independent of
the values of the ordinary lines, so an ordinary line may vanish. -/
theorem jetBBFIntegrand_marked_sum_norm_le
    {ι : Type*} {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (g dg : ι → ℂ) (w : ι → ℝ)
    (A B : Fin (n + 1) → H) (dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ w i) (hdg : ∀ i ∈ s, ‖dg i‖ ≤ d * w i)
    (hA : ∀ i, ‖A i‖ ≤ u) (hB : ∀ j, ‖B j‖ ≤ u)
    (hM : ∀ i j, ‖dM i j‖ ≤ d * u ^ 2) :
    let M := Matrix.of (fun i j => inner ℂ (A i) (B j))
    (∑ e ∈ s, ‖((∏ f ∈ s.erase e, g f) * dg e) * M.det‖) +
      (∑ j, ∑ i, ‖(∏ e ∈ s, g e) * jetGramEntryMark M dM i j‖) ≤
        d * ((s.card : ℝ) + ((n + 1 : ℕ) : ℝ) ^ 2) * (∏ e ∈ s, w e) * u ^ (2 * (n + 1)) := by
  let M := Matrix.of (fun i j => inner ℂ (A i) (B j))
  let W := ∏ e ∈ s, w e
  have hw (e) (he : e ∈ s) : 0 ≤ w e := (norm_nonneg _).trans (hg e he)
  have hW : 0 ≤ W := Finset.prod_nonneg hw
  have hprod : (∏ e ∈ s, ‖g e‖) ≤ W :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hg
  have hdet : ‖M.det‖ ≤ u ^ (2 * (n + 1)) := by
    calc
      _ ≤ (∏ i, ‖A i‖) * ∏ j, ‖B j‖ := gramHadamardNode (n + 1) A B
      _ ≤ (u ^ (n + 1)) * u ^ (n + 1) := by
        have hA' : (∏ i, ‖A i‖) ≤ u ^ (n + 1) := by
          simpa using Finset.prod_le_prod₀ (s := Finset.univ)
            (fun i _ => norm_nonneg (A i)) (fun i _ => hA i)
        have hB' : (∏ i, ‖B i‖) ≤ u ^ (n + 1) := by
          simpa using Finset.prod_le_prod₀ (s := Finset.univ)
            (fun i _ => norm_nonneg (B i)) (fun i _ => hB i)
        exact mul_le_mul hA' hB' (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hline (e) (he : e ∈ s) : ‖(∏ f ∈ s.erase e, g f) * dg e‖ ≤ d * W := by
    simp only [norm_mul, norm_prod]
    calc
      _ ≤ (∏ f ∈ s.erase e, w f) * (d * w e) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => hg i (Finset.mem_of_mem_erase hi)))
          (hdg e he) (norm_nonneg _) (Finset.prod_nonneg (fun i hi => hw i (Finset.mem_of_mem_erase hi)))
      _ = _ := by rw [show W = w e * ∏ f ∈ s.erase e, w f from (Finset.mul_prod_erase _ _ he).symm]; ring
  change (∑ e ∈ s, ‖((∏ f ∈ s.erase e, g f) * dg e) * M.det‖) +
    (∑ j, ∑ i, ‖(∏ e ∈ s, g e) * jetGramEntryMark M dM i j‖) ≤ _
  have hlines : (∑ e ∈ s, ‖((∏ f ∈ s.erase e, g f) * dg e) * M.det‖) ≤
      (s.card : ℝ) * (d * W * u ^ (2 * (n + 1))) := by
    calc
      _ ≤ ∑ e ∈ s, d * W * u ^ (2 * (n + 1)) := by
        apply Finset.sum_le_sum
        intro e he
        rw [norm_mul]
        exact mul_le_mul (hline e he) hdet (norm_nonneg _) (mul_nonneg hd hW)
      _ = _ := by simp
  have hentries : (∑ j, ∑ i, ‖(∏ e ∈ s, g e) * jetGramEntryMark M dM i j‖) ≤
      W * (((n + 1 : ℕ) : ℝ) ^ 2 * d * u ^ (2 * (n + 1))) := by
    simp only [norm_mul, norm_prod, ← Finset.mul_sum]
    exact mul_le_mul hprod (jetGramEntryMark_sum_norm_le_of_uniform_rows A B dM hu hA hB hM)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hW
  exact (add_le_add hlines hentries).trans_eq (by change _ = _ * _ * W * _; ring)

/-- A summable bound on all separately differentiated activities
justifies differentiating the signed sum of marked contributions. -/
theorem jetMarkedActivities_hasDerivAt_tsum_of_summable_envelope
    {ι : Type*} (F dF : ι → ℂ → ℂ) (M : ι → ℝ) (hM : Summable M)
    (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i θ, θ ∈ U → HasDerivAt (F i) (dF i θ) θ)
    (hder : ∀ i θ, θ ∈ U → ‖dF i θ‖ ≤ M i)
    (θ₀ θ : ℂ) (hθ₀ : θ₀ ∈ U) (h₀ : Summable (fun i => F i θ₀)) (hθ : θ ∈ U) :
    HasDerivAt (fun t => ∑' i, F i t) (∑' i, dF i θ) θ :=
  hasDerivAt_tsum_of_isPreconnected hM hU hUc hF hder hθ₀ h₀ hθ

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### jetBBFIntegrand_marked_sum_norm_le

```lean
theorem jetBBFIntegrand_marked_sum_norm_le
    {ι : Type*} {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (g dg : ι → ℂ) (w : ι → ℝ)
    (A B : Fin (n + 1) → H) (dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ w i) (hdg : ∀ i ∈ s, ‖dg i‖ ≤ d * w i)
    (hA : ∀ i, ‖A i‖ ≤ u) (hB : ∀ j, ‖B j‖ ≤ u)
    (hM : ∀ i j, ‖dM i j‖ ≤ d * u ^ 2) :
    let M := Matrix.of (fun i j => inner ℂ (A i) (B j))
    (∑ e ∈ s, ‖((∏ f ∈ s.erase e, g f) * dg e) * M.det‖) +
      (∑ j, ∑ i, ‖(∏ e ∈ s, g e) * jetGramEntryMark M dM i j‖) ≤
        d * ((s.card : ℝ) + ((n + 1 : ℕ) : ℝ) ^ 2) * (∏ e ∈ s, w e) * u ^ (2 * (n + 1))
```

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The first sum is over individual tree lines, the second over individual matrix entries with their signed minors. The signed determinant remains grouped inside each cofactor. The conclusion is pointwise in the interpolation and spatial variables.
-/

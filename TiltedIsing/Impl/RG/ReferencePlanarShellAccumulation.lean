-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAssembledBlockBudget
public import TiltedIsing.Impl.RG.ReferencePlanarShellVariationWeightScale
import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusMeasure
import Mathlib.Tactic

/-! # Accumulation on the same wrapped torus chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Decreasing the spatial scale and the torus side by the same ratio
decreases the scaled quotient Steiner weight. -/
theorem referencePlanar_scaledTorusSteinerWeight_mono
    {I : Type*} [Fintype I] [Nonempty I] (L s t δ : ℝ)
    [Fact (0 < s*L)] [Fact (0 < t*L)] (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (hst : s ≤ t) (hδ : 0 ≤ δ) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight (s*L) δ (fun i => s • x i) ≤
      referenceUV_torusSteinerWeight (t*L) δ (fun i => t • x i) := by
  classical
  have hp : 0 < s*L := mul_pos hs hL
  have hq : 0 < t*L := mul_pos ht hL
  let E := AddCircle.equivAddCircle (t*L) (s*L) hq.ne' hp.ne'
  let F : ReferenceUVSquareTorus (t*L) → ReferenceUVSquareTorus (s*L) := Prod.map E E
  have hnorm (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (z : ℝ) :
      ‖((z * (q⁻¹ * p) : ℝ) : AddCircle p)‖ = (p/q) * ‖(z : AddCircle q)‖ := by
    obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ p = a*q :=
      ⟨p/q, div_pos hp hq, (div_mul_cancel₀ _ hq.ne').symm⟩
    rw [show z * (q⁻¹ * (a*q)) = a*z by field_simp]
    rw [AddCircle.norm_coe_mul, abs_of_pos ha, mul_div_cancel_right₀ _ hq.ne']
  have hcoe (z : ℝ × ℝ) :
      F (referenceUV_toSquareTorus (t*L) z) =
        referenceUV_toSquareTorus (s*L) ((s/t) • z) := by
    apply Prod.ext <;>
      simp only [F, E, referenceUV_toSquareTorus, Prod.map_apply, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, AddCircle.equivAddCircle_apply_mk] <;>
      congr 1 <;> field_simp
  have hcontract (u v : ReferenceUVSquareTorus (t*L)) : dist (F u) (F v) ≤ dist u v := by
    have hdiff : F (u-v) = F u-F v := Prod.ext (map_sub E u.1 v.1) (map_sub E u.2 v.2)
    rw [dist_eq_norm, dist_eq_norm, ← hdiff]
    let z := referenceUV_squareCellLift (t*L) (u-v)
    have hz : referenceUV_toSquareTorus (t*L) z = u-v :=
      referenceUV_squareCellLift_quotient (t*L) _
    rw [← hz]
    have hr : s*L/(t*L) ≤ 1 :=
      (div_le_iff₀ hq).2 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hst hL.le)
    simp only [F, E, referenceUV_toSquareTorus, Prod.map_apply, Prod.norm_def,
      AddCircle.equivAddCircle_apply_mk, hnorm _ _ hp hq]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hr)
      (mul_le_of_le_one_left (norm_nonneg _) hr)
  have hx (i : I) : F (referenceUV_toSquareTorus (t*L) (t • x i)) =
      referenceUV_toSquareTorus (s*L) (s • x i) := by
    rw [hcoe, smul_smul, div_mul_cancel₀ _ ht.ne']
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  apply ENNReal.ofReal_le_ofReal
  let X := Finset.univ.image (fun i => referenceUV_toSquareTorus (t*L) (t • x i))
  have hX : X.Nonempty := Finset.univ_nonempty.image _
  have h := referencePlanar_steinerWeight_image_le F hcontract X hX δ hδ
  have he : F ∘ (fun i => referenceUV_toSquareTorus (t*L) (t • x i)) =
      fun i => referenceUV_toSquareTorus (s*L) (s • x i) := funext hx
  simpa only [X, Finset.image_image, he] using h

/-- A weighted variation bound for each wrapped shell increment and for
the empty-band defect bounds the entire finite band at its lower scale.
All the terms are measured with the same wrapping map. -/
theorem referencePlanar_p115_bandVariation_le_of_shellBudgets
    {r f q : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (σw : ℤ → ℝ) (hσw : ∀ k, 0 < σw k) (hmono : Monotone σw)
    (base : ℝ≥0∞) (B : ℕ → ℝ≥0∞) :
    let W (k : ℤ) (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :=
      letI : Fact (0 < σw k * L) := ⟨mul_pos (hσw k) hL⟩
      referenceUV_torusSteinerWeight (σw k * L) δ (fun i => σw k • x i)
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let D (k : ℤ) (n : ℕ) :=
      referenceUV_torusCoefficient (r := r) L hL v χ α M k n j -
        wrap (referencePlanar_widthCoefficient (r := r) w χ α k n j)
    (∫⁻ x, W (h + N) x ∂(D (h+N) 0).variation) ≤ base →
    (∀ n < N, (∫⁻ x, W (h+N-n) x
      ∂(D (h+N-n-1) (1+n) - D (h+N-n) n).variation) ≤ B n) →
    (∫⁻ x, W h x ∂(D h N).variation) ≤ base + ∑ n ∈ Finset.range N, B n := by
  intro W wrap D hbase hB
  haveI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have hweightMono (k l : ℤ) (hkl : k ≤ l) (x : (Fin f ⊕ Fin q) → ℝ × ℝ) : W k x ≤ W l x := by
    letI : Fact (0 < σw k*L) := ⟨mul_pos (hσw k) hL⟩
    letI : Fact (0 < σw l*L) := ⟨mul_pos (hσw l) hL⟩
    dsimp only [W]
    apply referencePlanar_scaledTorusSteinerWeight_mono L _ _ δ hL (hσw k) (hσw l) (hmono hkl) hδ
  have step (n : ℕ) (hn : n ≤ N) :
      (∫⁻ x, W h x ∂(D (h+N-n) n).variation) ≤ base + ∑ i ∈ Finset.range n, B i := by
    induction n with
    | zero =>
        simpa only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero] using
          (lintegral_mono (hweightMono h (h+N) (by omega))).trans hbase
    | succ n ih =>
        let a := D (h+N-n) n
        let b := D (h+N-n-1) (1+n) - a
        have he : D (h+N-(n+1 : ℕ)) (n+1) = a+b := by
          dsimp only [b]
          rw [add_comm a, sub_add_cancel, Nat.cast_add, Nat.cast_one, ← sub_sub, Nat.add_comm 1 n]
        rw [he, Finset.sum_range_succ, ← add_assoc]
        calc
          _ ≤ ∫⁻ x, W h x ∂(a.variation+b.variation) :=
            lintegral_mono' VectorMeasure.variation_add_le le_rfl
          _ = (∫⁻ x, W h x ∂a.variation) + ∫⁻ x, W h x ∂b.variation := lintegral_add_measure _ _ _
          _ ≤ _ := add_le_add (ih (by omega))
            ((lintegral_mono (hweightMono h (h+N-n) (by omega))).trans (hB n (by omega)))
  simpa only [add_sub_cancel_right] using step N le_rfl

end TiltedIsing.Impl.RG

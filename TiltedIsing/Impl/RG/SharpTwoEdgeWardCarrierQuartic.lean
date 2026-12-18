-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardCarrierInteraction
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardGaussian
import Mathlib.Tactic

/-! # The two quartic interactions agree under the carrier map

Both transcriptions of GMT20 (4.11) are reduced to one quartic form over pairs of retained modes
(`carrierQuarticForm`):
`F = Σ_{(k₁,k₂),(k₃,k₄)} L⁻⁸ I(k₁,k₂,k₃,k₄) · ψ̂⁻_{k₁,+}ψ̂⁺_{k₂,+} ψ̂⁻_{k₃,-}ψ̂⁺_{k₄,-}`,
`I = L² e^{-|ξ_{k₁-k₂}|²/4}` on `k₁ - k₂ + k₃ - k₄ = 0` and `0` otherwise.

* Project side (`gmt20WardInteraction_eq_carrierQuarticForm`): the Fourier-space interaction
  `Σ_p λZ² L² v̂(p) ρ_+(p) ρ_-(-p)` is `λZ² F` (the sum over `p` collapses to `p = k₁ - k₂`).
* Base side (`carrierMap_interaction_eq`): the mapped position-space interaction is
  `(λ/2)(F + F)`: the `ω = +1` term is `F` after exchanging `k₁ ↔ k₂`, `k₃ ↔ k₄` (each white-black
  product is minus a pair, the two signs cancel); the `ω = -1` term is `F` after the reversal
  `(k₁,k₂,k₃,k₄) ↦ (k₄,k₃,k₂,k₁)` and the commutation of the two (even) pairs.
-/

@[expose] public section

open TiltedIsing.Impl.Grassmann
open scoped Real

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference.GMT20Parameters

variable {L : ℝ} (hL : 0 < L) (N : ℕ)

/-- The Fourier density `ρ_ω(p)` as a sum over pairs of retained modes. -/
theorem referenceDensityTorusDensityFourier_eq_sum (ω : Bool) (p : ℤ × ℤ) :
    referenceDensityTorusDensityFourier L hL N ω p =
      ∑ a : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
        (if a.1.1 - a.2.1 = p then ((L : ℂ) ^ 4)⁻¹ else 0) •
          pair (referenceDensityTorusFieldModeEquiv L hL N (ω, a.1))
            (referenceDensityTorusFieldModeEquiv L hL N (ω, a.2)) := by
  set e := referenceDensityTorusFieldModeEquiv L hL N
  unfold referenceDensityTorusDensityFourier bilinearForm referenceDensityTorusDensityMatrix
  rw [← e.sum_comp]
  refine (Finset.sum_congr rfl fun a _ => by rw [← e.sum_comp]).trans ?_
  simp only [referenceDensityTorusDecode, Equiv.symm_apply_apply, e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hsub : ∀ k k' : ReferenceDensityRetainedMode L hL N,
      ((k.1.1 - k'.1.1, k.1.2 - k'.1.2) : ℤ × ℤ) = k.1 - k'.1 := fun _ _ => rfl
  cases ω <;> simp [hsub]

/-- The product `ρ_+(p) ρ_-(-p)` as a sum over two pairs of retained modes. -/
theorem referenceDensityTorusDensityFourier_mul (p : ℤ × ℤ) :
    referenceDensityTorusDensityFourier L hL N true p *
        referenceDensityTorusDensityFourier L hL N false (-p) =
      ∑ a : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
        ∑ c : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
          ((if a.1.1 - a.2.1 = p then ((L : ℂ) ^ 4)⁻¹ else 0) *
            (if c.1.1 - c.2.1 = -p then ((L : ℂ) ^ 4)⁻¹ else 0)) •
          (pair (referenceDensityTorusFieldModeEquiv L hL N (true, a.1))
              (referenceDensityTorusFieldModeEquiv L hL N (true, a.2)) *
            pair (referenceDensityTorusFieldModeEquiv L hL N (false, c.1))
              (referenceDensityTorusFieldModeEquiv L hL N (false, c.2))) := by
  rw [referenceDensityTorusDensityFourier_eq_sum, referenceDensityTorusDensityFourier_eq_sum,
    Finset.sum_mul_sum]
  simp_rw [smul_mul_smul_comm]

/-- **The common quartic form** over pairs of retained modes. -/
noncomputable def carrierQuarticForm :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ∑ a : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
    ∑ c : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
      ((((L : ℂ) ^ 2)⁻¹) ^ 4 * quarticModeIntegral L (a.1.1, a.2.1, c.1.1, c.2.1)) •
        (pair (referenceDensityTorusFieldModeEquiv L hL N (true, a.1))
            (referenceDensityTorusFieldModeEquiv L hL N (true, a.2)) *
          pair (referenceDensityTorusFieldModeEquiv L hL N (false, c.1))
            (referenceDensityTorusFieldModeEquiv L hL N (false, c.2)))

theorem gaussianWeight_neg (L : ℝ) (a : ℤ × ℤ) : gaussianWeight L (-a) = gaussianWeight L a := by
  unfold gaussianWeight
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, mul_neg, Complex.ofReal_neg, neg_sq]

theorem gaussianWeight_eq_exp (L : ℝ) (a : ℤ × ℤ) :
    gaussianWeight L a = ((Real.exp (-(((2 * π / L) • ((a.1 : ℝ), (a.2 : ℝ))).1 ^ 2 +
      ((2 * π / L) • ((a.1 : ℝ), (a.2 : ℝ))).2 ^ 2) / 4) : ℝ) : ℂ) := by
  unfold gaussianWeight
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-- **The project's interaction is `g` times the common form** when the sampled potential is
the Gaussian `v̂(p) = e^{-|2πp/L|²/4}`. -/
theorem referenceDensityTorusInteraction_eq_carrierQuarticForm (g : ℂ) (vHat : ℤ × ℤ → ℂ)
    (hv : ∀ p, vHat p = gaussianWeight L p) :
    referenceDensityTorusInteraction L hL N g vHat = g • carrierQuarticForm hL N := by
  unfold referenceDensityTorusInteraction carrierQuarticForm
  rw [Finset.sum_congr rfl fun p _ => by rw [referenceDensityTorusDensityFourier_mul]]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  set A : ℤ × ℤ := a.1.1 - a.2.1 with hA
  set B : ℤ × ℤ := c.1.1 - c.2.1 with hB
  have hAD : A ∈ referenceDensityTorusDifferenceSet L hL N :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_eq_single A (fun p _ hp => by rw [if_neg (Ne.symm hp)]; ring)
    (fun h => absurd hAD h), if_pos rfl, hv]
  unfold quarticModeIntegral
  simp only
  rw [← hA, ← hB]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  by_cases hAB : A + B = 0
  · rw [if_pos (eq_neg_of_add_eq_zero_right hAB), if_pos hAB]
    field_simp
  · rw [if_neg fun h => hAB (by rw [h]; abel), if_neg hAB]
    ring

/-- **The project's interaction at the base model's parameters** is `λZ²` times the common form. -/
theorem gmt20WardInteraction_toWard_eq (P : TiltedIsing.Impl.Reference.GMT20Parameters)
    (lam : ℝ) :
    gmt20WardInteraction (P.toWard lam) L hL N =
      ((lam * P.Z ^ 2 : ℝ) : ℂ) • carrierQuarticForm hL N := by
  unfold gmt20WardInteraction
  refine referenceDensityTorusInteraction_eq_carrierQuarticForm hL N _ _ fun p => ?_
  rw [GMT20WardTorusParameters.adaptedPotentialFourier_of_gaussian _ rfl, gaussianWeight_eq_exp]

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

theorem quarticModeIntegral_swap (L : ℝ) (n₁ n₂ n₃ n₄ : ℤ × ℤ) :
    quarticModeIntegral L (n₂, n₁, n₄, n₃) = quarticModeIntegral L (n₁, n₂, n₃, n₄) := by
  unfold quarticModeIntegral
  simp only
  have h : n₂ - n₁ + (n₄ - n₃) = -(n₁ - n₂ + (n₃ - n₄)) := by abel
  simp only [h, neg_eq_zero]
  simp only [show n₂ - n₁ = -(n₁ - n₂) by abel, gaussianWeight_neg]

theorem quarticModeIntegral_reverse (L : ℝ) (n₁ n₂ n₃ n₄ : ℤ × ℤ) :
    quarticModeIntegral L (n₄, n₃, n₂, n₁) = quarticModeIntegral L (n₁, n₂, n₃, n₄) := by
  unfold quarticModeIntegral
  simp only
  have h : n₄ - n₃ + (n₂ - n₁) = -(n₁ - n₂ + (n₃ - n₄)) := by abel
  simp only [h, neg_eq_zero]
  split_ifs with hc
  · have : n₄ - n₃ = n₁ - n₂ := by linear_combination -hc
    rw [this]
  · rfl

/-- The chirality dictionary as an equivalence `Bool ≃ ℤˣ`. -/
def chiralityEquiv : Bool ≃ ℤˣ where
  toFun := chiralityUnit
  invFun := chiralityBool
  left_inv := chiralityBool_chiralityUnit
  right_inv := chiralityUnit_chiralityBool

theorem neg_chiralityUnit (b : Bool) : -chiralityUnit b = chiralityUnit (!b) := by
  cases b <;> simp [chiralityUnit]

variable {P : GMT20Parameters}

theorem sum_active_eq_sum_retained (hχ : P.HasHoneycombProfile) {L : ℝ} (hL : 0 < L) (N : ℕ)
    {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) :
    ∑ n ∈ P.activeModes L (N : ℤ), f n = ∑ k : ReferenceDensityRetainedMode L hL N, f k.1 := by
  rw [← Finset.sum_coe_sort]
  let e : {n // n ∈ P.activeModes L (N : ℤ)} ≃ ReferenceDensityRetainedMode L hL N :=
    Equiv.subtypeEquivRight (fun n => P.mem_activeModes_iff_retained hχ hL N n)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Quadruples of active modes are pairs of pairs of retained modes. -/
theorem sum_activeQuadruple (hχ : P.HasHoneycombProfile) {L : ℝ} (hL : 0 < L) (N : ℕ)
    {M : Type*} [AddCommMonoid M] (G : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → M) :
    ∑ q ∈ P.activeModes L (N : ℤ) ×ˢ (P.activeModes L (N : ℤ) ×ˢ
        (P.activeModes L (N : ℤ) ×ˢ P.activeModes L (N : ℤ))), G q =
      ∑ a : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
        ∑ c : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
          G (a.1.1, a.2.1, c.1.1, c.2.1) := by
  simp only [Finset.sum_product, Fintype.sum_prod_type, sum_active_eq_sum_retained hχ hL N]

theorem carrierMap_psiHat_retained (hχ : P.HasHoneycombProfile) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (plus : Bool) (k : ReferenceDensityRetainedMode L hL N) (w : ℤˣ) :
    carrierMap hχ hL N (P.psiHat L (N : ℤ) plus k.1 w) =
      (if plus then psiW else psiB)
        (referenceDensityTorusFieldModeEquiv L hL N (chiralityBool w, k)) :=
  carrierMap_psiHat hχ hL N plus ((P.mem_activeModes_iff_retained hχ hL N k.1).mpr k.2) w

theorem psiW_mul_psiB_mul_psiW_mul_psiB {n : ℕ} (i j k l : Fin n) :
    psiW i * psiB j * psiW k * psiB l = pair j i * pair l k := by
  rw [mul_assoc (psiW i * psiB j), psiW_mul_psiB, psiW_mul_psiB, neg_mul_neg]

theorem carrierMap_quarticModeMonomial (hχ : P.HasHoneycombProfile) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (w : ℤˣ) (k₁ k₂ k₃ k₄ : ReferenceDensityRetainedMode L hL N) :
    carrierMap hχ hL N (P.quarticModeMonomial L (N : ℤ) w (k₁.1, k₂.1, k₃.1, k₄.1)) =
      pair (referenceDensityTorusFieldModeEquiv L hL N (chiralityBool w, k₂))
          (referenceDensityTorusFieldModeEquiv L hL N (chiralityBool w, k₁)) *
        pair (referenceDensityTorusFieldModeEquiv L hL N (!chiralityBool w, k₄))
          (referenceDensityTorusFieldModeEquiv L hL N (!chiralityBool w, k₃)) := by
  unfold quarticModeMonomial
  simp only [map_mul, carrierMap_psiHat_retained hχ hL N, ite_true, Bool.false_eq_true, ite_false,
    chiralityBool_neg]
  exact psiW_mul_psiB_mul_psiW_mul_psiB _ _ _ _

/-- **The mapped base interaction** as a sum over the chirality and two pairs of retained
modes. -/
theorem carrierMap_interaction_eq (hχ : P.HasHoneycombProfile) (lam : ℝ) {L : ℝ} (hL : 0 < L)
    (N : ℕ) :
    carrierMap hχ hL N (P.interaction L (N : ℤ) lam) = ((lam : ℂ) / 2) • ∑ b : Bool,
      ∑ a : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
        ∑ c : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
          ((((L : ℂ) ^ 2)⁻¹) ^ 4 * quarticModeIntegral L (a.1.1, a.2.1, c.1.1, c.2.1)) •
            (pair (referenceDensityTorusFieldModeEquiv L hL N (b, a.2))
                (referenceDensityTorusFieldModeEquiv L hL N (b, a.1)) *
              pair (referenceDensityTorusFieldModeEquiv L hL N (!b, c.2))
                (referenceDensityTorusFieldModeEquiv L hL N (!b, c.1))) := by
  rw [P.interaction_eq_sum hL, map_smul, map_sum, ← chiralityEquiv.sum_comp]
  refine congrArg (fun z => ((lam : ℂ) / 2) • z) (Finset.sum_congr rfl fun b _ => ?_)
  rw [map_sum, sum_activeQuadruple hχ hL N]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, carrierMap_quarticModeMonomial]
  simp only [chiralityEquiv, Equiv.coe_fn_mk, chiralityBool_chiralityUnit]

/-- Each chirality term of the mapped base interaction is the common quartic form. -/
theorem carrierChiralityTerm_eq (L : ℝ) (hL : 0 < L) (N : ℕ) (b : Bool) :
    ∑ a : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
      ∑ c : ReferenceDensityRetainedMode L hL N × ReferenceDensityRetainedMode L hL N,
        ((((L : ℂ) ^ 2)⁻¹) ^ 4 * quarticModeIntegral L (a.1.1, a.2.1, c.1.1, c.2.1)) •
          (pair (referenceDensityTorusFieldModeEquiv L hL N (b, a.2))
              (referenceDensityTorusFieldModeEquiv L hL N (b, a.1)) *
            pair (referenceDensityTorusFieldModeEquiv L hL N (!b, c.2))
              (referenceDensityTorusFieldModeEquiv L hL N (!b, c.1))) =
      carrierQuarticForm hL N := by
  set e := Equiv.prodComm (ReferenceDensityRetainedMode L hL N)
    (ReferenceDensityRetainedMode L hL N)
  unfold carrierQuarticForm
  cases b
  · rw [Finset.sum_comm, ← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [e, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Bool.not_false]
    rw [quarticModeIntegral_reverse, (pair_commute _ _ _).eq]
  · rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [e, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Bool.not_true]
    rw [quarticModeIntegral_swap]

/-- **The interactions agree**: `V(√Zψ)` of the base model is mapped to the project's
interaction of `toWard`. -/
theorem carrierMap_scaledInteraction (hχ : P.HasHoneycombProfile) (lam : ℝ) {L : ℝ}
    (hL : 0 < L) (N : ℕ) :
    carrierMap hχ hL N (P.scaledInteraction L (N : ℤ) lam) =
      gmt20WardInteraction (P.toWard lam) L hL N := by
  rw [P.scaledInteraction_eq, map_smul, carrierMap_interaction_eq hχ lam hL N, Fintype.sum_bool,
    carrierChiralityTerm_eq, carrierChiralityTerm_eq, gmt20WardInteraction_toWard_eq,
    ← two_smul ℂ (carrierQuarticForm hL N), smul_smul, smul_smul]
  congr 1
  push_cast
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters

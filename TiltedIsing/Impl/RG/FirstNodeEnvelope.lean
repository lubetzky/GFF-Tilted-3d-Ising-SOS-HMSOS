-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GramHadamardNode
import Mathlib.Tactic

/-! # The external-or-Gram choice at a cumulant node

Infrastructure for Step 3 of the proof of Proposition 5.12 [`st:first-node`]. The finite choice
sum retains every occurrence separately. Exceptional costs are charged
only to the exceptional subset, rather than to the whole support.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Sum of all external-versus-determinant occurrence choices at a node
(Step 3 of the proof of Proposition 5.12 [`st:first-node`]). `a` is the external cost and `b` the Gram norm. -/
noncomputable def firstNodeChoiceSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) : ℝ :=
  ∑ E : Finset ι, (∏ i ∈ E, a i) * ∏ i ∈ Eᶜ, b i

/-- Summing the choices adds the two costs at each occurrence. -/
theorem firstNodeChoiceSum_eq {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    firstNodeChoiceSum a b = ∏ i, (a i + b i) := by
  exact (Fintype.prod_add a b).symm

/-- A determinant after arbitrary deletions is bounded by exactly the
retained Gram norms. This also includes the empty determinant. -/
theorem firstNode_deleted_determinant_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι κ : Type*} (W : ι → E) (B : κ → E) (r : ℕ)
    (white : Fin r → ι) (black : Fin r → κ) :
    ‖(Matrix.of fun i j => ⟪W (white i), B (black j)⟫_ℂ).det‖ ≤
      (∏ i, ‖W (white i)‖) * ∏ j, ‖B (black j)‖ :=
  gramHadamardNode r _ _

/-- The positive occurrence sum, including both colours. It overcounts
tree endpoints by inserting their factors, as in Step 3 of the proof of Proposition 5.12 [`st:first-node`]. -/
noncomputable def firstNodeOccurrenceEnvelope {n : ℕ}
    (whiteExternal whiteGram blackExternal blackGram : Fin n → ℝ) : ℝ :=
  firstNodeChoiceSum whiteExternal whiteGram *
    firstNodeChoiceSum blackExternal blackGram

/-- Occurrence envelope padded by one, so that inserting a factor for
an occurrence already used by the contraction tree cannot decrease it.
This is precisely the overcount in Step 3 of the proof of Proposition 5.12 [`st:first-node`]. -/
noncomputable def firstNodeCompletedEnvelope {n : ℕ}
    (we wg be bg : Fin n → ℝ) : ℝ :=
  (∏ i, max 1 (we i+wg i))*(∏ i, max 1 (be i+bg i))

theorem firstNodeOccurrenceEnvelope_le_completed {n : ℕ}
    (we wg be bg : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ we i+wg i) (hb : ∀ i, 0 ≤ be i+bg i) :
    firstNodeOccurrenceEnvelope we wg be bg ≤ firstNodeCompletedEnvelope we wg be bg := by
  rw [firstNodeOccurrenceEnvelope, firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun i _ => hw i) (fun i _ => le_max_right _ _))
    (Finset.prod_le_prod₀ (fun i _ => hb i) (fun i _ => le_max_right _ _))
    (Finset.prod_nonneg fun i _ => hb i) (Finset.prod_nonneg fun i _ => by positivity)

/-- Restoring omitted tree endpoints costs at most the padded product.
The selected slots need not form a colour-balanced set at any node. -/
theorem firstNode_selected_product_le {n r : ℕ}
    (e : Fin r ↪ Fin n) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, f (e i)) ≤ ∏ i, max 1 (f i) := by
  calc
    _ ≤ ∏ i, max 1 (f (e i)) :=
      Finset.prod_le_prod₀ (fun i _ => hf (e i)) (fun i _ => le_max_right _ _)
    _ = ∏ i ∈ Finset.univ.map e, max 1 (f i) := by rw [Finset.prod_map]
    _ ≤ ∏ i, max 1 (f i) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun i _ => by positivity) (fun i _ _ => le_max_left _ _)

/-- Finite-choice estimate with an exceptional subset. The hypotheses
are scalar bounds, so this is a helper rather than a source declaration. -/
theorem firstNodeOccurrenceEnvelope_le_of_costs {n : ℕ}
    (E : Finset (Fin n)) (we wg be bg : Fin n → ℝ)
    (U V A : ℝ) (hV : 1 ≤ V) (hA : 0 ≤ A)
    (hwe : ∀ i, 0 ≤ we i) (hwg : ∀ i, 0 ≤ wg i)
    (hbe : ∀ i, 0 ≤ be i) (hbg : ∀ i, 0 ≤ bg i)
    (hw : ∀ i, we i + wg i ≤ U)
    (hb : ∀ i, i ∉ E → be i + bg i ≤ V)
    (he : ∀ i, i ∈ E → be i + bg i ≤ A) :
    firstNodeOccurrenceEnvelope we wg be bg ≤ U^n * V^n * A^E.card := by
  rw [firstNodeOccurrenceEnvelope, firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
  have hwprod : (∏ i, (we i + wg i)) ≤ U^n := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => add_nonneg (hwe i) (hwg i)) (fun i _ => hw i)
  have hbprod : (∏ i, (be i + bg i)) ≤ V^n * A^E.card := by
    calc
      _ ≤ ∏ i, (V * if i ∈ E then A else 1) := by
        apply Finset.prod_le_prod₀ (fun i _ => add_nonneg (hbe i) (hbg i))
        intro i _
        by_cases hi : i ∈ E
        · simpa [hi] using (he i hi).trans (le_mul_of_one_le_left hA hV)
        · simpa [hi] using hb i hi
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp
  have hU : 0 ≤ U^n := (Finset.prod_nonneg fun i _ => add_nonneg (hwe i) (hwg i)).trans hwprod
  exact (mul_le_mul hwprod hbprod
    (Finset.prod_nonneg fun i _ => add_nonneg (hbe i) (hbg i)) hU).trans_eq (by ring)

/-- The elementary logarithmic loss of ordinary white and interior black
occurrences. The coefficient is explicit and uniform in `u,d`. -/
theorem firstNode_ordinary_factors_le (u C d : ℝ) (hC : 0 ≤ C) :
    Real.sqrt (1+u^2) + C*Real.sqrt d ≤ Real.exp (u^2+C*Real.sqrt d) ∧
    1+C*Real.sqrt d ≤ Real.exp (C*Real.sqrt d) := by
  have hs : Real.sqrt (1+u^2) ≤ 1+u^2 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [sq_nonneg u]⟩
  constructor
  · linarith [Real.add_one_le_exp (u^2+C*Real.sqrt d)]
  · linarith [Real.add_one_le_exp (C*Real.sqrt d)]

/-- Thin nodes have no determinant denominator. Each of their original
occurrences pays at most the same fixed cost. -/
theorem firstNode_thin_envelope_le_of_costs {n : ℕ}
    (we wg be bg : Fin n → ℝ) (K ε : ℝ) (a : ℂ)
    (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hwe : ∀ i, 0 ≤ we i) (hwg : ∀ i, 0 ≤ wg i)
    (hbe : ∀ i, 0 ≤ be i) (hbg : ∀ i, 0 ≤ bg i)
    (hw : ∀ i, we i+wg i ≤ K) (hb : ∀ i, be i+bg i ≤ K)
    (ha : ‖a‖ ≤ ε^(2*n)) :
    ‖a‖*firstNodeOccurrenceEnvelope we wg be bg ≤ (K*ε)^(2*n) := by
  have hp (e g : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) (hg : ∀ i, 0 ≤ g i)
      (h : ∀ i, e i+g i ≤ K) : firstNodeChoiceSum e g ≤ K^n := by
    rw [firstNodeChoiceSum_eq]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => add_nonneg (he i) (hg i)) (fun i _ => h i)
  have he := mul_le_mul (hp we wg hwe hwg hw) (hp be bg hbe hbg hb)
    (by rw [firstNodeChoiceSum_eq]; exact Finset.prod_nonneg fun i _ => add_nonneg (hbe i) (hbg i))
    (pow_nonneg hK n)
  have hn : 0 ≤ firstNodeOccurrenceEnvelope we wg be bg := by
    rw [firstNodeOccurrenceEnvelope, firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => add_nonneg (hwe i) (hwg i))
      (Finset.prod_nonneg fun i _ => add_nonneg (hbe i) (hbg i))
  exact (mul_le_mul ha he hn (pow_nonneg hε _)).trans_eq (by
    rw [mul_pow, pow_mul, sq]
    ring)

/-- Explicit exponential version of the source node envelope. The
coefficient and determinant assumptions are discharged by the actual
thin/fat input and patch construction in the node assembly. -/
theorem firstNode_fat_envelope_le_of_costs {n : ℕ}
    (E : Finset (Fin n)) (we wg be bg : Fin n → ℝ)
    (P η ε u C d A : ℝ) (a δ : ℂ)
    (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hwe : ∀ i, 0 ≤ we i) (hwg : ∀ i, 0 ≤ wg i)
    (hbe : ∀ i, 0 ≤ be i) (hbg : ∀ i, 0 ≤ bg i)
    (hw : ∀ i, we i + wg i ≤ Real.sqrt (1+u^2)+C*Real.sqrt d)
    (hb : ∀ i, i ∉ E → be i + bg i ≤ 1+C*Real.sqrt d)
    (he : ∀ i, i ∈ E → be i + bg i ≤ A)
    (hcount : (E.card : ℝ) ≤ η*(2*n))
    (hcoeff : ‖a‖ ≤ Real.exp (ε*(2*n)))
    (hdet : Real.exp ((P-η)*n) ≤ ‖δ‖) :
    ‖a/δ‖ * firstNodeOccurrenceEnvelope we wg be bg ≤
      Real.exp (((-(P-η)/2+ε+(u^2/2+C*Real.sqrt d)+η*Real.log A))*(2*n)) := by
  have hδ : 0 < ‖δ‖ := (Real.exp_pos _).trans_le hdet
  have hc : ‖a/δ‖ ≤ Real.exp (ε*(2*n)-(P-η)*n) := by
    rw [norm_div, Real.exp_sub]
    exact div_le_div₀ (by positivity) hcoeff (Real.exp_pos _) hdet
  have henv := firstNodeOccurrenceEnvelope_le_of_costs E we wg be bg
    (Real.sqrt (1+u^2)+C*Real.sqrt d) (1+C*Real.sqrt d) A
    (by linarith [mul_nonneg hC (Real.sqrt_nonneg d)]) (by linarith) hwe hwg hbe hbg hw hb he
  have h₁ := (firstNode_ordinary_factors_le u C d hC).1
  have h₂ := (firstNode_ordinary_factors_le u C d hC).2
  have hp₁ := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (1+u^2)+C*Real.sqrt d) h₁ n
  have hp₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+C*Real.sqrt d) h₂ n
  have hpA : A^E.card ≤ Real.exp (η*(2*n)*Real.log A) := by
    calc
      A^E.card = Real.exp ((E.card : ℝ)*Real.log A) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < A)]
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hcount (Real.log_nonneg hA))
  have hprod := mul_le_mul (mul_le_mul hp₁ hp₂ (by positivity) (by positivity))
    hpA (by positivity) (by positivity)
  have heq : Real.exp (u^2+C*Real.sqrt d)^n * Real.exp (C*Real.sqrt d)^n *
      Real.exp (η*(2*n)*Real.log A) =
      Real.exp ((u^2+2*C*Real.sqrt d)*n+η*(2*n)*Real.log A) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at hprod
  have hn : 0 ≤ firstNodeOccurrenceEnvelope we wg be bg := by
    rw [firstNodeOccurrenceEnvelope, firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => add_nonneg (hwe i) (hwg i))
      (Finset.prod_nonneg fun i _ => add_nonneg (hbe i) (hbg i))
  apply (mul_le_mul hc (henv.trans hprod) hn (by positivity)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- The same exponential envelope includes the factors inserted for
the tree endpoints. All upper bounds used here are at least one. -/
theorem firstNode_fat_completed_le_of_costs {n : ℕ}
    (E : Finset (Fin n)) (we wg be bg : Fin n → ℝ)
    (P η ε u C d A : ℝ) (a δ : ℂ) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hw : ∀ i, we i+wg i ≤ Real.sqrt (1+u^2)+C*Real.sqrt d)
    (hb : ∀ i, i ∉ E → be i+bg i ≤ 1+C*Real.sqrt d)
    (he : ∀ i, i ∈ E → be i+bg i ≤ A)
    (hcount : (E.card : ℝ) ≤ η*(2*n))
    (hcoeff : ‖a‖ ≤ Real.exp (ε*(2*n)))
    (hdet : Real.exp ((P-η)*n) ≤ ‖δ‖) :
    ‖a/δ‖*firstNodeCompletedEnvelope we wg be bg ≤
      Real.exp ((-(P-η)/2+ε+(u^2/2+C*Real.sqrt d)+η*Real.log A)*(2*n)) := by
  have hwhite : 1 ≤ Real.sqrt (1+u^2)+C*Real.sqrt d := by
    have hs : 1 ≤ Real.sqrt (1+u^2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    linarith [mul_nonneg hC (Real.sqrt_nonneg d)]
  have hblack : 1 ≤ 1+C*Real.sqrt d := by nlinarith [Real.sqrt_nonneg d]
  have h := firstNode_fat_envelope_le_of_costs E (fun _ => 0)
    (fun i => max 1 (we i+wg i)) (fun _ => 0) (fun i => max 1 (be i+bg i))
    P η ε u C d A a δ hC hA (fun _ => le_rfl) (fun _ => by positivity)
    (fun _ => le_rfl) (fun _ => by positivity)
    (fun i => by simpa using max_le hwhite (hw i))
    (fun i hi => by simpa using max_le hblack (hb i hi))
    (fun i hi => by simpa using max_le hA (he i hi)) hcount hcoeff hdet
  simpa only [firstNodeOccurrenceEnvelope,firstNodeChoiceSum_eq,zero_add,
    firstNodeCompletedEnvelope] using h

theorem firstNode_thin_completed_le_of_costs {n : ℕ}
    (we wg be bg : Fin n → ℝ) (K ε : ℝ) (a : ℂ)
    (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hw : ∀ i, we i+wg i ≤ K) (hb : ∀ i, be i+bg i ≤ K)
    (ha : ‖a‖ ≤ ε^(2*n)) :
    ‖a‖*firstNodeCompletedEnvelope we wg be bg ≤ (K*ε)^(2*n) := by
  have h := firstNode_thin_envelope_le_of_costs (fun _ => 0)
    (fun i => max 1 (we i+wg i)) (fun _ => 0) (fun i => max 1 (be i+bg i))
    K ε a (by linarith) hε (fun _ => le_rfl) (fun _ => by positivity)
    (fun _ => le_rfl) (fun _ => by positivity)
    (fun i => by simpa using max_le hK (hw i))
    (fun i => by simpa using max_le hK (hb i)) ha
  simpa only [firstNodeOccurrenceEnvelope,firstNodeChoiceSum_eq,zero_add,
    firstNodeCompletedEnvelope] using h

end TiltedIsing.Impl.RG

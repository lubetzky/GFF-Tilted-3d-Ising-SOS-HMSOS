-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedBudget
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The absolute shell-zero sum on the centered plane -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem erase_zero_fin_univ (r : ℕ) :
    (Finset.univ : Finset (Fin (r+1))).erase 0 = Finset.univ.map (Fin.succEmb r) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [Finset.mem_map, Fin.succ_ne_zero]
  · simp [Finset.mem_map, Fin.succ_ne_zero]

/-- At ordinary order `r`, pin the centered source at block zero and
sum each positive retained subset once. The ordinary tuple still
records each incoming coefficient index independently. -/
@[expose] noncomputable def nativeCenteredProjectedTupleMass
    (P : GMT20Parameters) (c : ℝ) (z : ℂ) (κ a : ℝ)
    (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ))
    {I : Type*} (f : I → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure (Fin (f i) → ℝ × ℝ) ℂ)
    {r : ℕ} (p : Fin r → I) : ℝ≥0∞ := by
  classical
  let d : Fin (r+1) → ℕ := Fin.cons 2 (f ∘ p)
  let γ : ∀ i, Fin (d i) → Bool × Bool :=
    Fin.cons (fun k : Fin 2 => (decide (w = 1), decide (k ≠ 0))) (fun i => β (p i))
  let M : ∀ i, VectorMeasure (Fin (d i) → ℝ × ℝ) ℂ :=
    Fin.cons (VectorMeasure.dirac 0 1 : VectorMeasure (Fin 2 → ℝ × ℝ) ℂ) (fun i => U (p i))
  exact ∑ K : (∀ i, Finset (Fin (d i))), ENNReal.ofReal (a^(∑ i, (K i).card)) *
    nativeCenteredProjectedSubsetMass P c z κ 0 (Equiv.refl (Fin 2)) γ x M K

/-- The centered shell-zero planar mass is linear in the total incoming
ordinary mass. The ordinary factorial cancels the branching factor
and leaves a summable geometric bound at every positive order. No
factorial from separately labelling the surviving slots is charged. -/
theorem nativeCenteredProjectedTupleMass_tsum_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ))
        {I : Type*} (f : I → ℕ) (hf : ∀ i, 0 < f i) (β : ∀ i, Fin (f i) → Bool × Bool)
        (U : ∀ i, VectorMeasure (Fin (f i) → ℝ × ℝ) ℂ) [∀ i, IsFiniteMeasure (U i).variation],
        ∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        let M (i : I) := ∫⁻ v, ENNReal.ofReal (referenceUV_steinerTupleWeight κ v) ∂(U i).variation
        let m := ∑' i, ENNReal.ofReal (A^(f i)) * M i
        let θ := ENNReal.ofReal (B/Γ)
        θ * m ≤ (2 : ℝ≥0∞)⁻¹ →
        let C := continuumSourceJetWeight κ 1 x *
          ENNReal.ofReal (‖x.1‖ + ‖x.2‖) * ENNReal.ofReal (A^2)
        let F (n : ℕ) := ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
          ∑' p : Fin (n+1) → I, nativeCenteredProjectedTupleMass P c z κ a w x f β U p
        (∀ n, F n ≤ (C * (θ*m)) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
          (∑' n, F n) ≤ 2 * C * (θ*m) := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := nativeCenteredProjectedSubsetMass_sum_le P hc
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro z hz κ hκ hk w x I f hf β U _ a A ha hA M m θ hm C F
  have hA₀ : 0 ≤ A := (show 0 ≤ a + 4 * Real.sqrt Γ by positivity).trans hA
  have hθ₀ : 0 ≤ B/Γ := div_nonneg hB.le (zero_le_one.trans hΓ)
  let D (i : I) := ENNReal.ofReal (A^(f i)) * M i
  let W (n : ℕ) : ℝ := (n.factorial : ℝ) / 4^(n+2)
  have htuple {n : ℕ} (p : Fin (n+1) → I) :
      nativeCenteredProjectedTupleMass P c z κ a w x f β U p ≤
        C * (ENNReal.ofReal (W n) * θ^(n+1)) * ∏ i, D (p i) := by
    let d : Fin (n+2) → ℕ := Fin.cons 2 (f ∘ p)
    let γ : ∀ i, Fin (d i) → Bool × Bool :=
      Fin.cons (fun k : Fin 2 => (decide (w = 1), decide (k ≠ 0))) (fun i => β (p i))
    let V : ∀ i, VectorMeasure (Fin (d i) → ℝ × ℝ) ℂ :=
      Fin.cons (VectorMeasure.dirac 0 1 : VectorMeasure (Fin 2 → ℝ × ℝ) ℂ) (fun i => U (p i))
    letI slots (i : Fin (n+2)) : Nonempty (Fin (d i)) := by
      refine Fin.cases (motive := fun i => Nonempty (Fin (d i))) ?_ (fun k => ?_) i
      · change Nonempty (Fin 2)
        exact ⟨0⟩
      · exact ⟨⟨0, hf (p k)⟩⟩
    letI finiteInput (i : Fin (n+2)) : IsFiniteMeasure (V i).variation := by
      refine Fin.cases (motive := fun i => IsFiniteMeasure (V i).variation) ?_ (fun k => ?_) i
      · change IsFiniteMeasure (VectorMeasure.dirac (0 : Fin 2 → ℝ × ℝ) (1 : ℂ)).variation
        infer_instance
      · change IsFiniteMeasure (U (p k)).variation
        infer_instance
    have hsource : (V 0).variation Set.univ ≤ 1 := by
      change (VectorMeasure.dirac (0 : Fin 2 → ℝ × ℝ) (1 : ℂ)).variation Set.univ ≤ 1
      simp [VectorMeasure.variation_dirac]
    have h := H z hz κ hκ hk (Nat.succ_pos n) d 0 (Equiv.refl (Fin 2)) γ x V hsource a A ha hA
    refine (show nativeCenteredProjectedTupleMass P c z κ a w x f β U p ≤ _ from h).trans_eq ?_
    have hdeg : (∑ i, d i) = 2 + ∑ i, f (p i) := by rw [Fin.sum_univ_succ]; rfl
    have hW : 0 ≤ W n := by dsimp [W]; positivity
    rw [erase_zero_fin_univ, Finset.prod_map, hdeg, pow_add A]
    change continuumSourceJetWeight κ 1 x * ENNReal.ofReal (‖x.1‖ + ‖x.2‖) *
      ((∏ i : Fin (n+1), M (p i)) *
        ENNReal.ofReal (W n * (B/Γ)^(n+1) * (A^2 * A^(∑ i, f (p i))))) = _
    rw [ENNReal.ofReal_mul (mul_nonneg hW (pow_nonneg hθ₀ (n+1))), ENNReal.ofReal_mul hW,
      ENNReal.ofReal_mul (sq_nonneg A), ENNReal.ofReal_pow hθ₀,
      ← Finset.prod_pow_eq_pow_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg hA₀ _)]
    simp only [D, Finset.prod_mul_distrib, M, W, θ, C]
    ac_rfl
  have harity (n : ℕ) :
      (∑' p : Fin (n+1) → I, nativeCenteredProjectedTupleMass P c z κ a w x f β U p) ≤
        C * (ENNReal.ofReal (W n) * θ^(n+1)) * m^(n+1) := by
    refine (ENNReal.tsum_le_tsum fun p => htuple p).trans_eq ?_
    rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+1) => D),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfac (n : ℕ) : ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) * ENNReal.ofReal (W n) ≤ 1 := by
    have hf₀ : 0 < ((n+1).factorial : ℝ) := by positivity
    have hf' : (n.factorial : ℝ) ≤ (n+1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hw : W n ≤ (n+1).factorial :=
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hf'
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hf₀.le)]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rwa [inv_mul_le_iff₀ hf₀, mul_one])
  have hterm (n : ℕ) : F n ≤ (C * (θ*m)) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    let k := ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹)
    calc
      _ ≤ k * (C * (ENNReal.ofReal (W n) * θ^(n+1)) * m^(n+1)) :=
        mul_le_mul' le_rfl (harity n)
      _ = C * ((k * ENNReal.ofReal (W n)) * (θ*m)^(n+1)) := by rw [mul_pow]; ac_rfl
      _ ≤ C * (1 * (θ*m)^(n+1)) := mul_le_mul' le_rfl (mul_le_mul' (hfac n) le_rfl)
      _ ≤ _ := by
        rw [one_mul, pow_succ', ← mul_assoc]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hm _)
  refine ⟨hterm, (ENNReal.tsum_le_tsum hterm).trans_eq ?_⟩
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1

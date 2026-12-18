-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-! # Annular testing and iterated cutoff limits -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.Reference

/-- View an integrable function as an element of `L¹`. The default is used
off the integrability domain. Limit assertions separately require eventual
membership in that domain. -/
noncomputable def packet7L1Value {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) : Lp ℂ 1 μ := by
  classical
  exact if h : MemLp f 1 μ then h.toLp f else 0

/-- On the integrability domain the `L¹` coefficient represents the original
function almost everywhere. -/
theorem packet7L1Value_ae_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : MemLp f 1 μ) :
    packet7L1Value μ f =ᵐ[μ] f := by
  rw [packet7L1Value, dite_eq_left hf]
  exact hf.coeFn_toLp

/-- Pairing with a bounded measurable complex test is continuous in `L¹`. -/
theorem packet7L1_continuous_pairing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → ℂ) (hψ : AEStronglyMeasurable ψ μ)
    (C : ℝ≥0) (hC : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ (C : ℝ)) :
    Continuous (fun f : Lp ℂ 1 μ => ∫ x, f x * ψ x ∂μ) := by
  have hint (f : Lp ℂ 1 μ) : Integrable (fun x => f x * ψ x) μ :=
    (L1.integrable_coeFn f).mul_bdd hψ hC
  refine (LipschitzWith.of_dist_le_mul (K := C) fun f g => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (hint f) (hint g)]
  calc
    ‖∫ x, f x * ψ x - g x * ψ x ∂μ‖ ≤ ∫ x, (C : ℝ) * ‖(f - g) x‖ ∂μ := by
      apply norm_integral_le_of_norm_le ((L1.integrable_coeFn (f - g)).norm.const_mul _)
      filter_upwards [Lp.coeFn_sub f g, hC] with x hx hψx
      rw [← sub_mul, norm_mul, hx, Pi.sub_apply, mul_comm (C : ℝ)]
      exact mul_le_mul_of_nonneg_left hψx (norm_nonneg _)
    _ = (C : ℝ) * dist f g := by
      rw [integral_const_mul, ← L1.norm_eq_integral_norm, dist_eq_norm]

/-- Identify a fixed-period `L¹` limit wherever the given cutoff sequence has
a pointwise limit. The subsequence may depend on the period. -/
theorem packet7L1_ae_eq_pointwise_of_tendsto {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : ℕ → X → ℂ) (U : Lp ℂ 1 μ) (V : X → ℂ)
    (hF : ∀ᶠ n in atTop, MemLp (F n) 1 μ)
    (hUV : Tendsto (fun n => packet7L1Value μ (F n)) atTop (𝓝 U)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (V x)) → U x = V x := by
  obtain ⟨n, hn, hnAE⟩ := (tendstoInMeasure_of_tendsto_Lp hUV).exists_seq_tendsto_ae
  have hrep (k : ℕ) : ∀ᵐ x ∂μ,
      MemLp (F k) 1 μ → packet7L1Value μ (F k) x = F k x := by
    by_cases h : MemLp (F k) 1 μ
    · exact (packet7L1Value_ae_eq h).mono fun _ heq _ => heq
    · exact Eventually.of_forall fun _ hm => (h hm).elim
  filter_upwards [ae_all_iff.mpr hrep, hnAE] with x hx hxN hxV
  refine tendsto_nhds_unique hxN ((hxV.comp hn.tendsto_atTop).congr' ?_)
  filter_upwards [hn.tendsto_atTop.eventually hF] with j hj
  exact (hx (n j) hj).symm

/-- Two `L¹` limits identify the iterated pointwise limit by taking a
subsequence for each fixed-period cutoff limit and then a subsequence in the
period. The pointwise inner limit need only exist eventually in the period
for each position. -/
theorem packet7L1_ae_eq_iterated_of_tendsto {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : ℕ → ℕ → X → ℂ) (U : ℕ → Lp ℂ 1 μ)
    (S : Lp ℂ 1 μ) (V : X → ℂ)
    (hF : ∀ᶠ l in atTop, ∀ᶠ n in atTop, MemLp (F l n) 1 μ)
    (hU : ∀ᶠ l in atTop, Tendsto (fun n => packet7L1Value μ (F l n)) atTop (𝓝 (U l)))
    (hS : Tendsto U atTop (𝓝 S))
    (hV : ∀ᵐ x ∂μ, ∃ v : ℕ → ℂ,
      (∀ᶠ l in atTop, Tendsto (fun n => F l n x) atTop (𝓝 (v l))) ∧
        Tendsto v atTop (𝓝 (V x))) :
    S =ᵐ[μ] V := by
  classical
  let v (x : X) := if h : ∃ v : ℕ → ℂ,
      (∀ᶠ l in atTop, Tendsto (fun n => F l n x) atTop (𝓝 (v l))) ∧
        Tendsto v atTop (𝓝 (V x)) then h.choose else fun _ => 0
  have hv : ∀ᵐ x ∂μ,
      (∀ᶠ l in atTop, Tendsto (fun n => F l n x) atTop (𝓝 (v x l))) ∧
        Tendsto (v x) atTop (𝓝 (V x)) :=
    hV.mono fun _ hx => by simpa only [v, dite_eq_left hx] using hx.choose_spec
  let good (l : ℕ) := (∀ᶠ n in atTop, MemLp (F l n) 1 μ) ∧
    Tendsto (fun n => packet7L1Value μ (F l n)) atTop (𝓝 (U l))
  have hgood : ∀ᶠ l in atTop, good l := hF.and hU
  have hrep (l : ℕ) : ∀ᵐ x ∂μ, good l →
      Tendsto (fun n => F l n x) atTop (𝓝 (v x l)) → U l x = v x l := by
    by_cases hl : good l
    · exact (packet7L1_ae_eq_pointwise_of_tendsto μ (F l) (U l) (fun x => v x l)
        hl.1 hl.2).mono fun _ heq _ => heq
    · exact Eventually.of_forall fun _ hm => (hl hm).elim
  obtain ⟨l, hl, hlAE⟩ := (tendstoInMeasure_of_tendsto_Lp hS).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hrep, hlAE, hv] with x hx hxS hxV
  refine tendsto_nhds_unique hxS ((hxV.2.comp hl.tendsto_atTop).congr' ?_)
  filter_upwards [hl.tendsto_atTop.eventually hgood, hl.tendsto_atTop.eventually hxV.1] with j hj hk
  exact (hx (l j) hj hk).symm

end TiltedIsing.Impl.Reference

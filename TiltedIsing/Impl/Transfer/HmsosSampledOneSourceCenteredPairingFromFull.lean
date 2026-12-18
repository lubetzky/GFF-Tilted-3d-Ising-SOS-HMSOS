-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumZeroJet
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeStep
import Mathlib.Tactic

/-! # Passing from full signed tests to source-centered tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

private theorem sourceRGRawLowTest_product_summable {n : ℕ} {R : ℝ}
    (φ : JetLowFamily R n) (α : Fin n → JetLeg) (K : (Fin n → ℤ × ℤ) → ℂ)
    (hK : Summable K) :
    Summable (fun x => K x * ∏ l, φ.jetValue l (α l) (x l)) := by
  let E (l : Fin n) := ∫ q, ‖((φ l (α l).1).jet (α l).2).density q‖
    ∂((φ l (α l).1).jet (α l).2).spectralMeasure
  let B := ∏ l, E l
  have hb (x : Fin n → ℤ × ℤ) : ‖∏ l, φ.jetValue l (α l) (x l)‖ ≤ B := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun l _ => ((φ l (α l).1).jet (α l).2).norm_value_le _)
  apply Summable.of_norm
  refine (hK.norm.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- Full low-test equality also determines the centered outgoing
pairing. At positive engineering order the two tests agree.
At the marginal order the zero-momentum probe identifies the
coefficient of the subtracted origin term (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem hmsosSampledSourceCenteredPairingAt_of_fullLowPairing
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U W : SourceRGRawKernel)
    (hU : ∀ k α, Summable (U (2 * k + 2) α))
    (hW : ∀ k α, Summable (W (2 * k + 2) α))
    (h : ∀ k {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
      (∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U (2 * k + 2) α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W (2 * k + 2) α x * ∏ l, φ.jetValue l (α l) (x l)) :
    HmsosSampledSourceCenteredPairingAt D j U W := by
  intro k R φ hR hφ ψ
  let X := Fin (2 * k + 2) → ℤ × ℤ
  let Phase (α : Fin (2 * k + 2) → JetLeg) (x : X) := ∏ l, φ.jetValue l (α l) (x l)
  let C (α : Fin (2 * k + 2) → JetLeg) :=
    if k + jetWordOrder α = 0 then Phase α 0 else 0
  have hC (α : Fin (2 * k + 2) → JetLeg) :
      (∑' x : X, U (2 * k + 2) α x * C α) = ∑' x : X, W (2 * k + 2) α x * C α := by
    by_cases hα : k + jetWordOrder α = 0
    · have ha : jetWordOrder α = 0 := Nat.eq_zero_of_add_eq_zero_left hα
      let b (i : Fin (2 * k + 2)) := (α i).1
      have hab : (fun i => (b i, JetMultiIndex.zero)) = α := by
        funext i
        have hi : (α i).2.order ≤ jetWordOrder α :=
          Finset.single_le_sum (f := fun l => (α l).2.order)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [ha] at hi
        exact Prod.ext rfl ((JetMultiIndex.order_eq_zero_iff _).mp (Nat.le_zero.mp hi)).symm
      have h₀ : (0 : ℂ) ∈ jetAdaptedLowRegion D j := by
        have hs : 0 ≤ infraredScale D.shell j := div_nonneg D.shell.dStar.property.le (by positivity)
        change momentumNorm (D.A (0 : ℝ × ℝ)) ≤ _
        rw [map_zero]
        simpa [momentumNorm] using (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hs)
      have he := sourceRGRaw_zeroJetPositionSum_eq_of_fullLowPairing U W Real.pi_pos.le h₀ b
        (fun θ hθ => h k θ le_rfl hθ)
      rw [hab] at he
      rw [tsum_mul_right, tsum_mul_right, he]
    · simp only [C, ite_eq_right hα, mul_zero, tsum_zero]
  have hs (K : SourceRGRawKernel) (hK : ∀ α, Summable (K (2 * k + 2) α)) (α) :
      Summable (fun x => K (2 * k + 2) α x * Phase α x) :=
    sourceRGRawLowTest_product_summable φ α _ (hK α)
  have ht (K : SourceRGRawKernel) (α) (x : X) :
      K (2 * k + 2) α x * ψ α x =
        K (2 * k + 2) α x * Phase α x - K (2 * k + 2) α x * C α := by
    have hz (l : Fin (2 * k + 2)) : (0 : X) l = 0 := rfl
    simp only [ψ, sourceRGRawOutgoingLowTest, Phase, C, hz, mul_sub]
  have hrow (K : SourceRGRawKernel) (hK : ∀ α, Summable (K (2 * k + 2) α)) (α) :
      Summable (fun x => K (2 * k + 2) α x * ψ α x) :=
    ((hs K hK α).sub ((hK α).mul_right (C α))).congr (fun x => (ht K α x).symm)
  have hsum (K : SourceRGRawKernel) (hK : ∀ α, Summable (K (2 * k + 2) α)) (α) :
      (∑' x, K (2 * k + 2) α x * ψ α x) =
      (∑' x, K (2 * k + 2) α x * Phase α x) - ∑' x, K (2 * k + 2) α x * C α := by
    simp_rw [ht]
    exact (hs K hK α).tsum_sub ((hK α).mul_right (C α))
  refine ⟨fun α => ⟨hrow U (hU k) α, hrow W (hW k) α⟩, ?_⟩
  change (∑ α, ∑' x : X, U (2 * k + 2) α x * ψ α x) =
    ∑ α, ∑' x : X, W (2 * k + 2) α x * ψ α x
  have hsumFin (K : SourceRGRawKernel) (hK : ∀ α, Summable (K (2 * k + 2) α)) :
      (∑ α, ∑' x : X, K (2 * k + 2) α x * ψ α x) =
      (∑ α, ∑' x : X, K (2 * k + 2) α x * Phase α x) -
        (∑ α, ∑' x : X, K (2 * k + 2) α x * C α) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun α _ => hsum K hK α)
  rw [hsumFin U (hU k), hsumFin W (hW k)]
  have hc : (∑ α, ∑' x : X, U (2 * k + 2) α x * C α) =
      ∑ α, ∑' x : X, W (2 * k + 2) α x * C α :=
    Finset.sum_congr rfl (fun α _ => hC α)
  rw [hc]
  exact congrArg (· - ∑ α, ∑' x, W (2 * k + 2) α x * C α) (h k φ hR hφ)

end TiltedIsing.Impl.RG

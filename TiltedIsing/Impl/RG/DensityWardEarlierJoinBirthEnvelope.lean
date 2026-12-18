-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthFamily
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthFamily
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack
import all TiltedIsing.Impl.Reference.SquareChartSourceDegree
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Data.Fintype.Powerset

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem earlierJoinBirth_tuplePrice_tsum_le
    {I : (r : ℕ) → Fin (r+2) → Type}
    (E : ∀ r k, I r k → ℝ≥0∞) (B : ∀ r, Fin (r+2) → ℝ≥0∞) (θ M e : ℝ≥0∞)
    (hE : ∀ r k, (∑' a, E r k a) ≤ B r k)
    (hProd : ∀ r, ∏ k, B r k ≤ M * e^r) (hSmall : θ * e ≤ 1/4) :
    (∑' r, ∑' p : ∀ k, I r k, (128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * θ^(r+1)) *
      ∏ k, E r k (p k)) ≤ 256 * θ * M := by
  calc
    _ ≤ ∑' r : ℕ, (128 * θ * M) * ((2 : ℝ≥0∞)⁻¹)^r := by
      apply ENNReal.tsum_le_tsum
      intro r
      simp only [ENNReal.tsum_mul_left, tsum_terminalInputProduct (E r)]
      exact (mul_le_mul' le_rfl ((Finset.prod_le_prod fun k _ => hE r k).trans (hProd r))).trans
        (earlierJoinBirth_order_mul_le r θ e M hSmall)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]; ring

set_option backward.isDefEq.respectTransparency false in
/-- Each creation tuple has a common price for the sum of its retained
subsets. The ordinary activity gives a summable price across tuple orders. -/
theorem selectedEarlierJoinBirth_groupedPrice_of_wordMajorants
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ {I : (r : ℕ) → Fin (r+2) → Type}
      (E : ∀ r k, I r k → ℝ≥0∞) (B : ∀ r, Fin (r+2) → ℝ≥0∞) (M e : ℝ≥0∞),
    (∀ r k, (∑' a, E r k a) ≤ B r k) → (∀ r k, B r k < ⊤) →
    (∀ r, ∏ k, B r k ≤ M * e^r) → ENNReal.ofReal θ * e ≤ 1/4 →
    ∃ C : ∀ r, (∀ k, I r k) → ℝ≥0∞,
      (∑' r, ∑' p, C r p) ≤ 256 * ENNReal.ofReal θ * M ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let T := packet7InitialRadius D / 2 * L
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
        letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
        ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
        ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
        ∀ (words : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k)),
        (∀ r k a, nativeJetMass T κ ρ R R (words r k a).dirs (words r k a).measure ≤ E r k a) →
        ∀ r (p : ∀ k, I r k),
          let a k := words r k (p k)
          let dirs k := (a k).dirs
          let K := NativePositionRetainedSubset (fun k => (a k).degree) (fun k => (a k).colors)
          nativeJetFamilyMass (fun K' : K => K'.degree) T κ ρ (R/2) (R/2) (fun K' => K'.directions dirs)
            (fun K' => earlierJoinBirthCoefficient D g L j 0 dirs (earlierJoinBirthSlots r)
              (fun k => (a k).measure) (fun _ => 1) K') ≤ C r p := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ := selectedEarlierJoinBirthTuple_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro I E B M e hE hB hProd hSmall
  let c (r : ℕ) := 128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ^(r+1)
  let C (r : ℕ) (p : ∀ k, I r k) := c r * ∏ k, E r k (p k)
  refine ⟨C, ?_, ?_⟩
  · exact earlierJoinBirth_tuplePrice_tsum_le E B (ENNReal.ofReal θ) M e hE hProd hSmall
  intro i g j L hL D R T hz hSide κ ρ hκ hk hρΓ words hWords r p a dirs K
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hVar (k : Fin (r+2)) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(a k).measure.variation) < ⊤ := by
    have hMass := (hWords r k (p k)).trans_lt
      ((ENNReal.le_tsum (f := E r k) (p k)).trans_lt ((hE r k).trans_lt (hB r k)))
    exact earlierJoinMass_lt_top_weight (a k) T κ ρ R hR hρ hMass
  exact (hTuple i g j L hL hz hSide κ ρ hκ hk hρΓ (fun k => (a k).colors)
    0 dirs (earlierJoinBirthSlots r) (fun k => (a k).measure) (fun _ => 1)
    (fun _ => by norm_num) (fun k => (a k).dirs_length) (fun k => (a k).positive) hVar).trans
    (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hWords r k (p k)))

private theorem earlierJoinBirth_retainedCard_le
    {r : ℕ} {f : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
    (hf : ∀ k, Even (f k)) :
    Fintype.card (NativePositionRetainedSubset f β) ≤ 2^(∑ k, f k) := by
  classical
  let e := (nativePositionRetainedSubsetSlotsEquiv hf β).symm
  have h := Fintype.card_le_of_injective (fun a => (e a).val)
    (Subtype.val_injective.comp e.injective)
  simpa only [Fintype.card_pi, Fintype.card_finset, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] using h

private theorem earlierJoinBirth_retainedPrices_tsum_le
    {I : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (C : I → ℝ≥0∞) (n : I → ℕ) (hCard : ∀ i, Fintype.card (K i) ≤ 2^(n i)) :
    (∑' a : Σ i, K i, ((2 : ℝ≥0∞)^(n a.1))⁻¹ * C a.1) ≤ ∑' i, C i := by
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro i
  change (∑' _ : K i, ((2 : ℝ≥0∞)^(n i))⁻¹ * C i) ≤ C i
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have h : (Fintype.card (K i) : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^(n i) := by
    exact_mod_cast hCard i
  exact (mul_le_mul' (mul_le_mul' h le_rfl) le_rfl).trans_eq (by
    rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul])

set_option backward.isDefEq.respectTransparency false in
/-- Charge each retained birth a common price at the outgoing half scale.
The factor two in the incoming degree weight pays for the number of
retained subsets of each tuple. -/
theorem selectedEarlierJoinBirth_retainedPrices_of_wordMajorants
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ {I : (r : ℕ) → Fin (r+2) → Type}
      (V : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
      (E : ∀ r k, I r k → ℝ≥0∞) (B : ∀ r, Fin (r+2) → ℝ≥0∞) (M e : ℝ≥0∞),
    M < ⊤ → (∀ r k, (∑' a, E r k a) ≤ B r k) → (∀ r k, B r k < ⊤) →
    (∀ r, ∏ k, B r k ≤ M * e^r) → ENNReal.ofReal θ * e ≤ 1/4 →
    let K (r : ℕ) (p : ∀ k, I r k) :=
      NativePositionRetainedSubset (fun k => (V r k (p k)).degree) (fun k => (V r k (p k)).colors)
    ∃ C : (Σ r p, K r p) → ℝ≥0∞,
      (∑' a, C a) < ⊤ ∧ (∑' a, C a) ≤ 256 * ENNReal.ofReal θ * M ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let T := packet7InitialRadius D / 2 * L
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
        letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
        ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
        ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
        ∀ (U : ∀ r k a, VM (V r k a).degree (earlierJoinBirthArity r k)),
        (∀ r k a, nativeJetMass T κ (2*ρ) R R (V r k a).dirs (U r k a) ≤ E r k a) →
        ∀ r (p : ∀ k, I r k) (a : K r p),
          let dirs k := (V r k (p k)).dirs
          nativeJetMass T κ ρ (R/2) (R/2) (a.directions dirs)
            (earlierJoinBirthCoefficient D g L j 0 dirs (earlierJoinBirthSlots r)
              (fun k => U r k (p k)) (fun _ => 1) a) ≤ C ⟨r,p,a⟩ := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ := selectedEarlierJoinBirthTuple_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro I V E B M e hM hE hB hProd hSmall K
  let N (r : ℕ) (p : ∀ k, I r k) := ∑ k, (V r k (p k)).degree
  let price (r : ℕ) (p : ∀ k, I r k) :=
    (128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ^(r+1)) * ∏ k, E r k (p k)
  let f (a : Σ r p, K r p) := ((2 : ℝ≥0∞)^(N a.1 a.2.1))⁻¹ * price a.1 a.2.1
  have hTotal : (∑' a, f a) ≤ 256 * ENNReal.ofReal θ * M := by
    rw [← (Equiv.sigmaAssoc K).tsum_eq f]
    exact (earlierJoinBirth_retainedPrices_tsum_le
      (K := fun a : Σ r, ∀ k, I r k => K a.1 a.2)
      (fun a => price a.1 a.2) (fun a => N a.1 a.2)
      (fun a => earlierJoinBirth_retainedCard_le _ (fun k => (V a.1 k (a.2 k)).even))).trans
      (by rw [ENNReal.tsum_sigma']; exact earlierJoinBirth_tuplePrice_tsum_le E B _ M e hE hProd hSmall)
  refine ⟨f, hTotal.trans_lt (ENNReal.mul_lt_top (by finiteness) hM), hTotal, ?_⟩
  intro i g j L hL D R T hz hSide κ ρ hκ hk hρΓ U hWords r p a dirs
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  let x (k : Fin (r+2)) := V r k (p k)
  let input (k : Fin (r+2)) := nativeJetMass T κ ρ R R (dirs k) (U r k (p k))
  have hVar (k : Fin (r+2)) :
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U r k (p k)).variation) < ⊤ := by
    exact earlierJoinMass_lt_top_weight {x k with measure := U r k (p k)} T κ (2*ρ) R hR (by positivity)
      ((hWords r k (p k)).trans_lt
        ((ENNReal.le_tsum (f := E r k) (p k)).trans_lt ((hE r k).trans_lt (hB r k))))
  let output (k : K r p) := nativeJetMass T κ ρ (R/2) (R/2) (k.directions dirs)
    (earlierJoinBirthCoefficient D g L j 0 dirs (earlierJoinBirthSlots r)
      (fun k => U r k (p k)) (fun _ => 1) k)
  have hOut : output a ≤
      (128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ^(r+1)) * ∏ k, input k :=
    (ENNReal.le_tsum (f := output) a).trans
      (hTuple i g j L hL hz hSide κ ρ hκ hk hρΓ (fun k => (x k).colors)
        0 dirs (earlierJoinBirthSlots r) (fun k => U r k (p k)) (fun _ => 1)
        (fun _ => by norm_num) (fun k => (x k).dirs_length) (fun k => (x k).positive) hVar)
  have hReserve (k : Fin (r+2)) : (2 : ℝ≥0∞)^(x k).degree * input k ≤ E r k (p k) := by
    have h := nativeJetMass_degree_reserve_mul T κ (2*ρ) R R 2 hR.le (by positivity)
      (by norm_num) (dirs k) (U r k (p k))
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      mul_div_cancel_left₀ _ (by norm_num)] at h
    exact h.trans_le (hWords r k (p k))
  let F : ℝ≥0∞ := 2^(N r p)
  have hF : F * output a ≤ price r p := by
    refine (mul_le_mul' le_rfl hOut).trans ?_
    calc
      _ = (128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ^(r+1)) *
          ∏ k, ((2 : ℝ≥0∞)^(x k).degree * input k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        change F * (_ * _) = _ * (F * _)
        ac_rfl
      _ ≤ price r p := mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hReserve k)
  have h := mul_le_mul' (le_refl F⁻¹) hF
  have hF₀ : F ≠ 0 := by dsimp [F]; positivity
  have hFfin : F ≠ ⊤ := by dsimp [F]; finiteness
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hF₀ hFfin, one_mul] at h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

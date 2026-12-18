-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSourceTrack
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

/-! # The guards of the plane size step at depth `p`, from the depth-`p` state

In the joint induction on depth, the step at depth `p` must use
only quantities available at depth `p`. This file records which quantities
the plane size step (X4) consumes when it reaches depth `p = j₀ + J`, and
discharges its run guards from two depth-`p` state components:

* the local-value component `Packet7R1DepthLocalState D g Q p`:
 `‖z_k‖ ≤ 1/100` for the native step ratios `z_k = nativeStepRatio D g k`
 and the quartic prefix bound `‖q_k‖ ≤ Q‖g‖` for `k ≤ p`;
* the R1 component `Packet7R1DepthR1State D g w p`: the initial outgoing
 density does not vanish and consecutive densities satisfy
 `‖d_k‖ ≤ 41/40·‖d_{k+1}‖` for `k < p`.

The R1 component follows either from the global multiplier normalization
(`Packet7C3NativeOneSourceComplexDisc`, on a smaller disc), or, without any
quantity beyond depth `p`, from the signed one-source recursion with its
carry and lag bounds at the steps `k < p` (`norm_le_succ_of_signedRecursion_upTo`).

The divisor `nativeDivisor D g k = 1 + z_k`, the output normalization of
the prescribed history at `k` is `nativeDivisor D g (k+1)`, and its quartic
at `k` is `packet7C3ComplexQuartic D k g` (all by `rfl`). -/

public section

open Finset Metric
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

theorem nativeDivisor_eq_one_add_stepRatio (D : AdaptedInfraredCutoffData) (g : ℂ) (k : ℕ) :
    nativeDivisor D g k = 1 + nativeStepRatio D g k := rfl

theorem packet7C3NativeOrdinaryHistory_normalization_eq (D : AdaptedInfraredCutoffData)
    (g : ℂ) (k : ℕ) :
    (packet7C3NativeOrdinaryHistory D g).normalization k = nativeDivisor D g (k + 1) := rfl

theorem packet7C3NativeOrdinaryHistory_quartic_eq (D : AdaptedInfraredCutoffData)
    (g : ℂ) (k : ℕ) :
    ((packet7C3NativeOrdinaryHistory D g).localCoefficients k).quartic =
      packet7C3ComplexQuartic D k g := rfl

theorem norm_inv_one_add_le_of_small {z : ℂ} (hz : ‖z‖ ≤ 1/17) : ‖(1 + z)⁻¹‖ ≤ 17/16 := by
  have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + z‖ + ‖z‖ := by
    calc ‖(1 : ℂ)‖ = ‖(1 + z) - z‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_one] at h1
  have hlow : 16/17 ≤ ‖1 + z‖ := by linarith
  rw [norm_inv]
  calc ‖1 + z‖⁻¹ ≤ (16/17 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ = 17/16 := by norm_num

theorem norm_one_add_le_ratio_of_small {z z' : ℂ} (hz : ‖z‖ ≤ 1/100) (hz' : ‖z'‖ ≤ 1/100) :
    ‖1 + z‖ ≤ 41/40 * ‖1 + z'‖ := by
  have hup : ‖1 + z‖ ≤ 101/100 :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + z'‖ + ‖z'‖ := by
    calc ‖(1 : ℂ)‖ = ‖(1 + z') - z'‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_one] at h1
  linarith

theorem ne_zero_of_norm_sub_one_lt_one {x : ℂ} (h : ‖x - 1‖ < 1) : x ≠ 0 := by
  rintro rfl
  simp at h

/-- The quartic guard of the plane track from the quartic prefix bound,
uniformly over the selected charts (`sqrtDisc ≥ s`). -/
theorem selected_quartic_div_sqrtDisc_sq_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) (i : W.weights × DressedSourceParameter s.val b₀)
    {g : ℂ} {Q : ℝ} (hQ : 0 ≤ Q) (k : ℕ)
    (h : ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) k g‖ ≤ Q * ‖g‖) :
    ‖((packet7C3NativeOrdinaryHistory (packet7C3SelectedChart P i) g).localCoefficients k).quartic /
        ((packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc : ℂ)^2‖ ≤
      Q / s.val^2 * ‖g‖ := by
  rw [packet7C3NativeOrdinaryHistory_quartic_eq]
  have hs := packet7C3SelectedChart_sqrtDisc_ge P i
  have hs0 : 0 < s.val := s.property
  set d := (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc
  have hd0 : 0 < d := hs0.trans_le hs
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
  have hsd : s.val^2 ≤ d^2 := pow_le_pow_left₀ hs0.le hs 2
  calc ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) k g‖ / d^2
      ≤ Q * ‖g‖ / d^2 := div_le_div_of_nonneg_right h (by positivity)
    _ ≤ Q * ‖g‖ / s.val^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsd
    _ = Q / s.val^2 * ‖g‖ := by ring

theorem decay_three_quarters_le : decay (3/4) ≤ 3/5 := by
  have h0 : 0 ≤ decay (3/4) := (decay_pos _).le
  have h4 : decay (3/4) ^ 4 = 1/8 := by
    rw [decay_pow]
    rw [show -(3/4 : ℝ) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have : (3/5 : ℝ)^4 < decay (3/4) ^ 4 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  rw [h4] at this
  norm_num at this

/-- **The density ratio from the signed one-source recursion, in prefix
form.** If `q (k+1) = a_k q_k + Σ_{l ≤ k} K_{k,l} q_{k-l}` with
`‖a_k - 1‖ ≤ ε`, `‖K_{k,l}‖ ≤ ε·r^l`, `r ≤ 3/5`, `ε ≤ 1/200` at every step
`k < J`, then `‖q_k‖ ≤ 41/40·‖q_{k+1}‖` for `k < J`. Only the recursion
data at the steps below `J` is used. -/
theorem norm_le_succ_of_signedRecursion_upTo (q a : ℕ → ℂ) (K : ℕ → ℕ → ℂ)
    {ε r : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/200) (hr : 0 ≤ r) (hr' : r ≤ 3/5) (J : ℕ)
    (hcarry : ∀ k < J, ‖a k - 1‖ ≤ ε)
    (hlag : ∀ k < J, ∀ l ≤ k, ‖K k l‖ ≤ ε * r ^ l)
    (hrec : ∀ k < J, q (k + 1) = a k * q k + ∑ l ∈ range (k + 1), K k l * q (k - l)) :
    ∀ k < J, ‖q k‖ ≤ 41/40 * ‖q (k + 1)‖ := by
  have inv : ∀ n ≤ J, ∀ l ≤ n, ‖q (n - l)‖ ≤ (41/40 : ℝ)^l * ‖q n‖ := by
    intro n hn
    induction n with
    | zero =>
      intro l hl
      have : l = 0 := by omega
      subst this
      simp
    | succ n ih =>
      have hnJ : n < J := hn
      have ih' := ih hnJ.le
      -- lower bound on the next term
      have hsum : ‖∑ l ∈ range (n + 1), K n l * q (n - l)‖ ≤ ε * (8/3) * ‖q n‖ := by
        calc ‖∑ l ∈ range (n + 1), K n l * q (n - l)‖
            ≤ ∑ l ∈ range (n + 1), ‖K n l * q (n - l)‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ range (n + 1), ε * (5/8 : ℝ)^l * ‖q n‖ := by
            refine sum_le_sum fun l hl => ?_
            have hl' : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
            rw [norm_mul]
            have hK := hlag n hnJ l hl'
            have hq := ih' l hl'
            have hrl : r ^ l * (41/40 : ℝ)^l ≤ (5/8 : ℝ)^l := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) (by nlinarith) l
            calc ‖K n l‖ * ‖q (n - l)‖ ≤ (ε * r ^ l) * ((41/40 : ℝ)^l * ‖q n‖) :=
                  mul_le_mul hK hq (norm_nonneg _) (by positivity)
              _ = ε * (r ^ l * (41/40 : ℝ)^l) * ‖q n‖ := by ring
              _ ≤ ε * (5/8 : ℝ)^l * ‖q n‖ := by gcongr
          _ = ε * (∑ l ∈ range (n + 1), (5/8 : ℝ)^l) * ‖q n‖ := by
            rw [← sum_mul, ← mul_sum]
          _ ≤ ε * (8/3) * ‖q n‖ := by
            have hg := sum_range_pow_le (r := (5/8 : ℝ)) (by norm_num) (by norm_num) (n + 1)
            have : (1 : ℝ) / (1 - 5/8) = 8/3 := by norm_num
            rw [this] at hg
            gcongr
      have ha : 1 - ε ≤ ‖a n‖ := by
        have h1 : ‖(1 : ℂ)‖ ≤ ‖a n‖ + ‖a n - 1‖ := by
          calc ‖(1 : ℂ)‖ = ‖a n - (a n - 1)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        rw [norm_one] at h1
        linarith [hcarry n hnJ]
      have hlow : 40/41 * ‖q n‖ ≤ ‖q (n + 1)‖ := by
        rw [hrec n hnJ]
        have h1 : ‖a n * q n‖ ≤ ‖a n * q n + ∑ l ∈ range (n + 1), K n l * q (n - l)‖ +
            ‖∑ l ∈ range (n + 1), K n l * q (n - l)‖ := by
          calc ‖a n * q n‖ = ‖(a n * q n + ∑ l ∈ range (n + 1), K n l * q (n - l)) -
                ∑ l ∈ range (n + 1), K n l * q (n - l)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        rw [norm_mul] at h1
        have hqn := norm_nonneg (q n)
        have h2 : (1 - ε) * ‖q n‖ ≤ ‖a n‖ * ‖q n‖ := mul_le_mul_of_nonneg_right ha hqn
        nlinarith
      intro l hl
      rcases l with _ | l
      · simp
      · have hl' : l ≤ n := by omega
        have h := ih' l hl'
        rw [show n + 1 - (l + 1) = n - l by omega]
        calc ‖q (n - l)‖ ≤ (41/40 : ℝ)^l * ‖q n‖ := h
          _ ≤ (41/40 : ℝ)^l * (41/40 * ‖q (n + 1)‖) := by
            gcongr
            linarith
          _ = (41/40 : ℝ)^(l + 1) * ‖q (n + 1)‖ := by ring
  intro k hk
  have h := inv (k + 1) hk 1 (by omega)
  simpa using h

/-- The local-value component of the joint state at depth `p`: the native
step ratios satisfy `‖z_k‖ ≤ 1/100` and the native quartic satisfies the
prefix bound `‖q_k‖ ≤ Q‖g‖`, for every `k ≤ p`. -/
@[expose] def Packet7R1DepthLocalState (D : AdaptedInfraredCutoffData) (g : ℂ) (Q : ℝ)
    (p : ℕ) : Prop :=
  (∀ k ≤ p, ‖nativeStepRatio D g k‖ ≤ 1/100) ∧
    ∀ k ≤ p, ‖packet7C3ComplexQuartic D k g‖ ≤ Q * ‖g‖

/-- The R1 component of the joint state at depth `p`: the initial outgoing
density does not vanish and the consecutive densities below `p` satisfy the
ratio bound `41/40`. -/
@[expose] def Packet7R1DepthR1State (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (p : ℕ) : Prop :=
  packet7C3ComplexOutgoingDensity D g 0 w ≠ 0 ∧
    ∀ k < p, ‖packet7C3ComplexDensity D g k w‖ ≤ 41/40 * ‖packet7C3ComplexDensity D g (k+1) w‖

/-- The R1 component at depth `p` from the signed one-source recursion at
the steps below `p` only. -/
theorem packet7R1DepthR1State_of_signedRows (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (K : ℕ → ℕ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/200) (p : ℕ)
    (hOut : ‖packet7C3ComplexOutgoingDensity D g 0 w - 1‖ < 1)
    (hcarry : ∀ k < p, ‖nativeCarry D k g - 1‖ ≤ ε)
    (hlag : ∀ k < p, ∀ l ≤ k, ‖K k l‖ ≤ ε * decay (3/4) ^ l)
    (hrows : ∀ k < p, packet7C3ComplexDensity D g (k + 1) w =
      nativeCarry D k g * packet7C3ComplexDensity D g k w +
        ∑ l ∈ range (k + 1), K k l * packet7C3ComplexDensity D g (k - l) w) :
    Packet7R1DepthR1State D g w p :=
  ⟨ne_zero_of_norm_sub_one_lt_one hOut,
    norm_le_succ_of_signedRecursion_upTo (fun k => packet7C3ComplexDensity D g k w)
      (fun k => nativeCarry D k g) K hε hε' (decay_pos _).le decay_three_quarters_le p
      hcarry hlag hrows⟩

/-- The R1 component at every depth from the global multiplier
normalization, on the subdisc `C‖g‖ ≤ 1/200`. -/
theorem packet7R1DepthR1State_of_complexDisc {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} {r : ℝ} {rho : ι → ℤˣ → ℂ → ℂ}
    (h : Packet7C3NativeOneSourceComplexDisc D r rho) :
    ∃ C : ℝ, 0 < C ∧ ∀ i w g, g ∈ ball (0 : ℂ) r → C * ‖g‖ ≤ 1/200 →
      ∀ p, Packet7R1DepthR1State (D i) g w p := by
  obtain ⟨-, ⟨C, hC, hρ⟩, hinit, -⟩ := h
  exact ⟨C, hC, fun i w g hg hsmall p =>
    ⟨hinit i w g hg, fun k _ => ComplexHalfRateOn.norm_le_succ hρ (i, w) hg hsmall k⟩⟩

/-- **X4, ordinary sector, at depth `p = j₀ + J` from the depth-`p` state.**
The run guards of `selectedPositionPlaneTrack_ordinaryRemainder_le_upTo`
at the steps `k < J` are discharged from `Packet7R1DepthLocalState D g Q p`:
the step ratio at `j₀+k`, the normalization `1 + z_{j₀+k+1}` and the
quartic at `j₀+k+1` all have index at most `p`. The quartic guard
constant is `Q/s²`, uniform over the selected charts. -/
theorem selectedPositionPlaneTrack_ordinaryRemainder_le_of_depthState
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B₀ : ℝ, 0 ≤ Q → 0 ≤ B₀ →
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2)
      (J : ℕ),
      let D := packet7C3SelectedChart P i
      ‖g‖ < δ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      Packet7R1DepthLocalState D g Q (j₀ + J) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      ∀ j ≤ J, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (A * ‖g‖) ∧
        nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (A * ‖g‖) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, h⟩ := selectedPositionPlaneTrack_ordinaryRemainder_le_upTo P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, fun κ hκ hcap ρ hρ hρΓ hU Q B₀ hQ hB₀ => ?_⟩
  obtain ⟨A, δ, hA, hδ, hT⟩ := h κ hκ hcap ρ hρ hρΓ hU (Q / s.val^2) B₀ (by positivity) hB₀
  refine ⟨A, δ, hA, hδ, ?_⟩
  intro i g w j₀ base seed J D hg hDirs hL h1 h2
  refine hT i g w j₀ base seed J hg hDirs ?_ ?_ ?_ h1 h2
  · exact fun k hk => (hL.1 (j₀+k) (by omega)).trans (by norm_num)
  · intro k hk
    rw [packet7C3NativeOrdinaryHistory_normalization_eq, nativeDivisor_eq_one_add_stepRatio]
    exact norm_inv_one_add_le_of_small ((hL.1 (j₀+k+1) (by omega)).trans (by norm_num))
  · exact fun k hk => selected_quartic_div_sqrtDisc_sq_le P i hQ (j₀+k+1) (hL.2 _ (by omega))

/-- **X4, one-source sector, at depth `p = j₀ + J` from the depth-`p`
state.** The guards of `selectedPositionPlaneTrack_sourceRemainder_le_upTo`
at the steps `k < J` are discharged from `Packet7R1DepthLocalState D g Q p`
and `Packet7R1DepthR1State D g w p`: the inverse divisor at `j₀+k`, the
divisor ratio between `j₀+k` and `j₀+k+1`, and the density ratio at
`j₀+k < p`. No quantity of index above `p` is used. -/
theorem selectedPositionPlaneTrack_sourceRemainder_le_of_depthState
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B₀ : ℝ, 0 ≤ Q → 0 ≤ B₀ →
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2)
      (J : ℕ),
      let D := packet7C3SelectedChart P i
      let σ (k : ℕ) := ‖nativePositionMarkedContactAmplitude D g w (j₀+k)‖
      ‖g‖ < δ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      Packet7R1DepthLocalState D g Q (j₀ + J) →
      Packet7R1DepthR1State D g w (j₀ + J) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 1 seed ≤ ENNReal.ofReal (B₀ * σ 0) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 1 seed ≤ ENNReal.ofReal (B₀ * σ 0) →
      ∀ j ≤ J, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (B * σ j) ∧
        nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (B * σ j) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, h⟩ := selectedPositionPlaneTrack_sourceRemainder_le_upTo P
  refine ⟨Γ, κ₀, hΓ, hκ₀, fun κ hκ hcap ρ hρ hρΓ hU Q B₀ hQ hB₀ => ?_⟩
  obtain ⟨B, δ, hB, hδ, hT⟩ := h κ hκ hcap ρ hρ hρΓ hU (Q / s.val^2) B₀ (by positivity) hB₀
  refine ⟨B, δ, hB, hδ, ?_⟩
  intro i g w j₀ base seed J D σ hg hDirs hL hR1 h1 h2 h3 h4
  refine hT i g w j₀ base seed J hg hDirs ?_ ?_ ?_ ?_ ?_ h1 h2 h3 h4
  · exact fun k hk => (hL.1 (j₀+k) (by omega)).trans (by norm_num)
  · intro k hk
    rw [packet7C3NativeOrdinaryHistory_normalization_eq, nativeDivisor_eq_one_add_stepRatio]
    exact norm_inv_one_add_le_of_small ((hL.1 (j₀+k+1) (by omega)).trans (by norm_num))
  · intro k hk
    rw [nativeDivisor_eq_one_add_stepRatio]
    exact norm_inv_one_add_le_of_small ((hL.1 (j₀+k) (by omega)).trans (by norm_num))
  · exact fun k hk => selected_quartic_div_sqrtDisc_sq_le P i hQ (j₀+k+1) (hL.2 _ (by omega))
  · intro k hk
    have hdiv : ‖nativeDivisor D g (j₀+k)‖ ≤ 41/40 * ‖nativeDivisor D g (j₀+k+1)‖ := by
      rw [nativeDivisor_eq_one_add_stepRatio, nativeDivisor_eq_one_add_stepRatio]
      exact norm_one_add_le_ratio_of_small (hL.1 _ (by omega)) (hL.1 _ (by omega))
    exact nativePositionMarkedContactAmplitude_norm_le_succ D g w (j₀+k) hR1.1
      (hR1.2 (j₀+k) (by omega)) hdiv

end TiltedIsing.Impl.Reference.Packet7R1

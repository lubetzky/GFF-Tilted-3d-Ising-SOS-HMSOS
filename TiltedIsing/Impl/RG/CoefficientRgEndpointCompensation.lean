-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation

/-!
# The endpoint norm of the compensating quadratic `J_y`

`EndpointBudgetTied` requires `𝔈(U_{β,y} + J_y) ≤ δ` at the half-chart scale, the hypothesis
`𝔈(V₀) ≤ δ` of `thm:critical-flow-fixed-dispersion` (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) at the flow's actual initial
interaction `V₀ = U_{β,y} + J_y` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). The source bounds `𝔈_y(U_{β,y}) ≤ d_β`
(eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`]) at the outer scale `s₀` and places the matching parameter
in the ball `|y| ≤ M d_β` (Brouwer, the proof of Theorem 5.29 [`thm:matched-bulk-flow`]); it never bounds `𝔈(J_y)`. This file proves:

* `conditionalRGInfraredEndpointNorm_le_add_of_norm_le`: the endpoint norm is monotone and
  subadditive under pointwise domination of the kernels;
* `conditionalRGInfraredEndpointNorm_le_of_scale_le`: for `s' ≤ s`,
  `𝔈_{s'}(W) ≤ (s/s') 𝔈_s(W)` (the only negative power of the scale is `s^{-1}` at degree two);
* `conditionalRGInfraredEndpointNorm_compensatingJet_le`: in the norm at scale `s₀`, the zero-jet
  kernel of `J_y = JetKernel.localize p s (coefficientRgCompensatingJet y)` has
  `𝔈 ≤ 32 ε^{-2} (s/s₀) |y₀|` (its slope part carries derivative labels and is invisible to the
  zero-jet kernel; its constant part is on-site, of diameter and tree length zero);
* `coefficientRgCompensatedInitialInteraction_endpointNorm_le`: the combination, and
  `coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le`: from `𝔈_{s₀}(U) ≤ d` and
  `|y₀| ≤ M d`, `𝔈_{s₀/2}(U + J_y) ≤ (2 + 64 ε^{-2} M) d` — the constant depends only on `ε`
  and `M`, not on `β` or `y`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The pointwise step of the domination lemma. -/
theorem ennreal_ofReal_mul_mul_le_add {a a₁ a₂ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : a ≤ a₁ + a₂) :
    ENNReal.ofReal (a * A * B) ≤ ENNReal.ofReal (a₁ * A * B) + ENNReal.ofReal (a₂ * A * B) := by
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  calc a * A * B = a * (A * B) := by ring
    _ ≤ (a₁ + a₂) * (A * B) := mul_le_mul_of_nonneg_right h hAB
    _ = a₁ * A * B + a₂ * A * B := by ring

/-- **Domination and subadditivity of the endpoint norm** (eq. (5.13) [`eq:infrared-endpoint-norm`]): if every kernel
entry of `W` is bounded by the sum of the entries of `W₁` and `W₂`, then
`𝔈(W) ≤ 𝔈(W₁) + 𝔈(W₂)`. -/
theorem conditionalRGInfraredEndpointNorm_le_add_of_norm_le
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x})
    {W W₁ W₂ : ConditionalRGOrderedKernelFamily}
    (h : ∀ n α x, ‖W n α x‖ ≤ ‖W₁ n α x‖ + ‖W₂ n α x‖) :
    conditionalRGInfraredEndpointNorm ε s₀ κ W ≤
      conditionalRGInfraredEndpointNorm ε s₀ κ W₁ +
        conditionalRGInfraredEndpointNorm ε s₀ κ W₂ := by
  unfold conditionalRGInfraredEndpointNorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs with hn
  · rw [← mul_add]
    refine mul_le_mul_right ?_ _
    refine iSup_le fun root => ?_
    refine le_trans ?_ (add_le_add (le_iSup _ root) (le_iSup _ root))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun α => ?_
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    split_ifs
    · exact ennreal_ofReal_mul_mul_le_add (sq_nonneg _) (Real.exp_pos _).le (h n α x)
    · simp
  · simp

/-- Monotonicity of the endpoint norm under pointwise domination. -/
theorem conditionalRGInfraredEndpointNorm_mono
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x})
    {W W' : ConditionalRGOrderedKernelFamily} (h : ∀ n α x, ‖W n α x‖ ≤ ‖W' n α x‖) :
    conditionalRGInfraredEndpointNorm ε s₀ κ W ≤ conditionalRGInfraredEndpointNorm ε s₀ κ W' := by
  have h0 : conditionalRGInfraredEndpointNorm ε s₀ κ (fun _ _ _ => 0) = 0 := by
    unfold conditionalRGInfraredEndpointNorm
    simp
  have := conditionalRGInfraredEndpointNorm_le_add_of_norm_le ε s₀ κ (W₂ := fun _ _ _ => 0)
    (fun n α x => by simpa using h n α x)
  rwa [h0, add_zero] at this

/-- The tuple diameter is nonnegative. -/
theorem conditionalRGTupleDiameter_nonneg {n : ℕ} (x : Fin n → ℤ × ℤ) :
    0 ≤ conditionalRGTupleDiameter x := by
  unfold conditionalRGTupleDiameter
  refine Real.sSup_nonneg fun r hr => ?_
  obtain ⟨ij, rfl⟩ := hr
  exact Real.sqrt_nonneg _

/-- A spanning-tree cost is nonnegative. -/
theorem conditionalRGPositionTreeCost_nonneg {n : ℕ} (s₀ : ℝ) (x : Fin n → ℤ × ℤ)
    (T : SimpleGraph (Fin n)) : 0 ≤ conditionalRGPositionTreeCost s₀ x T := by
  unfold conditionalRGPositionTreeCost
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Spanning-tree costs are monotone in the scale. -/
theorem conditionalRGPositionTreeCost_mono {n : ℕ} {s' s : ℝ} (hs : s' ≤ s)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) :
    conditionalRGPositionTreeCost s' x T ≤ conditionalRGPositionTreeCost s x T := by
  unfold conditionalRGPositionTreeCost
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · unfold conditionalRGScaledEdgeLength
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  · exact le_rfl

/-- The minimum-tree length `ℓ_s` is monotone in the scale `s`. -/
theorem conditionalRGPositionTreeLength_mono {n : ℕ} {s' s : ℝ} (hs : s' ≤ s)
    (x : Fin n → ℤ × ℤ) :
    conditionalRGPositionTreeLength s' x ≤ conditionalRGPositionTreeLength s x := by
  unfold conditionalRGPositionTreeLength
  by_cases hT : ∃ T : SimpleGraph (Fin n), T.IsTree
  · obtain ⟨T₀, hT₀⟩ := hT
    refine le_csInf ⟨_, T₀, hT₀, rfl⟩ ?_
    rintro r ⟨T, hT, rfl⟩
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨T, hT, rfl⟩) (conditionalRGPositionTreeCost_mono hs x T)
    rintro r ⟨T', -, rfl⟩
    exact conditionalRGPositionTreeCost_nonneg _ _ _
  · have he : ∀ t : ℝ, {r : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧
        r = conditionalRGPositionTreeCost t x T} = ∅ := by
      intro t
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun T hT' _ => hT ⟨T, hT'⟩
    rw [he, he]

/-- The degree prefactor at a smaller scale: `s'^{n/2-2} ≤ (s/s') s^{n/2-2}` for `n ≥ 2`. -/
theorem rpow_scale_prefactor_le {s' s : ℝ} (hs' : 0 < s') (hs : s' ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    Real.rpow s' ((n : ℝ) / 2 - 2) ≤ s / s' * Real.rpow s ((n : ℝ) / 2 - 2) := by
  have hs0 : 0 < s := lt_of_lt_of_le hs' hs
  have hq0 : 0 < s' / s := div_pos hs' hs0
  have hq1 : s' / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hk : (-1 : ℝ) ≤ (n : ℝ) / 2 - 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsplit : Real.rpow s' ((n : ℝ) / 2 - 2) =
      Real.rpow (s' / s) ((n : ℝ) / 2 - 2) * Real.rpow s ((n : ℝ) / 2 - 2) := by
    change s' ^ ((n : ℝ) / 2 - 2) = (s' / s) ^ ((n : ℝ) / 2 - 2) * s ^ ((n : ℝ) / 2 - 2)
    rw [Real.div_rpow hs'.le hs0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs0 _).ne']
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0.le _)
  calc Real.rpow (s' / s) ((n : ℝ) / 2 - 2) ≤ Real.rpow (s' / s) (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hk
    _ = s / s' := by
        change (s' / s) ^ (-1 : ℝ) = s / s'
        rw [Real.rpow_neg_one, inv_div]

/-- **Scale comparison of the endpoint norm**: for `s' ≤ s`, `𝔈_{s'}(W) ≤ (s/s') 𝔈_s(W)`. The
spatial weights `(1 + s diam)²` and `e^{2κ ℓ_s}` increase with `s`, and the degree prefactor
`s^{n/2-2}` has exponent `≥ -1` (eq. (5.13) [`eq:infrared-endpoint-norm`]). -/
theorem conditionalRGInfraredEndpointNorm_le_of_scale_le
    (ε : ConditionalRGDegreeParameter) (s' s κ : {x : ℝ // 0 < x}) (hs : s'.val ≤ s.val)
    (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε s' κ W ≤
      ENNReal.ofReal (s.val / s'.val) * conditionalRGInfraredEndpointNorm ε s κ W := by
  unfold conditionalRGInfraredEndpointNorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs with hn
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg s.2.le s'.2.le)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
    · have hε : 0 ≤ Real.rpow ε.val (-(n : ℝ)) := Real.rpow_nonneg ε.2.1.le _
      have hf : 0 < (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hp := rpow_scale_prefactor_le s'.2 hs hn.1
      calc Real.rpow ε.val (-(n : ℝ)) * Real.rpow s'.val ((n : ℝ) / 2 - 2) /
            (Nat.factorial (n - 1) : ℝ)
          ≤ Real.rpow ε.val (-(n : ℝ)) * (s.val / s'.val * Real.rpow s.val ((n : ℝ) / 2 - 2)) /
            (Nat.factorial (n - 1) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hε) hf.le
        _ = s.val / s'.val * (Real.rpow ε.val (-(n : ℝ)) * Real.rpow s.val ((n : ℝ) / 2 - 2) /
            (Nat.factorial (n - 1) : ℝ)) := by ring
    · refine iSup_mono fun root => ENNReal.tsum_le_tsum fun α => ENNReal.tsum_le_tsum fun x => ?_
      split_ifs
      · refine ENNReal.ofReal_le_ofReal ?_
        have hd := conditionalRGTupleDiameter_nonneg x
        have h1 : (1 + s'.val * conditionalRGTupleDiameter x) ^ 2 ≤
            (1 + s.val * conditionalRGTupleDiameter x) ^ 2 := by
          have h0 : 0 ≤ 1 + s'.val * conditionalRGTupleDiameter x := by
            have := mul_nonneg s'.2.le hd
            linarith
          exact pow_le_pow_left₀ h0 (by nlinarith) 2
        have h2 : Real.exp (2 * κ.val * conditionalRGPositionTreeLength s'.val x) ≤
            Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by norm_num) κ.2.le))
          exact conditionalRGPositionTreeLength_mono hs x
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
          (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      · exact le_rfl
  · simp

/-! ## The on-site degree-two envelope -/

/-- The on-site degree-two envelope of size `K`: `K` on coincident pairs, zero otherwise. -/
noncomputable def conditionalRGOnsiteQuadraticEnvelope (K : ℝ) : ConditionalRGOrderedKernelFamily :=
  fun n _ x => if n = 2 ∧ ∀ i j : Fin n, x i = x j then (K : ℂ) else 0

/-- On a tuple with all positions equal the diameter vanishes. -/
theorem conditionalRGTupleDiameter_le_zero_of_diag {n : ℕ} {x : Fin n → ℤ × ℤ}
    (hx : ∀ i j, x i = x j) : conditionalRGTupleDiameter x ≤ 0 := by
  unfold conditionalRGTupleDiameter
  refine Real.sSup_nonpos fun r hr => ?_
  obtain ⟨ij, rfl⟩ := hr
  simp [hx ij.1 ij.2, momentumNorm]

/-- On a tuple with all positions equal the minimum-tree length vanishes. -/
theorem conditionalRGPositionTreeLength_le_zero_of_diag {n : ℕ} (s₀ : ℝ) {x : Fin n → ℤ × ℤ}
    (hx : ∀ i j, x i = x j) : conditionalRGPositionTreeLength s₀ x ≤ 0 := by
  unfold conditionalRGPositionTreeLength
  refine Real.sInf_nonpos fun r hr => ?_
  obtain ⟨T, -, rfl⟩ := hr
  unfold conditionalRGPositionTreeCost
  refine le_of_eq (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  split_ifs
  · simp [conditionalRGScaledEdgeLength, hx i j, momentumNorm]
  · rfl

/-- **The endpoint norm of the on-site envelope**: `𝔈_{s₀}(envelope K) ≤ 16 K ε^{-2} s₀^{-1}`
(only the degree two contributes; the coincident pair has zero diameter and tree length, and the
root-label sum has `4² = 16` terms). -/
theorem conditionalRGInfraredEndpointNorm_onsiteQuadraticEnvelope_le
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) {K : ℝ} (hK : 0 ≤ K) :
    conditionalRGInfraredEndpointNorm ε s₀ κ (conditionalRGOnsiteQuadraticEnvelope K) ≤
      ENNReal.ofReal (16 * K * (Real.rpow ε.val (-(2 : ℝ)) * s₀.val⁻¹)) := by
  classical
  unfold conditionalRGInfraredEndpointNorm
  have hc : Real.rpow ε.val (-((2 : ℕ) : ℝ)) * Real.rpow s₀.val (((2 : ℕ) : ℝ) / 2 - 2) /
      (Nat.factorial (2 - 1) : ℝ) = Real.rpow ε.val (-(2 : ℝ)) * s₀.val⁻¹ := by
    have h1 : (((2 : ℕ) : ℝ) / 2 - 2) = -1 := by norm_num
    rw [h1]
    change Real.rpow ε.val (-((2 : ℕ) : ℝ)) * s₀.val ^ (-1 : ℝ) / (Nat.factorial (2 - 1) : ℝ) = _
    rw [Real.rpow_neg_one]
    norm_num
  have hcnn : 0 ≤ Real.rpow ε.val (-(2 : ℝ)) * s₀.val⁻¹ :=
    mul_nonneg (Real.rpow_nonneg ε.2.1.le _) (inv_nonneg.2 s₀.2.le)
  refine le_trans (ENNReal.tsum_le_tsum (g := fun n => if n = 2 then
      ENNReal.ofReal (Real.rpow ε.val (-(2 : ℝ)) * s₀.val⁻¹) * (16 * ENNReal.ofReal K) else 0)
      fun n => ?_) ?_
  · by_cases hn : n = 2
    · subst hn
      rw [dif_pos ⟨le_rfl, even_two⟩, if_pos rfl, hc]
      refine mul_le_mul_right (iSup_le fun root => ?_) _
      have hx : ∀ α : Fin 2 → Fin 4, (∑' x : Fin 2 → ℤ × ℤ,
          if x ⟨0, by omega⟩ = root then
            ENNReal.ofReal (‖conditionalRGOnsiteQuadraticEnvelope K 2 α x‖ *
              (1 + s₀.val * conditionalRGTupleDiameter x) ^ 2 *
                Real.exp (2 * κ.val * conditionalRGPositionTreeLength s₀.val x))
          else 0) ≤ ENNReal.ofReal K := by
        intro α
        refine le_trans (ENNReal.tsum_le_tsum (g := fun x : Fin 2 → ℤ × ℤ =>
          if x = fun _ => root then ENNReal.ofReal K else 0) fun x => ?_) (by rw [tsum_ite_eq])
        by_cases hroot : x ⟨0, by omega⟩ = root
        · rw [if_pos hroot]
          unfold conditionalRGOnsiteQuadraticEnvelope
          by_cases hd : ∀ i j : Fin 2, x i = x j
          · have hxr : x = fun _ => root := by
              funext i
              rw [← hroot]
              exact hd i _
            rw [if_pos ⟨rfl, hd⟩, if_pos hxr]
            refine ENNReal.ofReal_le_ofReal ?_
            have hdi := conditionalRGTupleDiameter_le_zero_of_diag hd
            have hdi' := conditionalRGTupleDiameter_nonneg x
            have hdz : conditionalRGTupleDiameter x = 0 := le_antisymm hdi hdi'
            have hl := conditionalRGPositionTreeLength_le_zero_of_diag s₀.val hd
            have he : Real.exp (2 * κ.val * conditionalRGPositionTreeLength s₀.val x) ≤ 1 :=
              Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg (by norm_num) κ.2.le) hl)
            rw [hdz, mul_zero, add_zero, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hK]
            calc K * Real.exp (2 * κ.val * conditionalRGPositionTreeLength s₀.val x)
                ≤ K * 1 := mul_le_mul_of_nonneg_left he hK
              _ = K := mul_one K
          · rw [if_neg (fun h => hd h.2)]
            simp
        · rw [if_neg hroot]
          exact zero_le
      refine le_trans (ENNReal.tsum_le_tsum hx) ?_
      rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card]
      simp
    · rw [if_neg hn]
      split_ifs with h2
      · refine le_of_eq ?_
        refine mul_eq_zero_of_right _ ?_
        refine le_antisymm (iSup_le fun root => ?_) (zero_le)
        refine le_of_eq (ENNReal.tsum_eq_zero.2 fun α => ENNReal.tsum_eq_zero.2 fun x => ?_)
        unfold conditionalRGOnsiteQuadraticEnvelope
        simp [hn]
      · exact le_rfl
  · rw [tsum_ite_eq, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hcnn]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-! ## The zero-jet kernel of `J_y` -/

/-- A two-letter alternating Kronecker coefficient has absolute value at most one. -/
theorem jetWordDelta_two_norm_le (b a : Fin 2 → JetLeg) : ‖jetWordDelta b a‖ ≤ 1 := by
  unfold jetWordDelta
  erw [Matrix.det_fin_two]
  split_ifs <;> norm_num

/-- The quadratic word with a unit derivative on its white leg has zero coefficient on words of
zero-jet legs: its white leg is not a zero-jet leg. -/
theorem jetWordDelta_quadraticWord_unit_zeroJet (ω a : Fin 2) (α : Fin 2 → Fin 4) :
    jetWordDelta (jetQuadraticWord ω (JetMultiIndex.unit a))
      (fun i => (α i, JetMultiIndex.zero)) = 0 := by
  have hne : ∀ i : Fin 2, ((α i, JetMultiIndex.zero) : JetLeg) ≠
      jetQuadraticWord ω (JetMultiIndex.unit a) 1 := by
    intro i h
    have h2 := congrArg (fun l : JetLeg => l.2.val a) h
    simp [jetQuadraticWord, JetMultiIndex.zero, JetMultiIndex.unit] at h2
  unfold jetWordDelta
  erw [Matrix.det_fin_two]
  simp only [if_neg (hne 0), if_neg (hne 1), mul_zero, zero_mul, sub_zero]

/-- The local quadratic at degree two (`JetKernel.onsite_value`). -/
theorem jetLocalQuadratic_value_two (p : Fin 2 → ℝ × ℝ) (ω : Fin 2) (m : JetMultiIndex) (c : ℂ)
    (a : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) :
    (jetLocalQuadratic p ω m c).value 2 a x =
      if ∀ i j, x i = x j then c * jetWordDelta (jetQuadraticWord ω m) a else 0 := by
  rw [jetLocalQuadratic, JetKernel.onsite_value]

/-- The local quadratic vanishes off degree two. -/
theorem jetLocalQuadratic_value_of_ne (p : Fin 2 → ℝ × ℝ) (ω : Fin 2) (m : JetMultiIndex) (c : ℂ)
    {n : ℕ} (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (jetLocalQuadratic p ω m c).value n a x = 0 := by
  simp [jetLocalQuadratic, JetKernel.onsite, hn]

/-- The zero local quartic vanishes. -/
theorem jetLocalQuartic_zero_value (p : Fin 2 → ℝ × ℝ) {n : ℕ} (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) : (jetLocalQuartic p 0).value n a x = 0 := by
  simp [jetLocalQuartic, JetKernel.onsite]

/-- **The zero-jet kernel of `J_y` is dominated by the on-site envelope of size `2 s |y₀|`**:
its slope part carries a unit derivative on the white leg and vanishes on zero-jet legs
(`jetWordDelta_quadraticWord_unit_zeroJet`), its quartic part is zero, and its constant part is
`s ν_ω` on coincident pairs with `|ν_ω| = |y₀|` (`coefficientRgCompensatingJet`). -/
theorem coefficientRgJetKernelOrdered_compensatingJet_norm_le {p : Fin 2 → ℝ × ℝ} {s : ℝ}
    (hs : 0 ≤ s) (y : PhysicalChartParameter) (n : ℕ) (α : Fin n → Fin 4)
    (x : Fin n → ℤ × ℤ) :
    ‖coefficientRgJetKernelOrdered (JetKernel.localize p s (coefficientRgCompensatingJet y))
        n α x‖ ≤
      ‖conditionalRGOnsiteQuadraticEnvelope (2 * s * ‖y.1‖) n α x‖ := by
  have hv : coefficientRgJetKernelOrdered
      (JetKernel.localize p s (coefficientRgCompensatingJet y)) n α x =
      (∑ w : Fin 2, (jetLocalQuadratic p w JetMultiIndex.zero
          ((s : ℂ) * (coefficientRgCompensatingJet y).nu w)).value n
            (fun i => (α i, JetMultiIndex.zero)) x +
        ∑ wa : Fin 2 × Fin 2, (jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2)
          (Complex.I * (coefficientRgCompensatingJet y).slope wa.1 wa.2)).value n
            (fun i => (α i, JetMultiIndex.zero)) x) +
      (jetLocalQuartic p 0).value n (fun i => (α i, JetMultiIndex.zero)) x := rfl
  rw [hv, jetLocalQuartic_zero_value, add_zero]
  by_cases hn : n = 2
  · subst hn
    simp only [jetLocalQuadratic_value_two, jetWordDelta_quadraticWord_unit_zeroJet, mul_zero,
      ite_self, Finset.sum_const_zero, add_zero]
    unfold conditionalRGOnsiteQuadraticEnvelope
    by_cases hd : ∀ i j : Fin 2, x i = x j
    · simp only [if_pos hd, true_and, Fin.sum_univ_two, Complex.norm_real]
      have hy : ‖(coefficientRgCompensatingJet y).nu 0‖ = ‖y.1‖ ∧
          ‖(coefficientRgCompensatingJet y).nu 1‖ = ‖y.1‖ := by
        simp [coefficientRgCompensatingJet]
      have h0 := jetWordDelta_two_norm_le (jetQuadraticWord 0 JetMultiIndex.zero)
        (fun i => (α i, JetMultiIndex.zero))
      have h1 := jetWordDelta_two_norm_le (jetQuadraticWord 1 JetMultiIndex.zero)
        (fun i => (α i, JetMultiIndex.zero))
      have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs]
      have hy0 : 0 ≤ ‖y.1‖ := norm_nonneg _
      rw [Real.norm_of_nonneg (by positivity)]
      refine le_trans (norm_add_le _ _) ?_
      simp only [norm_mul, hsn, hy.1, hy.2]
      have hsy : 0 ≤ s * ‖y.1‖ := mul_nonneg hs hy0
      nlinarith [mul_le_mul_of_nonneg_left h0 hsy, mul_le_mul_of_nonneg_left h1 hsy]
    · simp only [if_neg hd, Finset.sum_const_zero, norm_zero]
      exact norm_nonneg _
  · simp only [jetLocalQuadratic_value_of_ne _ _ _ _ hn, Finset.sum_const_zero, add_zero,
      norm_zero]
    exact norm_nonneg _

/-- **The endpoint norm of `J_y`**: at scale `s₀`, the zero-jet kernel of
`J_y = JetKernel.localize p s (coefficientRgCompensatingJet y)` has
`𝔈 ≤ 32 ε^{-2} (s/s₀) |y₀|`. The constant depends only on `ε` and the ratio `s/s₀`, not on `β`
or `y`. -/
theorem conditionalRGInfraredEndpointNorm_compensatingJet_le
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) {p : Fin 2 → ℝ × ℝ} {s : ℝ}
    (hs : 0 ≤ s) (y : PhysicalChartParameter) :
    conditionalRGInfraredEndpointNorm ε s₀ κ
        (coefficientRgJetKernelOrdered (JetKernel.localize p s (coefficientRgCompensatingJet y))) ≤
      ENNReal.ofReal (32 * Real.rpow ε.val (-(2 : ℝ)) * (s / s₀.val) * ‖y.1‖) := by
  refine le_trans (conditionalRGInfraredEndpointNorm_mono ε s₀ κ
    (coefficientRgJetKernelOrdered_compensatingJet_norm_le hs y)) ?_
  refine le_trans (conditionalRGInfraredEndpointNorm_onsiteQuadraticEnvelope_le ε s₀ κ
    (by positivity)) (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [div_eq_mul_inv]
  ring

/-! ## The compensated initial interaction `U + J_y` -/

/-- **`𝔈(U + J_y) ≤ 𝔈(U) + 32 ε^{-2} (s/s₀) |y₀|`** at scale `s₀`, for `J_y` localized at
scale `s`. -/
theorem coefficientRgCompensatedInitialInteraction_endpointNorm_le
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) {p : Fin 2 → ℝ × ℝ}
    (U : JetKernel p) {s : ℝ} (hs : 0 ≤ s) (y : PhysicalChartParameter) :
    conditionalRGInfraredEndpointNorm ε s₀ κ
        (coefficientRgJetKernelOrdered (coefficientRgCompensatedInitialInteraction U s y)) ≤
      conditionalRGInfraredEndpointNorm ε s₀ κ (coefficientRgJetKernelOrdered U) +
        ENNReal.ofReal (32 * Real.rpow ε.val (-(2 : ℝ)) * (s / s₀.val) * ‖y.1‖) := by
  refine le_trans (conditionalRGInfraredEndpointNorm_le_add_of_norm_le ε s₀ κ
    (W₁ := coefficientRgJetKernelOrdered U)
    (W₂ := coefficientRgJetKernelOrdered
      (JetKernel.localize p s (coefficientRgCompensatingJet y)))
    fun n α x => norm_add_le _ _) ?_
  exact add_le_add le_rfl (conditionalRGInfraredEndpointNorm_compensatingJet_le ε s₀ κ hs y)

/-- **V4: the source's input bound on `U` alone implies the Lean endpoint budget on `U + J_y`.**
If `𝔈_{s₀}(U) ≤ d` (eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`], at the outer scale `s₀`) and
`|y₀| ≤ M d` (the Brouwer ball `|y| ≤ M d_β` of the matching, the proof of Theorem 5.29 [`thm:matched-bulk-flow`]), then at the
half-chart scale `s₀/2` (where `EndpointBudgetTied` measures the flow's initial interaction)
`𝔈_{s₀/2}(U + J_y) ≤ (2 + 64 ε^{-2} M) d`, with `J_y` localized at `s₀`. The constant depends
only on `ε` and `M`, not on `β` or `y`. -/
theorem coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le
    (ε : ConditionalRGDegreeParameter) (s₀ sh κ : {x : ℝ // 0 < x})
    (hsh : sh.val = s₀.val / 2) {p : Fin 2 → ℝ × ℝ} (U : JetKernel p)
    (y : PhysicalChartParameter) {d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hU : conditionalRGInfraredEndpointNorm ε s₀ κ (coefficientRgJetKernelOrdered U) ≤
      ENNReal.ofReal d)
    (hy : ‖y.1‖ ≤ M * d) :
    conditionalRGInfraredEndpointNorm ε sh κ
        (coefficientRgJetKernelOrdered (coefficientRgCompensatedInitialInteraction U s₀.val y)) ≤
      ENNReal.ofReal ((2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M) * d) := by
  have hle : sh.val ≤ s₀.val := by rw [hsh]; linarith [s₀.2]
  have hratio : s₀.val / sh.val = 2 := by
    rw [hsh]; field_simp [s₀.2.ne']
  have hεn : 0 ≤ Real.rpow ε.val (-(2 : ℝ)) := Real.rpow_nonneg ε.2.1.le _
  have hone : s₀.val / s₀.val = 1 := div_self s₀.2.ne'
  calc conditionalRGInfraredEndpointNorm ε sh κ
        (coefficientRgJetKernelOrdered (coefficientRgCompensatedInitialInteraction U s₀.val y))
      ≤ ENNReal.ofReal (s₀.val / sh.val) * conditionalRGInfraredEndpointNorm ε s₀ κ
        (coefficientRgJetKernelOrdered (coefficientRgCompensatedInitialInteraction U s₀.val y)) :=
        conditionalRGInfraredEndpointNorm_le_of_scale_le ε sh s₀ κ hle _
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal d +
          ENNReal.ofReal (32 * Real.rpow ε.val (-(2 : ℝ)) * M * d)) := by
        rw [hratio]
        refine mul_le_mul_right (le_trans
          (coefficientRgCompensatedInitialInteraction_endpointNorm_le ε s₀ κ U s₀.2.le y)
          (add_le_add hU (ENNReal.ofReal_le_ofReal ?_))) _
        rw [hone, mul_one, mul_assoc _ M d]
        exact mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) hεn)
    _ = ENNReal.ofReal ((2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M) * d) := by
        rw [← ENNReal.ofReal_add hd (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- **V4 at a flow output tied to `U + J_y`**: if the flow's initial interaction is the
compensated slow interaction `U + J_y` at the outer scale `s₀ = D.shell.dStar`
(`InitialFromCompensated`), `𝔈_{s₀}(U) ≤ d` and `|y₀| ≤ M d`, then the endpoint norm that
`EndpointBudgetTied` bounds (half chart `criticalHalfCutoff D`) is at most
`(2 + 64 ε^{-2} M) d`. -/
theorem CoefficientRgMatchedBulkFlowOutput.endpointNorm_halfChart_le_of_compensated
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    (U : JetKernel D.shell.p) (y : PhysicalChartParameter)
    (hO : O.InitialFromCompensated U D.shell.dStar.val y)
    (ε : ConditionalRGDegreeParameter) (κd : {x : ℝ // 0 < x}) {d M : ℝ} (hd : 0 ≤ d)
    (hM : 0 ≤ M)
    (hU : conditionalRGInfraredEndpointNorm ε D.shell.dStar κd
      (coefficientRgJetKernelOrdered U) ≤ ENNReal.ofReal d)
    (hy : ‖y.1‖ ≤ M * d) :
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κd
        (coefficientRgJetKernelOrdered O.initialInteraction) ≤
      ENNReal.ofReal ((2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M) * d) := by
  rw [hO]
  exact coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le ε D.shell.dStar
    (criticalHalfCutoff D).shell.dStar κd rfl U y hd hM hU hy

end TiltedIsing.Impl.RG

/-!
## `coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le` (V4)

```lean
theorem coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le
    (ε : ConditionalRGDegreeParameter) (s₀ sh κ : {x : ℝ // 0 < x})
    (hsh : sh.val = s₀.val / 2) {p : Fin 2 → ℝ × ℝ} (U : JetKernel p)
    (y : PhysicalChartParameter) {d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hU : conditionalRGInfraredEndpointNorm ε s₀ κ (coefficientRgJetKernelOrdered U) ≤
      ENNReal.ofReal d)
    (hy : ‖y.1‖ ≤ M * d) :
    conditionalRGInfraredEndpointNorm ε sh κ
        (coefficientRgJetKernelOrdered (coefficientRgCompensatedInitialInteraction U s₀.val y)) ≤
      ENNReal.ofReal ((2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M) * d)
```

* Source: the hypothesis `𝔈(V₀) ≤ δ` of `thm:critical-flow-fixed-dispersion` (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) at
  `V₀ = U_{β,y} + J_y` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]); the input bound `𝔈_y(U_{β,y}) ≤ d_β`
  (eq. (5.23) [`eq:moving-input-smallness`], Lemma 5.27 [`lem:moving-first-integration`]) at the outer scale `s₀`; the Brouwer ball
  `|y| ≤ M d_β` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]); `J_{y,+}(q) = s₀y₀ + y₁·q` (eq. (5.21) [`eq:physical-dispersion`], eq. (5.24) [`eq:physical-compensating-term`]). The source does not bound `𝔈(J_y)`; this theorem supplies that bound for the Lean
  norm (zero-jet kernel, `coefficientRgJetKernelOrdered`).
* Not a source statement (a proof step of `thm:matched-bulk-flow`); every hypothesis is a
  hypothesis of the step: `hU` is eq. (5.23) [`eq:moving-input-smallness`], `hy` is the fixed-point ball.
* Constants: `2 + 64 ε^{-2} M`, depending only on the fixed `ε` and `M` (chosen before `β`,
  the proof of Theorem 5.29 [`thm:matched-bulk-flow`]); in `MatchedBulkFlowStatement` it is absorbed in the constant `Cd` of `d_β`.
* Ingredients (all compiled): subadditivity/domination `conditionalRGInfraredEndpointNorm_le_add_of_norm_le`;
  scale comparison `conditionalRGInfraredEndpointNorm_le_of_scale_le` (`𝔈_{s'} ≤ (s/s') 𝔈_s`,
  `s' ≤ s`); `conditionalRGInfraredEndpointNorm_compensatingJet_le` (`𝔈_{s₀}(J_y) ≤
  32 ε^{-2} (s/s₀)|y₀|`).
* Scope: the slope `y₁` of `J_y` is invisible to the zero-jet kernel, so only `|y₀|` enters. This
  matches the Lean norm `EndpointBudgetTied` uses.
-/

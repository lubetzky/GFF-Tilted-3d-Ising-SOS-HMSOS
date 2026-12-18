-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedWitnessCount

/-!
# A vanishing rooted rate for the marked family

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] uses an exponential rooted count, without
the polynomial prefactor in periodic class-union enumeration. Here that
prefactor is paid using the source minimum size Bβ. No coefficient
estimate or noncontractibility restriction is involved.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Filter Topology
noncomputable section

/-- The rounded square-root budget is identical in the history and
witness APIs (eq. (3.7) [`eq:history-scales`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem markedHistoryBudget_eq (β : ℝ) : Sos.historyBudget β = witnessBudget β := by
  unfold Sos.historyBudget witnessBudget witnessPowerScale
  rw [Real.sqrt_eq_rpow]

/-- The marked entropy rate after paying the periodic enumeration
prefactor at the minimum source size, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The separate
torus term is C/λ and is not included in this β-only function. -/
def markedWitnessEntropyRate (C K β : ℝ) : ℝ :=
  Real.log (Sos.historyBudget β) / Sos.historyBudget β + C *
    (1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / Sos.historyRadius β +
      K * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β) *
        witnessEncodingScale β ^ 2 +
      sixUnionEntropy (K * Sos.historyRadius β ^ 2 / Sos.historyLength β))

/-- Every term of the β-only rate vanishes, including the enlarged
remainder and the enumeration prefactor. -/
theorem markedWitnessEntropyRate_tendsto (C K : ℝ) :
    Tendsto (markedWitnessEntropyRate C K) atTop (𝓝 0) := by
  have hB : Tendsto Sos.historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Tendsto (fun β => Real.log (Sos.historyBudget β) / Sos.historyBudget β)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hB
  have hκ : Tendsto (fun β => K * Sos.historyRadius β ^ 2 / Sos.historyLength β)
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using (entropyRate_vanishing 0).2.const_mul K
  have hE := continuous_sixUnionEntropy.continuousAt.tendsto.comp hκ
  have hsum := (markedRemainder_entropy_vanishing K).add hE
  simp only [Function.comp_def, sixUnionEntropy_zero, add_zero] at hsum
  unfold markedWitnessEntropyRate
  simpa only [mul_zero, add_zero] using hlog.add (hsum.const_mul C)

/-- Paying a prefactor by the logarithm of the minimum size, as in the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. This holds without an integrality restriction on B. -/
theorem markedWitness_absorb_prefactor (p B m E : ℝ)
    (hp : 0 ≤ p) (hpB : p ≤ B) (hB : 1 ≤ B) (hm : B ≤ m) :
    p * Real.exp (E * m) ≤ Real.exp ((Real.log B / B + E) * m) := by
  have hBp : 0 < B := by linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hfactor : 1 ≤ m / B := (one_le_div hBp).mpr hm
  have hpaid : Real.log B ≤ Real.log B / B * m := by
    have hh := mul_le_mul_of_nonneg_left hfactor hlog
    simpa only [mul_one, one_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
  calc
    p * Real.exp (E * m) ≤ B * Real.exp (E * m) :=
      mul_le_mul_of_nonneg_right hpB (Real.exp_nonneg _)
    _ = Real.exp (Real.log B + E * m) := by rw [Real.exp_add, Real.exp_log hBp]
    _ ≤ Real.exp ((Real.log B / B + E) * m) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- The actual duplicate-free marked family has a vanishing rooted
entropy rate, with only the source torus term C/λ remaining. This
discharges the witness-count ingredient in the proof of Lemma 4.12 [`lem:marked-union-envelopes`];
it assumes neither a count nor a selected encoding for the patterns. -/
theorem rootedMarkedWitnesses_entropy :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ K : ℝ, 0 ≤ K →
      Tendsto (markedWitnessEntropyRate C K) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
        Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        Sos.historyBudget β ≤ (s : ℝ) →
        Finite (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root) ∧
        (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root) : ℝ) ≤
          Real.exp ((markedWitnessEntropyRate C K β +
            C / flatTorusSystole n Θ₁ Θ₂) * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, C_l, hCl, hcount⟩ := rootedMarkedWitnesses_count
  have hCp : 0 < C := by linarith
  refine ⟨C, c, hC, hc, ?_⟩
  intro K hK
  refine ⟨markedWitnessEntropyRate_tendsto C K, ?_⟩
  have hκ : Tendsto (fun β => K * Sos.historyRadius β ^ 2 / Sos.historyLength β)
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using (entropyRate_vanishing 0).2.const_mul K
  have hB : Tendsto Sos.historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [witnessScales_eventually hCp hc hCp,
    (markedRemainder_entropy_vanishing K).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hκ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hB.eventually (eventually_ge_atTop 1), eventually_ge_atTop (0 : ℝ)]
    with β hsc hsum hκone hB hβ
  intro n Θ₁ Θ₂ s root hsys hsize
  have hl : 2 ≤ witnessEncodingScale β := hsc.2.1
  have hR : 2 ≤ Sos.historyRadius β := hsc.1
  have hlR : witnessEncodingScale β ≤ Sos.historyRadius β / C :=
    (le_div_iff₀ hCp).mpr (by
      simpa only [Sos.historyRadius, witnessRadius, witnessPowerScale, mul_comm] using hsc.2.2.2.2.1)
  have hδ : K * (Sos.historyThinThreshold β +
      Sos.historyLength β / Sos.historyBudget β) * witnessEncodingScale β ^ 2 ≤ 1 := by
    have hi : 0 ≤ 1 / witnessEncodingScale β ^ 2 := by positivity
    have hj : 0 ≤ witnessEncodingScale β / Sos.historyRadius β := by positivity
    linarith
  have hκzero : 0 ≤ K * Sos.historyRadius β ^ 2 / Sos.historyLength β := by
    unfold Sos.historyLength
    positivity
  obtain ⟨hf, hb⟩ := hcount K β n Θ₁ Θ₂ (witnessEncodingScale β) s root
    hl hlR hsys hδ hκzero hκone
  refine ⟨hf, ?_⟩
  have hlsq : witnessEncodingScale β ^ 2 ≤ Sos.historyRadius β := by
    have hs := Nat.floor_le (Real.sqrt_nonneg (witnessRadius β))
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ witnessRadius β)
    have hln : 0 ≤ witnessEncodingScale β := by unfold witnessEncodingScale; positivity
    change witnessEncodingScale β ≤ Real.sqrt (witnessRadius β) at hs
    change witnessEncodingScale β ^ 2 ≤ witnessRadius β
    nlinarith
  have hLp : 0 ≤ witnessLength β := by unfold witnessLength witnessPowerScale; positivity
  have hLB : witnessLength β ≤ Sos.historyBudget β := by
    rw [markedHistoryBudget_eq]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hC hLp).trans hsc.2.2.2.1
  have hpoly : C * witnessEncodingScale β ^ 2 ≤ Sos.historyBudget β := by
    have h₁ : C * witnessEncodingScale β ^ 2 ≤ C * witnessRadius β ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hCp.le
      change witnessEncodingScale β ^ 2 ≤ witnessRadius β at hlsq
      change 2 ≤ witnessRadius β at hR
      nlinarith
    exact (h₁.trans hsc.2.2.1).trans hLB
  have hp : 0 ≤ C_l (witnessEncodingScale β) := by linarith [(hCl _ hl).1]
  have hpB := (hCl _ hl).2.trans hpoly
  apply hb.trans
  apply (markedWitness_absorb_prefactor _ _ (s : ℝ) _ hp hpB hB hsize).trans_eq
  congr 1
  unfold markedWitnessEntropyRate
  simp only [one_div, inv_pow, div_eq_mul_inv]
  ring

/-- A nonnegative rate uniform over all sufficiently large tori.
The source size condition R ≤ cλ absorbs C/λ into Cc/R. -/
def markedWitnessUniformRate (C c K β : ℝ) : ℝ :=
  |markedWitnessEntropyRate C K β + C * c / Sos.historyRadius β|

/-- The uniform marked rate vanishes at the history scales. -/
theorem markedWitnessUniformRate_tendsto (C c K : ℝ) :
    Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0) := by
  have hR : Tendsto Sos.historyRadius atTop atTop := by
    unfold Sos.historyRadius
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 100)
  have hi := (tendsto_inv_atTop_zero.comp hR).const_mul (C * c)
  have hh := (markedWitnessEntropyRate_tendsto C K).add hi
  simp only [mul_zero, add_zero] at hh
  unfold markedWitnessUniformRate
  simpa only [Function.comp_def, div_eq_mul_inv, abs_zero] using hh.abs

/-- Rooted witnesses are bounded by one β-only, nonnegative vanishing
rate, uniformly over the sufficiently large tori of the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem rootedMarkedWitnesses_uniformEntropy :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ K : ℝ, 0 ≤ K →
      Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
        Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        Sos.historyBudget β ≤ (s : ℝ) →
        Finite (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root) ∧
        (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root) : ℝ) ≤
          Real.exp (markedWitnessUniformRate C c K β * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := rootedMarkedWitnesses_entropy
  refine ⟨C, c, hC, hc, ?_⟩
  intro K hK
  refine ⟨markedWitnessUniformRate_tendsto C c K, ?_⟩
  have hR : Tendsto Sos.historyRadius atTop atTop := by
    unfold Sos.historyRadius
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 100)
  filter_upwards [(hb K hK).2, hR.eventually (eventually_gt_atTop 0)] with β hb hR
  intro n Θ₁ Θ₂ s root hsys hsize
  obtain ⟨hf, hcount⟩ := hb n Θ₁ Θ₂ s root hsys hsize
  refine ⟨hf, hcount.trans (Real.exp_le_exp.mpr ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have htorus : C / flatTorusSystole n Θ₁ Θ₂ ≤ C * c / Sos.historyRadius β := by
    rw [div_le_div_iff₀ (flatTorusSystole_pos n Θ₁ Θ₂) hR]
    have hh := mul_le_mul_of_nonneg_left hsys (by linarith : 0 ≤ C)
    nlinarith
  unfold markedWitnessUniformRate
  apply le_trans _ (le_abs_self (markedWitnessEntropyRate C K β + C * c / Sos.historyRadius β))
  linarith

end
end TiltedIsing.Impl.RG

/-!
## `rootedMarkedWitnesses_uniformEntropy`

```lean
theorem rootedMarkedWitnesses_uniformEntropy:
 ∃ C c: ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ K: ℝ, 0 ≤ K →
 Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s: ℕ+)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
 Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
 Sos.historyBudget β ≤ (s: ℝ) →
 Finite (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root) ∧
 (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root): ℝ) ≤
 Real.exp (markedWitnessUniformRate C c K β * (s: ℝ))
```

* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: actual duplicate-free patterns are counted by rootedMarkedWitnesses, not presentations or decompositions.
* Absolute enumeration constants: ∃ C c precedes K, β, periods, sizes and roots.
* Fixed enlarged family constant: K ≥ 0, before the β limit.
* Vanishing rate: Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0).
* Nonnegative rate: the rate is defined as an absolute value.
* All sufficiently large β: ∀ᶠ β in atTop.
* All allowed tori, positive sizes and roots: n Θ₁ Θ₂, s and root.
* Source sufficiently-large-torus condition: Rβ ≤ cλ. It absorbs the separate C/λ entropy term into Cc/Rβ.
* Source witness minimum size: Bβ ≤ s.
* Finiteness and rooted exponential count: the two conclusion conjuncts.
* This discharges the witness-count ingredient; it does not assert coefficient bounds or count the merged fat supports.
-/

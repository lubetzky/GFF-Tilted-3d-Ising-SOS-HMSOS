-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
public import TiltedIsing.Impl.RG.CriticalFlowCausalNormalizationComparison
import TiltedIsing.Impl.RG.CriticalFlowCausalPrefix
import Mathlib.Tactic

/-! # Uniform reference normalization from admissible prefixes -/

public section

namespace TiltedIsing.Impl.RG

/-- A uniform bound for every sampled reference normalization ratio.
The constants are fixed before the adapted chart, prescribed quartic and
terminal scale. The smallness parameter is the size of the given quartic
history (§5.4.1 [`sec:infrared-scales`] and the last bound at Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCanonicalReferenceRatios_of_shellControl
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (δ κ c₁ cΓ m : ℝ)
    (hδ : 0 < δ) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hm : 0 < m)
    (hden : ∀ i, m ≤ ‖linearDispersion (D i).shell 0 (jetMomentumBasis 0)‖)
    (hshell : ∀ i (z : ℕ → ℝ) k, z 0 = 0 → |z k| ≤ δ →
      Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing (D i) z k) κ
        (infraredScale (D i).shell k) c₁ cΓ)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ i (l : CriticalQuarticHistory) (d : ℝ),
      0 ≤ d → d ≤ r → (∀ k, |l k| ≤ d) →
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D i) l)
      (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * d ^ 2 := by
  obtain ⟨r₀, K, hr₀, hK, hprefix⟩ :=
    coefficientRgCanonicalReferencePrefix_scalar_le_of_shellControl κ c₁ cΓ hκ hc₁ hcΓ
  let C := K / m
  have hC : 0 < C := div_pos hK hm
  let a : ℝ := min δ (1 / 96)
  have ha : 0 < a := lt_min hδ (by norm_num)
  let r := min r₀ (Real.sqrt (a / C))
  have hr : 0 < r := lt_min hr₀ (Real.sqrt_pos.mpr (div_pos ha hC))
  refine ⟨r, C, hr, hC, ?_⟩
  intro i l d hd hdr hl R
  have hCd : C * d ^ 2 ≤ a := by
    have hs := pow_le_pow_left₀ hd (hdr.trans (min_le_right r₀ _)) 2
    rw [Real.sq_sqrt (div_nonneg ha.le hC.le)] at hs
    simpa only [mul_comm (d ^ 2) C] using (le_div_iff₀ hC).mp hs
  have hδd : C * d ^ 2 ≤ δ := hCd.trans (min_le_left _ _)
  have h96 : C * d ^ 2 ≤ 1 / 96 := hCd.trans (min_le_right _ _)
  have hb : C * d ^ 2 < 1 := h96.trans_lt (by norm_num)
  apply criticalCanonicalNormalization_ratio_of_prefix_bound (D i) l (by positivity) hb
  dsimp only
  intro j hz
  have h := hprefix (D i) l R.z j d hd (hdr.trans (min_le_left _ _))
    (fun k _ => hl k) (fun k hk => (hz k hk).trans h96)
    (fun k hk => hshell i R.z k R.z_zero ((hz k hk).trans hδd))
  have hd₀ := hden i
  apply h.trans
  rw [show C * d ^ 2 = K * d ^ 2 / m by dsimp [C]; ring]
  exact div_le_div_of_nonneg_left (by positivity) hm hd₀

/-- The remaining input for the reference scalar at positive
prefixes. Both sides use the actual causal history through the tested
prefix. The scalar is read before the next field rescaling. -/
@[expose] noncomputable def CoefficientRgReferencePositivePrefixReadoutsAt
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) (b : ℝ) : Prop :=
  let Dh := criticalHalfCutoff D
  let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
  let R := sourceCriticalNormalization Dh ref l
  ∀ j > 0, (∀ k ≤ j, |R.z k| ≤ b) →
    criticalReferenceScalarReadout Dh j (criticalReferenceUnrescaled Dh ref l R.z j) =
      criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D l R.z j)

/-- A uniform bound for the causal reference normalization, conditional
on the scalar readout identity through the positive admissible prefixes.
At the first integration the raw and sampled expressions agree exactly. -/
theorem coefficientRgCausalReferenceRatios_of_positivePrefixReadouts
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) {b : ℝ}
    (hcanonical : let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
      (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ b)
    (hcompare : CoefficientRgReferencePositivePrefixReadoutsAt D l b) :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization Dh ref l
    (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ b := by
  refine sourceCriticalNormalization_ratio_of_canonical_and_prefix_readouts D l ?_ hcanonical
  dsimp only
  intro j hj
  cases j with
  | zero => rw [criticalReferenceUnrescaled_zero_eq_canonical]; rfl
  | succ k => exact hcompare (k + 1) (Nat.zero_lt_succ k) hj

end TiltedIsing.Impl.RG

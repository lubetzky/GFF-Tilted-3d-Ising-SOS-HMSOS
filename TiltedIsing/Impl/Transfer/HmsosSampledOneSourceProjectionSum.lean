-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import Mathlib.Tactic

/-! # Summing signed low-field representatives in the centered chart -/

public section

namespace TiltedIsing.Impl.RG

/-- A normally summed family of weighted source states has a signed
coefficient representative whose low-test pairing is the sum of the
pairings of the original representatives. The conclusion includes the
absolute joint position and column-index sum. The zero-weight contact
is handled by its vanishing centered test (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawOutgoingLowTest_of_summedColumns
    {A : Type*} {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (K : A → SourceRGRawKernel) (col : A → SourceRGRawSourceSpace)
    (hK : ∀ a i, col a i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      K a (2 * i.1 + 2) i.2.1 i.2.2)
    (v : SourceRGRawSourceSpace) (hcol : Summable fun a => ‖col a‖) (hv : HasSum col v) :
    let U : SourceRGRawKernel := fun n α x => ∑' a, K a n α x
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) ∧
    ∀ (k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)) (α : Fin (2 * k + 2) → JetLeg),
      let ψ := sourceRGRawOutgoingLowTest φ α
      Summable (fun z : (Fin (2 * k + 2) → ℤ × ℤ) × A => ‖K z.2 (2 * k + 2) α z.1 * ψ z.1‖) ∧
      (∑' x, U (2 * k + 2) α x * ψ x) = ∑' a, ∑' x, K a (2 * k + 2) α x * ψ x := by
  intro U
  refine ⟨fun i => ?_, ?_⟩
  · have h := hv.mapL (lp.evalCLM ℂ (fun _ : SourceRGRawSourceIndex => ℂ) 1 i)
    change HasSum (fun a => col a i) (v i) at h
    rw [← h.tsum_eq]
    simp_rw [hK]
    exact tsum_mul_left
  · intro k R φ α ψ
    let T (i : SourceRGRawSourceIndex) (a : A) := K a (2 * i.1 + 2) i.2.1 i.2.2
    let W := sourceRGRawAnchoredRemainderWeight 0 κ ρ s
    have hW (i : SourceRGRawSourceIndex) : 0 ≤ W i := by
      unfold W sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
        sourceRGRawSourceWeight jetPositionWeight
      split <;> positivity
    have hsum (a : A) : (∑' i, ‖col a i‖) = ‖col a‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
      simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    have hProd : Summable (fun z : A × SourceRGRawSourceIndex => ‖col z.1 z.2‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun a => by simpa using (col a).2.summable, hcol.congr fun a => (hsum a).symm⟩
    have hMass : Summable (fun z : SourceRGRawSourceIndex × A => W z.1 * ‖T z.1 z.2‖) :=
      hProd.prod_symm.congr fun z => by
        change ‖col z.2 z.1‖ = W z.1 * ‖T z.1 z.2‖
        rw [hK z.2 z.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW z.1)]
    have hs' : (2 * s) / 2 = s := by ring
    exact sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ hρ
      (show 0 < 2 * s by positivity) T (by rwa [hs']) k φ α

end TiltedIsing.Impl.RG

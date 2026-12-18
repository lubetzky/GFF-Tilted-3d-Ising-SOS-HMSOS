-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopHigherScalarUniform
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import Mathlib.Tactic

/-! # Joint mass of the higher-source native UV scalar coefficients -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- On a compact width set a single pair of radii pays for the coupling
and source orders of the unsmoothed finite-cutoff scalar measures of
source degree at least three and their signed cutoff differences. -/
theorem packet9UVNativeHigherScalar_jointMass_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ > 0, ∃ b > 0, ∃ γ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ),
        (∑' q : ℕ, ENNReal.ofReal b ^ (q + 3) *
          referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ)
            (fun r χ α => nativeUVC3TopCoefficient L w hL (hpos hw) top 0 M r χ α
              (.inr (0 : Fin (q + 3))))) ≤ C ∧
        ∀ (top' : NativeUVC3TopDilation) (M' : ℕ), M ≤ M' →
          (∑' q : ℕ, ENNReal.ofReal b ^ (q + 3) *
            referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) (fun r χ α =>
              let j := (Sum.inr (0 : Fin (q + 3)) : Fin 0 ⊕ Fin (q + 3))
              nativeUVC3TopCoefficient L w hL (hpos hw) top' 0 M' r χ α j -
                nativeUVC3TopCoefficient L w hL (hpos hw) top 0 M r χ α j)) ≤
            C * (3 / 4 : ℝ≥0∞) ^ M := by
  obtain ⟨κ, hκ, b, hb, γ, hγ, A, hA, hCut⟩ :=
    nativeUVC3TopHigherScalar_cutoff_on_compact K hK hpos ε hε hsmall
  obtain ⟨_, _, _, _, _, _, hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  refine ⟨κ, hκ, b / 2, half_pos hb, γ, hγ, 2 * A, ENNReal.mul_ne_top (by finiteness) hA, ?_⟩
  intro w hw L _ hL hSide top M
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have hV : Continuous (nativeUVTorusPotential L w hL (hpos hw)) :=
    (hPotential w hw L hL hSide).continuous
  have hAbsolute (q : ℕ) (hq : 3 ≤ q) (j : Fin q) :
      referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) (fun r χ α =>
        nativeUVC3TopCoefficient L w hL (hpos hw) top 0 M r χ α (.inr j)) ≤
        ENNReal.ofReal (b⁻¹ ^ q) * A := by
    have hEmpty (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :
        nativeUVC3TopCoefficient L w hL (hpos hw) unit 0 0 r χ α (.inr j) = 0 :=
      nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
        (by omega) L w hL (hpos hw) hV 0 χ α (.inr j)
    simpa only [hEmpty, sub_zero, Nat.sub_zero, pow_zero, mul_one] using
      hCut w hw L hL hSide unit top 0 0 M le_rfl (Nat.zero_le M) q hq j
  have hHalf : ENNReal.ofReal (b / 2) * ENNReal.ofReal b⁻¹ = 1 / 2 := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show b / 2 * b⁻¹ = (1 / 2 : ℝ) by field_simp [hb.ne'],
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hSum (mass : ℕ → ℝ≥0∞) (B : ℝ≥0∞)
      (hBound : ∀ q, mass q ≤ ENNReal.ofReal (b⁻¹ ^ (q + 3)) * B) :
      (∑' q, ENNReal.ofReal (b / 2) ^ (q + 3) * mass q) ≤ 2 * B := by
    calc
      _ ≤ ∑' q : ℕ, (1 / 2 : ℝ≥0∞) ^ q * B := by
        apply ENNReal.tsum_le_tsum
        intro q
        calc
          _ ≤ ENNReal.ofReal (b / 2) ^ (q + 3) * (ENNReal.ofReal (b⁻¹ ^ (q + 3)) * B) :=
            mul_le_mul' le_rfl (hBound q)
          _ = (1 / 2 : ℝ≥0∞) ^ (q + 3) * B := by
            rw [ENNReal.ofReal_pow (by positivity), ← mul_assoc, ← mul_pow, hHalf]
          _ ≤ _ := mul_le_mul' (pow_le_pow_right_of_le_one' (by norm_num) (by omega)) le_rfl
      _ = 2 * B := by
        rw [ENNReal.tsum_mul_right, one_div, ENNReal.tsum_geometric_two]
  refine ⟨hSum _ A (fun q => hAbsolute (q + 3) (by omega) 0), ?_⟩
  intro top' M' hM
  rw [mul_assoc]
  apply hSum
  intro q
  simpa only [Nat.sub_zero, mul_assoc] using
    hCut w hw L hL hSide top top' 0 M M' (Nat.zero_le M) hM (q + 3) (by omega) 0

end TiltedIsing.Impl.RG.Weak51

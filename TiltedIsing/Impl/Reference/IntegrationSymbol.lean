-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowMajorant
public import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
public import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelOneStepNormTransport
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Tactic

/-! # The symbol of one canonical integration step

Step (b4-datum), lattice side, piece 1.  The Fourier symbol of the actual integration
`G.integration h V` is the sum of the symbols of its pieces: the input `V`, the contracted
one-input data and the higher-input data with the weights `1 / (r + 2)!`.  The sums are pushed
through `JetKernel.tsum` under the finiteness of the pre-trimming norms of the normalized pieces,
which the one-step estimate `JetKernel.OneStepNormEstimate` supplies for the data
(`branchingDatumSeries_bound_of_oneStepNormEstimate`).  The finiteness of the normalized input is
transported from the finiteness of `V.normAt` (`normalize_pretrimNorm_le`). -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The pre-trimming norm is monotone in the degree weight `ρ`. -/
theorem JetKernel.pretrimNorm_mono_rho {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (h : ρ' ≤ ρ) :
    K.pretrimNorm κ ρ' s ≤ K.pretrimNorm κ ρ s := by
  unfold JetKernel.pretrimNorm
  refine ENNReal.tsum_le_tsum fun n => ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ' h _)
    (Real.rpow_nonneg (by positivity) _)

/-- Normalization by `ζ` costs a bounded loss in the degree weight: the normalized kernel has
pre-trimming norm at the weight `ρ / max 1 ‖ζ⁻¹‖` at most that of the kernel at the weight `ρ`. -/
theorem JetKernel.normalize_pretrimNorm_le {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (ζ : ℂ)
    (κ : ℝ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    (K.normalize ζ).pretrimNorm κ (ρ / max 1 ‖ζ⁻¹‖) s ≤ K.pretrimNorm κ ρ s := by
  unfold JetKernel.pretrimNorm
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [JetKernel.normalize_pretrimDegreeNorm, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : (1 : ℝ) ≤ max 1 ‖ζ⁻¹‖ := le_max_left _ _
  have hb0 : (0 : ℝ) < max 1 ‖ζ⁻¹‖ := lt_of_lt_of_le one_pos hb
  have hw : 0 ≤ (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) := Real.rpow_nonneg (by positivity) _
  have hk : ‖ζ⁻¹ ^ ((n + 2) / 2)‖ ≤ (max 1 ‖ζ⁻¹‖) ^ (n + 2) := by
    rw [norm_pow]
    calc ‖ζ⁻¹‖ ^ ((n + 2) / 2) ≤ (max 1 ‖ζ⁻¹‖) ^ ((n + 2) / 2) :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ (max 1 ‖ζ⁻¹‖) ^ (n + 2) := pow_le_pow_right₀ hb (Nat.div_le_self _ _)
  calc (ρ / max 1 ‖ζ⁻¹‖) ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ ((n + 2) / 2)‖
      = ((ρ / max 1 ‖ζ⁻¹‖) ^ (n + 2) * ‖ζ⁻¹ ^ ((n + 2) / 2)‖) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) := by
        ring
    _ ≤ ((ρ / max 1 ‖ζ⁻¹‖) ^ (n + 2) * (max 1 ‖ζ⁻¹‖) ^ (n + 2)) *
          (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) hw
    _ = ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) := by
        rw [← mul_pow, div_mul_cancel₀ _ hb0.ne']

/-- The symbol of a signed series of kernels is the sum of the symbols when the pre-trimming norms
of the normalized kernels have a finite sum.  The normalization is a nonzero scalar on each
symbol (`JetKernel.symbol_normalize`). -/
theorem JetKernel.symbol_tsum_of_normalize_pretrimNorm_lt_top {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) {ζ : ℂ} (hζ : ζ ≠ 0) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hK : (∑' i, ((K i).normalize ζ).pretrimNorm κ ρ s) < ⊤) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (JetKernel.tsum K).symbol (n + 1) α q = ∑' i, (K i).symbol (n + 1) α q := by
  have hK' : (∑' i, ((K i).normalize ζ).normAt (Real.sqrt 2 * κ) ρ (s / 2)) < ⊤ := by
    simpa only [JetKernel.pretrimNorm_eq_normAt_sqrt_two] using hK
  have h := JetKernel.symbol_tsum_of_sum_normAt_lt_top (fun i => (K i).normalize ζ)
    (by positivity) hρ (half_pos hs) hK' n α q
  rw [← JetKernel.normalize_tsum, JetKernel.symbol_normalize] at h
  simp only [JetKernel.symbol_normalize, tsum_mul_left] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hζ)) h

section Integration

variable {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ) {κ ρ s c₁ cΓ Cs ε : ℝ} {ζ : ℂ}

/-- The contracted one-input part has the sum of the symbols of its data, under the one-step norm
estimate and the finite norm of the input. -/
theorem JetKernelIntegration.symbol_selfPart_of_oneStepNormEstimate
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε) (hζ0 : ζ ≠ 0)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (V : JetKernel p) (hV : V.normAt κ ρ s < ⊤)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (G.selfPart h V).symbol (n + 1) α q = ∑' a, (G.self h a V).symbol (n + 1) α q := by
  refine JetKernel.symbol_tsum_of_normalize_pretrimNorm_lt_top (fun a => G.self h a V) hζ0 hκ hρ hs
    ?_ n α q
  exact lt_of_le_of_lt ((hA hζ hreserve).2 V)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV)

/-- The double sum of the pre-trimming norms of the normalized higher-input data is finite. -/
theorem JetKernelIntegration.branchingData_normSum_lt_top
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' r : ℕ, ∑' a : G.branchingDatum h (r + 2),
      (((G.branching h (r + 2) a (fun _ => V)).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) < ⊤ :=
  lt_of_le_of_lt (G.branchingDatumSeries_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve V x hx hV hlam hsmall) ENNReal.ofReal_lt_top

/-- The higher-input part has the sum over the input count and the data of the symbols of its
weighted data. -/
theorem JetKernelIntegration.symbol_branchingPart_of_oneStepNormEstimate
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε) (hζ0 : ζ ≠ 0)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (G.branchingPart h V).symbol (n + 1) α q =
      ∑' r : ℕ, ∑' a : G.branchingDatum h (r + 2),
        ((G.branching h (r + 2) a (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)).symbol
          (n + 1) α q := by
  have hfin := G.branchingData_normSum_lt_top h hA hζ hreserve V x hx hV hlam hsmall
  have hinner : ∀ r : ℕ, (∑' a : G.branchingDatum h (r + 2),
      (((G.branching h (r + 2) a (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize
        ζ).pretrimNorm κ ρ s) < ⊤ := fun r =>
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun r : ℕ => ∑' a : G.branchingDatum h (r + 2),
      (((G.branching h (r + 2) a (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize
        ζ).pretrimNorm κ ρ s) r) hfin
  unfold JetKernelIntegration.branchingPart
  rw [JetKernel.symbol_tsum_of_normalize_pretrimNorm_lt_top _ hζ0 hκ hρ hs ?_ n α q]
  · exact tsum_congr fun r => JetKernel.symbol_tsum_of_normalize_pretrimNorm_lt_top _ hζ0 hκ hρ hs
      (hinner r) n α q
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun r => ?_) hfin
    rw [JetKernel.normalize_tsum]
    exact JetKernel.tsum_pretrimNorm_le _ κ ρ s

/-- The symbol of one integration is the sum of the symbols of the input, the contracted one-input
part and the higher-input part, under the one-step norm estimate and the finite norm of the input
(the normalization `ζ` is a nonzero scalar on each symbol). -/
theorem JetKernelIntegration.symbol_integration_of_oneStepNormEstimate
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε) (hζ0 : ζ ≠ 0)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (G.integration h V).symbol (n + 1) α q = V.symbol (n + 1) α q +
      (G.selfPart h V).symbol (n + 1) α q + (G.branchingPart h V).symbol (n + 1) α q := by
  have hV' : V.normAt κ ρ s < ⊤ := lt_of_le_of_lt hV ENNReal.ofReal_lt_top
  have hb : (1 : ℝ) ≤ max 1 ‖ζ⁻¹‖ := le_max_left _ _
  have hρ' : 0 < ρ / max 1 ‖ζ⁻¹‖ := div_pos hρ (lt_of_lt_of_le one_pos hb)
  have hρ'le : ρ / max 1 ‖ζ⁻¹‖ ≤ ρ := div_le_self hρ.le hb
  have hVn : (V.normalize ζ).pretrimNorm κ (ρ / max 1 ‖ζ⁻¹‖) s < ⊤ :=
    lt_of_le_of_lt (V.normalize_pretrimNorm_le ζ κ hρ.le hs.le)
      (lt_of_le_of_lt (JetKernel.pretrimNorm_le_twice_normAt V κ ρ s hρ hs)
        (ENNReal.mul_lt_top (by norm_num) hV'))
  have hSn : ((G.selfPart h V).normalize ζ).pretrimNorm κ (ρ / max 1 ‖ζ⁻¹‖) s < ⊤ :=
    lt_of_le_of_lt (((G.selfPart h V).normalize ζ).pretrimNorm_mono_rho κ hs.le hρ'.le hρ'le)
      (lt_of_le_of_lt (G.selfPart_pretrimNorm_le_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
        hA hζ hreserve V) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV'))
  have hBn : ((G.branchingPart h V).normalize ζ).pretrimNorm κ (ρ / max 1 ‖ζ⁻¹‖) s < ⊤ :=
    lt_of_le_of_lt (((G.branchingPart h V).normalize ζ).pretrimNorm_mono_rho κ hs.le hρ'.le hρ'le)
      (lt_of_le_of_lt (G.branchingPart_quadratic_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
        hA hζ hreserve V x hx hV hlam hsmall) ENNReal.ofReal_lt_top)
  have hVSn : ((V.normalize ζ).add ((G.selfPart h V).normalize ζ)).pretrimNorm κ
      (ρ / max 1 ‖ζ⁻¹‖) s < ⊤ :=
    lt_of_le_of_lt (JetKernel.add_pretrimNorm_le _ _ κ _ s hs.le) (ENNReal.add_lt_top.mpr ⟨hVn, hSn⟩)
  have hκ1 : 0 ≤ Real.sqrt 2 * κ := by positivity
  have hs1 : 0 < s / 2 := half_pos hs
  have hfin (K : JetKernel p) (hK : K.pretrimNorm κ (ρ / max 1 ‖ζ⁻¹‖) s < ⊤) :
      K.FiniteAt (Real.sqrt 2 * κ) (ρ / max 1 ‖ζ⁻¹‖) (s / 2) := by
    unfold JetKernel.FiniteAt
    rwa [← JetKernel.pretrimNorm_eq_normAt_sqrt_two]
  have hsum : (((V.add (G.selfPart h V)).add (G.branchingPart h V)).normalize ζ).symbol (n + 1) α q =
      (V.normalize ζ).symbol (n + 1) α q + ((G.selfPart h V).normalize ζ).symbol (n + 1) α q +
        ((G.branchingPart h V).normalize ζ).symbol (n + 1) α q := by
    rw [JetKernel.normalize_add, JetKernel.normalize_add,
      JetKernel.FiniteAt.symbol_add (hfin _ hVSn) (hfin _ hBn) hκ1 hρ' hs1 n α q,
      JetKernel.FiniteAt.symbol_add (hfin _ hVn) (hfin _ hSn) hκ1 hρ' hs1 n α q]
  unfold JetKernelIntegration.integration
  simp only [JetKernel.symbol_normalize] at hsum
  have hc : (ζ⁻¹ ^ ((n + 1 + 1) / 2) : ℂ) ≠ 0 := pow_ne_zero _ (inv_ne_zero hζ0)
  refine mul_left_cancel₀ hc ?_
  rw [hsum]
  ring

/-- The symbol of the canonical integration with the pairing data `g` at every scale, from the
primitive shell control `S`: the symbol of the input, the sum of the symbols of the contracted
one-input data, and the higher-input data with the weights `1 / (r + 2)!`. The hypotheses are those
of the one-step norm estimate (`JetKernelTreeShellControl.oneStepEstimate`): the normalization `ζ`
within `1 / 96` of `1`, the reserve `hreserve`, a finite input norm `V.normAt κ ρ s ≤ x` and
`(c₁ / cΓ) x ≤ 1`. -/
theorem symbol_canonicalIntegration_of_shellControl
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (j : ℕ) (ρ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    ((jetKernelCanonicalIntegration (fun _ : ℕ => g)).integration j V).symbol (n + 1) α q =
      V.symbol (n + 1) α q +
        ∑' a : JetKernelOneStepCanonicalSelfIndex,
          (JetKernel.oneStepCanonicalSelf g a V).symbol (n + 1) α q +
        ∑' r : ℕ, ((Nat.factorial (r + 2) : ℂ)⁻¹ *
          ∑' a : JetKernelOneStepColorDatum (r + 2),
            (JetKernel.oneStepColorContraction g (r + 2) a (fun _ => V)).symbol (n + 1) α q) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    have : (1 : ℝ) ≤ 1 / 96 := by simpa using hζ.trans hε
    norm_num at this
  have hA := S.oneStepEstimate ρ ε ζ hρ hε
  have hκ := S.kappa_nonneg
  have hs := S.scale_pos
  set G := jetKernelCanonicalIntegration (fun _ : ℕ => g)
  have h1 := G.symbol_integration_of_oneStepNormEstimate j (Cs := jetKernelOneStepSelfConstant)
    hA hζ hζ0 hreserve hκ hρ hs V x hx hV hlam hsmall n α q
  have h2 := G.symbol_selfPart_of_oneStepNormEstimate j hA hζ hζ0 hreserve hκ hρ hs V
    (lt_of_le_of_lt hV ENNReal.ofReal_lt_top) n α q
  have h3 := G.symbol_branchingPart_of_oneStepNormEstimate j hA hζ hζ0 hreserve hκ hρ hs V x hx hV
    hlam hsmall n α q
  rw [h1, h2, h3]
  congr 1
  refine tsum_congr fun r => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun a => JetKernel.symbol_smul _ _ _ _ _

end Integration

end TiltedIsing.Impl.RG

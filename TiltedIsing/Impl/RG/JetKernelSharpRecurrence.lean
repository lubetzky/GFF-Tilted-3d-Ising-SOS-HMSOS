-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimLocalCongruence
public import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
public import TiltedIsing.Impl.RG.JetKernelSharpScalar
import Mathlib.Tactic

/-!
# Sharp one-step irrelevant-flow bound

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. This assembly helper consumes
the exact interface and the proved inequality. The
canonical realization is in `JetKernelCanonicalFlow`.
The source node is not restated with either ingredient as a hypothesis.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

set_option backward.isDefEq.respectTransparency false in
/-- Sharp assembly from the numerical one-step interface. `i` bounds the
irrelevant input and `x` the full input; self-contractions are charged to
`i` alone. The constant multiplying the carry is exactly `2^(-15/16)`.
All binders are universal; `htrim` is the trimming ingredient, `hA` is
exactly the canonical one-step estimate, and `hi,hV` are input bounds. -/
theorem jetCanonicalIrrelevant_step_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (h : ℕ) (κ ρ c₁ cΓ Cs ε cR i x : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hcR : 0 ≤ cR) (hCs : 0 ≤ Cs)
    (hi0 : 0 ≤ i) (hx0 : 0 ≤ x) (hlam : 0 ≤ c₁ / cΓ)
    (hd : JetSamplingKernel.Valid D (h + 1))
    (hε : ε ≤ 1 / 96) (hζ : ‖H.normalization h - 1‖ ≤ ε)
    (hreserve : (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hA : (jetKernelCanonicalIntegration g).OneStepEstimate h κ ρ
      (infraredScale D h) c₁ cΓ Cs ε (H.normalization h))
    (htrim : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (infraredScale D (h + 1)) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ (infraredScale D h))
    (hi : ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h).normAt κ ρ
      (infraredScale D h) ≤ ENNReal.ofReal i)
    (hV : ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
      (infraredScale D h) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ (h + 1)).normAt κ ρ
      (infraredScale D (h + 1)) ≤
    ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2) * i + 2 * cR * (c₁ / cΓ) * x ^ 2) := by
  let G := jetKernelCanonicalIntegration g
  let s := infraredScale D h
  let ζ := H.normalization h
  let I := G.irrelevantFlow D H V₀ h
  let L := JetKernel.localize p s (H.localCoefficients h)
  let V := G.flowInput D H V₀ h
  let S := (G.selfPart h V).normalize ζ
  let B := (G.branchingPart h V).normalize ζ
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : infraredScale D (h + 1) = s / 2 := infraredScale_succ D h
  have hI : I.IsIrrelevant := G.irrelevantFlow_isIrrelevant D H V₀ h
  have hcarry := (hI.carry_bound ζ (hζ.trans hε) κ ρ s hκ.le hρ.le hs).trans
    (mul_le_mul_right hi _)
  have hIf : (I.normalize ζ).FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt hcarry (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hS := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve V
  have hSf : S.FiniteAt κ ρ (s / 2) := by
    apply JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
    exact lt_of_le_of_lt (hS.trans (mul_le_mul_right hV _))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hB := G.branchingPart_quadratic_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve V x hx0 hV hlam hsmall
  have hBf : B.FiniteAt κ ρ (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
      (lt_of_le_of_lt hB ENNReal.ofReal_lt_top)
  have hLf := JetKernel.normalize_localize_finiteAt p s (H.localCoefficients h) ζ κ ρ (s / 2)
  have hadd {K J : JetKernel p} (hK : K.FiniteAt κ ρ (s / 2))
      (hJ : J.FiniteAt κ ρ (s / 2)) : (K.add J).FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt (K.add_normAt_le J κ ρ (s / 2) (by positivity)) (ENNReal.add_lt_top.mpr ⟨hK,hJ⟩)
  have hout : G.irrelevantFlow D H V₀ (h + 1) =
      ((I.normalize ζ).add (S.trim D (h + 1))).add (B.trim D (h + 1)) := by
    rw [G.irrelevantFlow_succ]
    change ((((L.add I).add (G.selfPart h V)).add (G.branchingPart h V)).normalize ζ).trim D (h + 1) = _
    rw [JetKernel.normalize_add, JetKernel.normalize_add, JetKernel.normalize_add]
    rw [JetKernel.trim_add_of_finiteAt (hadd (hadd hLf hIf) hSf) hBf hκ hρ
      (by positivity) D (h + 1) hd]
    rw [JetKernel.trim_add_of_finiteAt (hadd hLf hIf) hSf hκ hρ
      (by positivity) D (h + 1) hd]
    rw [JetKernel.trim_add_of_finiteAt hLf hIf hκ hρ (by positivity) D (h + 1) hd,
      JetKernel.trim_normalize_localize, (hI.normalize ζ).trim_eq]
    congr 2
    apply JetKernel.ext_value
    funext n a x
    exact zero_add _
  have hSI := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve I
  have hST : (S.trim D (h + 1)).normAt κ ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal cR * (ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * ENNReal.ofReal i) := by
    change ((((jetKernelCanonicalIntegration g).selfPart h
      ((JetKernel.localize p s (H.localCoefficients h)).add I)).normalize ζ).trim D (h + 1)).normAt _ _ _ ≤ _
    rw [jetCanonicalSelfPart_trim_add_local]
    exact (htrim _).trans (mul_le_mul_right (hSI.trans (mul_le_mul_right hi _)) _)
  rw [hout]
  apply le_trans (JetKernel.add_normAt_le _ _ κ ρ _ (by rw [ht]; positivity))
  apply le_trans (add_le_add (JetKernel.add_normAt_le _ _ κ ρ _ (by rw [ht]; positivity)) le_rfl)
  have hcar' : (I.normalize ζ).normAt κ ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * ENNReal.ofReal i := by
    rw [ht]; exact hcarry
  apply le_trans (add_le_add (add_le_add hcar' hST)
    ((htrim B).trans (mul_le_mul_right hB _)))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Cs * (Real.sqrt cΓ / ρ) ^ 2),
    ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ))),
    ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

end TiltedIsing.Impl.RG

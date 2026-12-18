-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSharpRecurrence
public import TiltedIsing.Impl.RG.JetKernelTrimBound
import Mathlib.Tactic

/-!
# The canonical sharp recurrence from primitive shell bounds

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The shell predicate below
contains only the actual differentiated Gram representation and weighted
shell sums. -/

public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Primitive differentiated Gram and weighted shell bounds (G1)–(G2).
No estimate for a contraction or a flow is included in this predicate. -/
@[expose] def JetCanonicalShellBounds {p : Fin 2 → ℝ × ℝ}
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : JetKernelOneStepPairingData p) (κ s c₁ cΓ : ℝ) : Prop :=
  ∃ A B : JetLeg × (ℤ × ℤ) → E,
    (∀ l m, g.value l m = ⟪A l, B m⟫_ℂ) ∧
    (∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order) ∧
    (∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order) ∧
    (∀ l m, Summable (fun z => ‖g.value (l,z) (m,0)‖ *
      jetKernelOneStepLineWeight κ s z)) ∧
    (∀ l m, (∑' z, ‖g.value (l,z) (m,0)‖ * jetKernelOneStepLineWeight κ s z) ≤
      c₁ * s ^ (l.2.order + m.2.order) / s)

/-- The sharp recurrence on the actual canonical flow. The trimming
constant is chosen before all shell, scale, interaction and history data.
`hi,hV` bound the actual irrelevant and full input norms. There is no
one-step estimate or cancellation hypothesis.

The existential constants are uniform in degree/range and
scale; `hshell` is precisely G1–G2 on complete jet labels; `hζ,hε` give
the near-unit normalization; `hreserve,hsmall` are the scalar reserve
regime. The conclusion is the sharp recurrence with `x` bounding the
full input. Substitution `x=C_loc*ε+i` gives the displayed form. -/
theorem jetCanonicalIrrelevant_step :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ cR : ℝ, 1 ≤ cR ∧ ∀ (p : Fin 2 → ℝ × ℝ)
        (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
        (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
        (h : ℕ) (ρ c₁ cΓ ε i x : ℝ),
        0 < ρ → 0 < c₁ → 0 < cΓ → 0 ≤ i → 0 ≤ x →
        JetSamplingKernel.Valid D (h + 1) → ε ≤ 1 / 96 →
        ‖H.normalization h - 1‖ ≤ ε →
        (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
          4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        JetCanonicalShellBounds E (g h) κ (infraredScale D h) c₁ cΓ →
        ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h).normAt κ ρ
          (infraredScale D h) ≤ ENNReal.ofReal i →
        ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
          (infraredScale D h) ≤ ENNReal.ofReal x →
        (c₁ / cΓ) * x ≤ 1 →
        ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ (h + 1)).normAt κ ρ
          (infraredScale D (h + 1)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
          4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) * i +
          2 * cR * (c₁ / cΓ) * x ^ 2) := by
  obtain ⟨cS, c, hcS, hc, htrim⟩ := JetKernel.trim_normAt_le
  refine ⟨c, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M1, M2, hM1, hM2, hb⟩ := htrim κ hκ hκc
  let cR := 6 * cS * max M1 M2
  have hcR : 1 ≤ cR := by
    have hh := mul_le_mul hcS (hM1.trans (le_max_left M1 M2))
      (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ cS)
    dsimp [cR]
    nlinarith
  refine ⟨cR, hcR, ?_⟩
  intro p E _ _ g D H V₀ h ρ c₁ cΓ ε i x hρ hc₁ hcΓ hi hx hd hε hζ hreserve
    hshell hiI hxV hsmall
  obtain ⟨A, B, hg, hA, hB, hgs, hgl⟩ := hshell
  have hs : 0 < infraredScale D h := div_pos D.dStar.property (by positivity)
  have hstep := jetKernelCanonicalIntegration_oneStepEstimate g h A B κ ρ
    (infraredScale D h) c₁ cΓ ε (H.normalization h) hρ hκ.le hs hc₁ hcΓ hε
    hg hA hB hgs hgl
  exact jetCanonicalIrrelevant_step_of_oneStepNormEstimate g D H V₀ h κ ρ c₁ cΓ
    jetKernelOneStepSelfConstant ε cR i x hκ hρ (by linarith) (by
      have hh := jetKernelOneStep_le_self_constant 0
      norm_num at hh
      linarith) hi hx (div_nonneg hc₁.le hcΓ.le) hd hε hζ hreserve hstep
    (hb D h hd ρ p) hiI hxV hsmall

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
public import TiltedIsing.Impl.RG.JetKernelTrimBound
public import TiltedIsing.Impl.RG.JetKernelReadoutBound
public import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import Mathlib.Tactic

/-! # Common proved constants for the finite-flow calculus

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The trimming, readout and initial
endpoint estimates are chosen together before the history and cutoff.
The proof bundle below is constructed, not assumed at a source node.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Proved uniform numerical APIs for a chosen flow constant record.
These estimates are dependencies to discharge inside the flow theorems,
not hypotheses of the source-facing declarations. -/
structure JetFlowCalculusBounds (C : JetFlowConstants) : Prop where
  cR_ge_one : 1 ≤ C.cR
  radius_le : C.ε₀ ≤ 1 / 192
  trim_bound : ∀ (D : InfraredShellData) (h : ℕ), JetSamplingKernel.Valid D (h + 1) →
    ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p),
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h)
  readout_bound : ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p) (s : ℝ), 0 < s →
    K.FiniteAt C.κ C.ρ s →
    ENNReal.ofReal ((K.localReadout s).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ s
  initial_bound : ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
    ∀ ε : ConditionalRGDegreeParameter, C.ρ ≤ ε.val⁻¹ →
    ∀ W : RenormalizedQuasiparticleInteraction,
    (W.toJetKernel.trim D 0).normAt C.κ C.ρ (infraredScale D 0) ≤
      ENNReal.ofReal (3 * C.cS) * conditionalRGInfraredEndpointNorm ε
        ⟨infraredScale D 0, div_pos D.dStar.property (by positivity)⟩ ⟨C.κ, C.κ_pos⟩ W.kernel

/-- Construct all calculus constants and their uniform kernel estimates
from the proved sampling, moment, readout and endpoint lemmas. -/
theorem jetFlow_choose_calculus_constants :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ c →
      ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ JetFlowCalculusBounds C := by
  obtain ⟨ST, cT, hST, hcT, ht⟩ := JetKernel.trim_normAt_le
  obtain ⟨SI, cI, hSI, hcI, hi⟩ := jetInitialEndpoint_trim_bound
  let cS := max ST SI
  have hcS : 1 ≤ cS := hST.trans (le_max_left _ _)
  refine ⟨min cT cI, lt_min hcT hcI, ?_⟩
  intro κ hκ c₁ cΓ hc₁ hcΓ
  obtain ⟨M₁, M₂, hM₁, hM₂, ht⟩ := ht κ.val κ.property (hκ.trans (min_le_left _ _))
  let cR := 6 * cS * max M₁ M₂
  have hcR : 1 ≤ cR := by
    have hm : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
    have hh := mul_le_mul hcS hm (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ cS)
    dsimp [cR]
    nlinarith only [hh]
  have hcRold : 6 * ST * max M₁ M₂ ≤ cR := by
    have hmax : 0 ≤ max M₁ M₂ := le_trans (by norm_num) (hM₁.trans (le_max_left _ _))
    dsimp [cR]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ST SI) (by norm_num)) hmax
  obtain ⟨ρ, hρ, hgram, hself⟩ := jetFlow_choose_degree cR cΓ
  obtain ⟨CL, hCL, hl⟩ := jetLocalReadout_norm_bound κ.val κ.property
  obtain ⟨C, hCK, hCS, hCR, hC1, hCG, hCP, hCL', hCe⟩ :=
    jetFlow_choose_constants κ.val cS cR c₁ cΓ ρ CL (1 / 192) κ.property
      (by linarith) (by linarith) hc₁ hcΓ hρ hCL (by norm_num) hgram hself
  refine ⟨C, hCK, hC1, hCG, ?_⟩
  constructor
  · simpa only [hCR] using hcR
  · exact hCe
  · intro D h hd p K
    have hb := (ht D h hd ρ p K).trans
      (mul_le_mul (ENNReal.ofReal_le_ofReal hcRold) le_rfl bot_le bot_le)
    simpa only [hCK, hCP, hCR] using hb
  · intro p K s hs hK
    simpa only [hCK, hCP, hCL'] using hl p K ρ s hρ hs (by simpa only [hCK, hCP] using hK)
  · intro D hd ε hρε W
    have hb := hi κ (hκ.trans (min_le_right _ _)) D hd ε ρ
      (by linarith) (by simpa only [hCP] using hρε) W
    have hcoef : 3 * SI ≤ 3 * cS := mul_le_mul_of_nonneg_left (le_max_right ST SI) (by norm_num)
    have hb' := hb.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hcoef) le_rfl bot_le bot_le)
    simpa only [hCK, hCP, hCS] using hb'

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetFlowCalculusBounds`

```lean
structure JetFlowCalculusBounds (C: JetFlowConstants): Prop where
 cR_ge_one: 1 ≤ C.cR
 radius_le: C.ε₀ ≤ 1 / 192
 trim_bound: ∀ (D: InfraredShellData) (h: ℕ), JetSamplingKernel.Valid D (h + 1) →
 ∀ (p: Fin 2 → ℝ × ℝ) (K: JetKernel p),
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h)
 readout_bound: ∀ (p: Fin 2 → ℝ × ℝ) (K: JetKernel p) (s: ℝ), 0 < s →
 K.FiniteAt C.κ C.ρ s →
 ENNReal.ofReal ((K.localReadout s).magnitude: ℝ) ≤
 ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ s
 initial_bound: ∀ (D: InfraredShellData), JetSamplingKernel.Valid D 0 →
 ∀ ε : ConditionalRGDegreeParameter, C.ρ ≤ ε.val⁻¹ →
 ∀ W: RenormalizedQuasiparticleInteraction,
 (W.toJetKernel.trim D 0).normAt C.κ C.ρ (infraredScale D 0) ≤
 ENNReal.ofReal (3 * C.cS) * conditionalRGInfraredEndpointNorm ε
 ⟨infraredScale D 0, div_pos D.dStar.property (by positivity)⟩ ⟨C.κ, C.κ_pos⟩ W.kernel
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetFlow_choose_calculus_constants`

```lean
theorem jetFlow_choose_calculus_constants:
 ∃ c: ℝ, 0 < c ∧ ∀ κ : {x: ℝ // 0 < x}, κ.val ≤ c →
 ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
 ∃ C: JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ JetFlowCalculusBounds C
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/

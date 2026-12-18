-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidConclusion
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidBirthDifferential
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidPrescribedDifferential
import Mathlib.Tactic

/-! # The signed item-4 conclusion for any outgoing-valid sampler -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Item 4 of the common signed tree induction, on the independently
prescribed endpoint, history, covariance and reference-ratio coordinates.
The chart and primitive bounds fix the reserves and mass coefficient before
the endpoint and depth. The canonical lift, its normal envelope, the two
signed birth sums, the restricted masses and the Fréchet derivatives all
use these reserves. The field divisor uses the supplied reference ratio.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem KernelChart.item4_of_valid (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1))
    (c₁ cΓ M κ₀ ℓ : ℝ) : D.Item4Conclusion c₁ cΓ M κ₀ ℓ := by
  intro hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  let R := D.item4ReserveConstantsOfValid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  obtain ⟨C, hC, hBirth⟩ :=
    D.item4_hasSum_birthDifferential_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  have hDiff :=
    D.item4_prescribed_hasFDerivAt_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  obtain ⟨hκCap, hε, hr, hrr, hr₁, hCap, hNormal⟩ :=
    D.item4_normalReserve_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  have hk : R.κ < R.κWide := by
    dsimp only [Item4ReserveConstants.κWide]
    linarith only [R.κ_pos]
  have hεCap : R.ε₀ ≤ min (1 / 96 : ℝ) (1 - (2 : ℝ) ^ (-(2 * ℓ))) :=
    (le_mul_of_one_le_left hε.le (by norm_num [item4OuterRadius])).trans hCap
  refine ⟨R.κ, R.κWide, R.b, R.bWide, R.ε₀, C, item4OuterRadius, item4InnerRadius,
    R.κ_pos, hk, R.b_ge_one, le_rfl, hκCap, hε, hεCap, hC, hr, hrr, hr₁, hCap, ?_⟩
  intro θ ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hW hη h₀ t₀ hShell V Qin Qout P
  let L := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)
  exact ⟨L, hNormal ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hW hη h₀ t₀ hShell,
    hBirth ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hW hη h₀ t₀ hShell,
    hDiff ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hW hη h₀ t₀ hShell⟩

/-- The chart has the outgoing validity required by the common item-4 proof. -/
theorem KernelChart.item4_f54_of_valid (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (c₁ cΓ M κ₀ ℓ : ℝ) : D.Item4 A c₁ cΓ M κ₀ ℓ := by
  rw [D.item4_eq_item4Conclusion A c₁ cΓ M κ₀ ℓ]
  intro hSampler hShell
  apply D.item4_of_valid _ c₁ cΓ M κ₀ ℓ
  intro j
  rw [hSampler, hShell]
  exact jetF54SamplingKernel_valid A (j + 1)

end TiltedIsing.Impl.RG.Packet3

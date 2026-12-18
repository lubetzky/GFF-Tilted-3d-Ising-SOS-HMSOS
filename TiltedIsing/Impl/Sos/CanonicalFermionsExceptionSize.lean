-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalCoefficients
public import TiltedIsing.Impl.RG.CanonicalCompletionExceptions

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
noncomputable section

/-- Nonsmall connected SOS canonical patterns have linearly many tiles
(§4.2 [`sec:sos-canonical`]). -/
theorem sosCanonicalFermions_exceptionSize
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      ¬ IsSmallSosCanonicalPattern K hK P → c * (n : ℝ) ≤ P.card := by
  refine ⟨sosSmallLocalityCutoff K hK / 6,
    div_pos (sosSmallLocalityCutoff_pos K hK) (by norm_num), ?_⟩
  intro n Θ₁ Θ₂ P hc hn
  have hd := canonicalPattern_diameter_le_six_card P hc
  have hh : sosSmallLocalityCutoff K hK * (n : ℝ) < 6 * P.card := by
    by_contra hh
    apply hn
    intro x hx y hy
    obtain ⟨u, v, hu, hv, hd⟩ := hd x hx y hy
    exact ⟨u, v, hu, hv, hd.trans (le_of_not_gt hh)⟩
  linarith

end
end TiltedIsing.Impl.Sos
end

/-!
## `thm:history-rg-input#exception-size`

```lean
theorem sosCanonicalFermions_exceptionSize
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      ¬ IsSmallSosCanonicalPattern K hK P → c * (n : ℝ) ≤ P.card
```

* Compact slope range: `K,hK`; `c` is chosen before periods and patterns.
* Connected pattern: the induced graph connectedness premise.
* Outside the actual SOS small class: `¬ IsSmallSosCanonicalPattern K hK P`.
* Linear size conclusion: `c * n ≤ P.card`; the proof uses diameter at most `6 * P.card`.
-/

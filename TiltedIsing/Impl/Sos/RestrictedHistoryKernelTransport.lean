-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.RestrictedHistoryKernel

/-! # Normalization and complete marked-history transport
 requires transport of the marked law, not only its
scalar partition. The following helper records exactly that obligation. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Weight-preserving complete history transport also transports the normalized
law of any preserved marks. The marks can retain the complete component list. -/
theorem sosNormalizedMarkedLaw_eq_of_transport {α γ δ : Type*}
    (e : α ≃ γ) (w : α → ENNReal) (v : γ → ENNReal)
    (hw : ∀ x, w x = v (e x))
    (hw0 : (∑' x, w x) ≠ 0) (hwtop : (∑' x, w x) ≠ ⊤)
    (hv0 : (∑' y, v y) ≠ 0) (hvtop : (∑' y, v y) ≠ ⊤)
    (f : α → δ) (g : γ → δ) (hmark : ∀ x, f x = g (e x)) :
    (PMF.normalize w hw0 hwtop).map f = (PMF.normalize v hv0 hvtop).map g := by
  have hsum : (∑' x, w x) = ∑' y, v y := by
    rw [← e.tsum_eq v]
    exact tsum_congr hw
  apply PMF.ext
  intro d
  rw [PMF.map_apply, PMF.map_apply, ← e.tsum_eq (fun y => if d = g y then (PMF.normalize v hv0 hvtop) y else 0)]
  apply tsum_congr
  intro x
  simp only [PMF.normalize_apply, hw x, hsum, hmark x]

end
end TiltedIsing.Impl.Sos
end

/-!
## Marked-law transport helper

```lean
theorem sosNormalizedMarkedLaw_eq_of_transport {α γ δ : Type*}
    (e : α ≃ γ) (w : α → ENNReal) (v : γ → ENNReal)
    (hw : ∀ x, w x = v (e x))
    (hw0 : (∑' x, w x) ≠ 0) (hwtop : (∑' x, w x) ≠ ⊤)
    (hv0 : (∑' y, v y) ≠ 0) (hvtop : (∑' y, v y) ≠ ⊤)
    (f : α → δ) (g : γ → δ) (hmark : ∀ x, f x = g (e x)) :
    (PMF.normalize w hw0 hwtop).map f = (PMF.normalize v hv0 hvtop).map g
```

* This is a helper under distinct name, not `sec:sos-physical-limit#def-restricted-kernel`.
* Actual history carriers are α,γ; the shared decoded mark carrier is δ.
* The equivalence and preservation assumptions are exactly the missing marked-law interface, never premises added to a source node.
* Positivity and finiteness type normalization; `sosWindowHistoryWeight_normalizable` discharges them for the actual periodic restricted gas.
* The conclusion is equality of the complete pushforward probability mass functions. Equality of scalar coefficients alone is insufficient for this conclusion.
-/

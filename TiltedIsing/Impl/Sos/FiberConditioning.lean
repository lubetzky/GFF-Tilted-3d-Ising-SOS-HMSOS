-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

@[expose] public section
namespace TiltedIsing.Impl.Sos
open Filter Topology
open scoped Classical
noncomputable section

/-- Boltzmann mass restricted to an event, before normalization. -/
def fiberRestrictedWeight {α : Type*} (w : α → ℝ) (P : α → Prop) (x : α) : ℝ :=
  if P x then w x else 0

/-- The partition function of a restriction of a discrete fiber. -/
def fiberRestrictedPartition {α : Type*} (w : α → ℝ) (P : α → Prop) : ℝ :=
  ∑' x, fiberRestrictedWeight w P x

/-- Normalized restricted atom mass. -/
def fiberRestrictedMass {α : Type*} (w : α → ℝ) (P : α → Prop) (x : α) : ℝ :=
  fiberRestrictedWeight w P x / fiberRestrictedPartition w P

/-- Half the full sum of absolute atom differences, the probability TV convention. -/
def fiberRestrictionTV {α : Type*} (w : α → ℝ) (P : α → Prop) : ℝ :=
  (1 / 2 : ℝ) * ∑' x, |fiberRestrictedMass w P x - w x / (∑' y, w y)|

/-- Exact conditioning and TV formula for a positive summable discrete law. -/
theorem fiberRestrictionTV_eq {α : Type*} (w : α → ℝ)
    (hw : Summable w) (hp : ∀ x, 0 < w x) (P : α → Prop)
    (hne : ∃ x, P x) :
    (∀ x, fiberRestrictedMass w P x =
      (if P x then w x / (∑' y, w y) else 0) /
        (fiberRestrictedPartition w P / (∑' y, w y))) ∧
    fiberRestrictionTV w P = 1 - fiberRestrictedPartition w P / (∑' y, w y) := by
  let g := fiberRestrictedWeight w P
  let S := ∑' x, g x
  let Z := ∑' x, w x
  have hg0 (x) : 0 ≤ g x := by
    dsimp [g, fiberRestrictedWeight]
    split_ifs
    · exact (hp x).le
    · exact le_rfl
  have hgw (x) : g x ≤ w x := by
    dsimp [g, fiberRestrictedWeight]; split_ifs <;> linarith [hp x]
  have hg : Summable g := hw.of_nonneg_of_le hg0 hgw
  have hS : 0 < S := by
    obtain ⟨x, hx⟩ := hne
    exact lt_of_lt_of_le (by simpa [g, fiberRestrictedWeight, hx] using hp x)
      (hg.le_tsum x (fun y _ => hg0 y))
  have hSZ : S ≤ Z := hg.tsum_le_tsum hgw hw
  have hZ : 0 < Z := hS.trans_le hSZ
  constructor
  · intro x
    change g x / S = (if P x then w x / Z else 0) / (S / Z)
    by_cases hx : P x
    · simp only [if_pos hx]
      dsimp [g, fiberRestrictedWeight]
      rw [if_pos hx]
      field_simp
    · simp [g, fiberRestrictedWeight, hx]
  · have hpoint (x) : |g x / S - w x / Z| =
        g x * (1 / S - 1 / Z) + (w x - g x) / Z := by
      by_cases hx : P x
      · have he : g x = w x := by simp [g, fiberRestrictedWeight, hx]
        rw [he, sub_self, zero_div, add_zero, abs_of_nonneg]
        · ring
        · exact sub_nonneg.mpr (div_le_div_of_nonneg_left (hp x).le hS hSZ)
      · have he : g x = 0 := by simp [g, fiberRestrictedWeight, hx]
        rw [he]
        simp only [zero_div, zero_sub, abs_neg, zero_mul, sub_zero, zero_add]
        exact abs_of_nonneg (div_nonneg (hp x).le hZ.le)
    change (1 / 2 : ℝ) * (∑' x, |g x / S - w x / Z|) = 1 - S / Z
    simp_rw [hpoint]
    rw [(hg.mul_right _).tsum_add ((hw.sub hg).div_const _),
      tsum_mul_right, tsum_div_const, hw.tsum_sub hg]
    change (1 / 2 : ℝ) * (S * (1 / S - 1 / Z) + (Z - S) / Z) = 1 - S / Z
    field_simp
    <;> ring

/-- Exhaustive increasing events recover the full partition and normalized law. -/
theorem fiberRestrictionTV_tendsto {α : Type*} (w : α → ℝ)
    (hw : Summable w) (hp : ∀ x, 0 < w x) (P : ℕ → α → Prop)
    (hne : ∀ J, ∃ x, P J x) (hex : ∀ x, ∀ᶠ J in atTop, P J x) :
    Tendsto (fun J => fiberRestrictionTV w (P J)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun J => fiberRestrictedPartition w (P J)) atTop (𝓝 (∑' x, w x)) := by
    apply tendsto_tsum_of_dominated_convergence hw
    · intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hex x] with J hJ
      simp [fiberRestrictedWeight, hJ]
    · exact Filter.Eventually.of_forall fun J x => by
        simp only [Real.norm_eq_abs, fiberRestrictedWeight]
        split_ifs <;> simp [abs_of_pos (hp x), (hp x).le]
  obtain ⟨x, _⟩ := hne 0
  have hZ : 0 < ∑' x, w x := (hp x).trans_le (hw.le_tsum x (fun y _ => (hp y).le))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.div_const (∑' x, w x))
  simp only [div_self hZ.ne', sub_self] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun J => (fiberRestrictionTV_eq w hw hp (P J) (hne J)).2.symm

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `fiberRestrictedWeight`

```lean
def fiberRestrictedWeight {α : Type*} (w : α → ℝ) (P : α → Prop) (x : α) : ℝ
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `fiberRestrictedPartition`

```lean
def fiberRestrictedPartition {α : Type*} (w : α → ℝ) (P : α → Prop) : ℝ
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `fiberRestrictedMass`

```lean
def fiberRestrictedMass {α : Type*} (w : α → ℝ) (P : α → Prop) (x : α) : ℝ
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `fiberRestrictionTV`

```lean
def fiberRestrictionTV {α : Type*} (w : α → ℝ) (P : α → Prop) : ℝ
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `fiberRestrictionTV_eq`

```lean
theorem fiberRestrictionTV_eq {α : Type*} (w : α → ℝ)
    (hw : Summable w) (hp : ∀ x, 0 < w x) (P : α → Prop)
    (hne : ∃ x, P x) :
    (∀ x, fiberRestrictedMass w P x =
      (if P x then w x / (∑' y, w y) else 0) /
        (fiberRestrictedPartition w P / (∑' y, w y))) ∧
    fiberRestrictionTV w P = 1 - fiberRestrictedPartition w P / (∑' y, w y)
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `fiberRestrictionTV_tendsto`

```lean
theorem fiberRestrictionTV_tendsto {α : Type*} (w : α → ℝ)
    (hw : Summable w) (hp : ∀ x, 0 < w x) (P : ℕ → α → Prop)
    (hne : ∀ J, ∃ x, P J x) (hex : ∀ x, ∀ᶠ J in atTop, P J x) :
    Tendsto (fun J => fiberRestrictionTV w (P J)) atTop (𝓝 0)
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.
-/

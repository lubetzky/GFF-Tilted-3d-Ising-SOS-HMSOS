-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticAnchorTrace
public import TiltedIsing.Impl.RG.JetKernelReductionLowForm
import Mathlib.Tactic

/-! # The complete quadratic label selection
 Balanced non-null words have exactly their
two same-flavor orderings. The actual local readout ignores null words.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A canonical same-flavor word is never a cross-flavor sector,
independently of its derivative labels. -/
theorem jetQuadraticLabels_not_cross (w : Fin 2) (m : Fin 2 → JetMultiIndex) :
    ¬ jetCrossQuadratic (fun i => (jetQuadraticLabels w i,m i)) := by
  fin_cases w <;> simp [jetCrossQuadratic, jetQuadraticLabels,
    jetBlackLabel, jetWhiteLabel, Fin.forall_fin_two, infraredLabelFlavor]

/-- All balanced non-null quadratic labels are canonical or reverse,
with no restriction imposed on the original position coefficients. -/
theorem jetQuadratic_balanced_not_cross_cases (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hnc : ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero))) :
    (∃ w, α = jetQuadraticLabels w) ∨
      (∃ w, α = ![jetWhiteLabel w,jetBlackLabel w]) := by
  have he : α = ![α 0,α 1] := by funext i; fin_cases i <;> rfl
  rw [he] at hb hnc ⊢
  have hb' := infraredBalancedLabels_quadratic (α 0) (α 1) hb
  generalize ha : α 0 = a at *
  generalize hc : α 1 = b at *
  fin_cases a <;> fin_cases b <;>
    norm_num [jetCrossQuadratic, Fin.forall_fin_two, infraredLabelFlavor,
      jetQuadraticLabels,jetBlackLabel,jetWhiteLabel,funext_iff] at *

/-- Every balanced non-null quadratic sector has trivial Fermi character. -/
theorem jetQuadratic_balanced_not_cross_momentum
    (p : Fin 2 → ℝ × ℝ) (α : Fin 2 → Fin 4) (hb : InfraredBalancedLabels α)
    (hnc : ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero))) :
    jetWordMomentum p (fun i => (α i,JetMultiIndex.zero)) = 0 := by
  rcases jetQuadratic_balanced_not_cross_cases α hb hnc with ⟨w,rfl⟩ | ⟨w,rfl⟩
  · have he : (fun i => (jetQuadraticLabels w i,JetMultiIndex.zero)) = jetQuadraticWord w JetMultiIndex.zero := by
      funext i; fin_cases i <;> rfl
    rw [he, jetQuadraticWord_momentum]
  · fin_cases w <;> simp [jetWordMomentum, Fin.sum_univ_two,
      jetWhiteLabel, jetBlackLabel, infraredLabelFlavor, infraredSignedMomentum]

/-- Every genuine on-site quadratic endpoint vanishes in null sectors. -/
theorem jetLocalQuadratic_value_cross
    (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (m : JetMultiIndex) (c : ℂ)
    (a : Fin 2 → JetLeg) (ha : jetCrossQuadratic a) (x : Fin 2 → ℤ × ℤ) :
    (jetLocalQuadratic p w m c).value 2 a x = 0 := by
  have hd : jetWordDelta (jetQuadraticWord w m) a = 0 := by
    by_contra hd
    obtain ⟨π,hπ⟩ := jetWordDelta_nonzero (jetQuadraticWord w m) a hd
    have hh := (jetCrossQuadratic_comp a π).mpr ha
    rw [hπ] at hh
    have hn : ¬ jetCrossQuadratic (jetQuadraticWord w m) := by
      fin_cases w <;> simp [jetCrossQuadratic, jetQuadraticWord,
        jetWhiteLabel, jetBlackLabel, infraredLabelFlavor, Fin.forall_fin_two]
    exact hn hh
  rw [jetLocalQuadratic, JetKernel.onsite_value]
  split_ifs <;> simp [hd]

/-- The full actual localization vanishes in every null quadratic sector. -/
theorem JetKernel.localize_value_cross
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    (a : Fin 2 → JetLeg) (ha : jetCrossQuadratic a) (x : Fin 2 → ℤ × ℤ) :
    (JetKernel.localize p s l).value 2 a x = 0 := by
  simp [JetKernel.localize, JetKernel.add, JetKernel.finSum,
    jetLocalQuadratic_value_cross p _ _ _ a ha x, jetLocalQuartic, JetKernel.onsite]

/-- Deleting null sectors leaves the actual source local readout unchanged. -/
theorem JetKernel.localReadout_reduce
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (s : ℝ) :
    K.reduce.localReadout s = K.localReadout s := by
  have h2 (w : Fin 2) (q : Fin 2 → ℝ × ℝ) :
      K.reduce.symbol 1 (jetQuadraticLabels w) q = K.symbol 1 (jetQuadraticLabels w) q := by
    simp only [JetKernel.symbol, JetKernel.reduce, if_neg (jetQuadraticLabels_not_cross w _)]
  have h4 (q : Fin 4 → ℝ × ℝ) : K.reduce.symbol 3 id q = K.symbol 3 id q := by
    have hn (m : Fin 4 → JetMultiIndex) : ¬ jetCrossQuadratic (fun i => (id i,m i)) := by
      intro h; have := h.1; omega
    simp only [JetKernel.symbol, JetKernel.reduce, if_neg (hn _)]
  have hν : (K.reduce.localReadout s).nu = (K.localReadout s).nu := by
    funext w; simp only [JetKernel.localReadout,h2]
  have hv : (K.reduce.localReadout s).slope = (K.localReadout s).slope := by
    funext w e; simp only [JetKernel.localReadout,h2]
  have hq : (K.reduce.localReadout s).quartic = (K.localReadout s).quartic := by
    simp only [JetKernel.localReadout,h4]
  cases hA : K.reduce.localReadout s
  cases hB : K.localReadout s
  simp_all

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuadraticLabels_not_cross`

```lean
theorem jetQuadraticLabels_not_cross (w: Fin 2) (m: Fin 2 → JetMultiIndex):
 ¬ jetCrossQuadratic (fun i => (jetQuadraticLabels w i,m i))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadratic_balanced_not_cross_cases`

```lean
theorem jetQuadratic_balanced_not_cross_cases (α : Fin 2 → Fin 4)
 (hb: InfraredBalancedLabels α)
 (hnc: ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero))):
 (∃ w, α = jetQuadraticLabels w) ∨
 (∃ w, α = ![jetWhiteLabel w,jetBlackLabel w])
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadratic_balanced_not_cross_momentum`

```lean
theorem jetQuadratic_balanced_not_cross_momentum
 (p: Fin 2 → ℝ × ℝ) (α : Fin 2 → Fin 4) (hb: InfraredBalancedLabels α)
 (hnc: ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero))):
 jetWordMomentum p (fun i => (α i,JetMultiIndex.zero)) = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetLocalQuadratic_value_cross`

```lean
theorem jetLocalQuadratic_value_cross
 (p: Fin 2 → ℝ × ℝ) (w: Fin 2) (m: JetMultiIndex) (c: ℂ)
 (a: Fin 2 → JetLeg) (ha: jetCrossQuadratic a) (x: Fin 2 → ℤ × ℤ):
 (jetLocalQuadratic p w m c).value 2 a x = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.localize_value_cross`

```lean
theorem JetKernel.localize_value_cross
 (p: Fin 2 → ℝ × ℝ) (s: ℝ) (l: JetLocalCoefficients)
 (a: Fin 2 → JetLeg) (ha: jetCrossQuadratic a) (x: Fin 2 → ℤ × ℤ):
 (JetKernel.localize p s l).value 2 a x = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.localReadout_reduce`

```lean
theorem JetKernel.localReadout_reduce
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (s: ℝ):
 K.reduce.localReadout s = K.localReadout s
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/

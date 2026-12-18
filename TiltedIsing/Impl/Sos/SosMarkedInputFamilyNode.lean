-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesFatNode
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance markedFamilyNodeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every actual fat SOS coefficient pattern belongs to the fixed SOS six-class family
(§4 [`sec:model-grassmann`]). The contributing history supplies the presentation; it is not a hypothesis. -/
theorem sosMarkedInput_fatContainment :
    ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
        periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂ := by
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hd.eventually (eventually_lt_nhds zero_lt_one),
    hR.eventually (eventually_gt_atTop (2 * sosWitnessTorusSystoleConstant))] with β hβ hd hR
  intro n Θ₁ Θ₂ φ hφ S P hc
  have hsys : 2 < flatTorusSystole n Θ₁ Θ₂ := by
    have hh := S.torusRadiusBound
    have hpos := sosWitnessTorusConstantProperties.2.1
    nlinarith
  obtain ⟨_, hsize, hconn, hp⟩ := sosEnlargedFatCoefficient_presentation hβ S P hc hd hsys
  obtain ⟨root⟩ := hconn.nonempty
  obtain ⟨p, hp⟩ := hp root.1 root.2
  have hC : 1 ≤ sosMarkedWitnessConstant ∧ sosFatSixClassConstant ≤ sosMarkedWitnessConstant := by
    have hmax := le_max_right sosWitnessTorusRadiusConstant (1 : ℝ)
    have hmax' := le_max_left sosWitnessTorusRadiusConstant (1 : ℝ)
    dsimp [sosMarkedWitnessConstant, sosFatSixClassConstant]
    constructor <;> linarith
  have hd0 : 0 ≤ historyThinThreshold β := Real.rpow_nonneg (by linarith) _
  have hLB : 0 ≤ historyLength β / historyBudget β := by
    unfold historyLength historyBudget
    positivity
  have hδ : historyThinThreshold β + sosFatSixClassConstant * historyLength β / historyBudget β ≤
      sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β) := by
    have h₁ := mul_le_mul_of_nonneg_right hC.1 hd0
    have h₂ := mul_le_mul_of_nonneg_right hC.2 hLB
    calc
      _ = historyThinThreshold β + sosFatSixClassConstant * (historyLength β / historyBudget β) := by ring
      _ ≤ sosMarkedWitnessConstant * historyThinThreshold β +
          sosMarkedWitnessConstant * (historyLength β / historyBudget β) := by linarith
      _ = _ := by ring
  have hκ : sosFatSixClassConstant * historyRadius β ^ 2 / historyLength β ≤
      sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC.2 (sq_nonneg _))
      (by unfold historyLength; positivity)
  have hcard : (periodicTilePattern n Θ₁ Θ₂ P).card = P.card := by
    rw [← hp]
    exact p.size_eq
  change historyBudget β ≤ (periodicTilePattern n Θ₁ Θ₂ P).card ∧ _
  refine ⟨by simpa only [hcard] using hsize, root.1, ?_⟩
  have hx : ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
      (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))
      (sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β) P.card root.1,
      p.tiles = periodicTilePattern n Θ₁ Θ₂ P := ⟨p.mono hδ hκ, hp⟩
  rwa [hcard]

/-- The omitted periodic-union scale checks for SOS marked input (§4 [`sec:model-grassmann`]).
The torus-size threshold is chosen after β and before every period and root. -/
theorem sosMarkedInput_periodicUnionScales (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n : ℕ) →
      2 ≤ witnessEncodingScale β ∧ witnessEncodingScale β ≤ historyRadius β / C ∧
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ := by
  filter_upwards [witnessScales_eventually hC hc hC] with β hsc
  refine ⟨⌈3 * historyRadius β / c⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn
  refine ⟨hsc.2.1, (le_div_iff₀ hC).mpr ?_, ?_⟩
  · simpa only [historyRadius, witnessRadius, witnessPowerScale, mul_comm] using hsc.2.2.2.2.1
  · have hceil : 3 * historyRadius β / c ≤ (⌈3 * historyRadius β / c⌉₊ : ℝ) := Nat.le_ceil _
    have hncast : (⌈3 * historyRadius β / c⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right (hceil.trans hncast) hc.le
    rw [div_mul_cancel₀ _ hc.ne'] at hm
    have hr : historyRadius β ≤ c * ((n : ℝ) / 3) := by linarith
    exact hr.trans (mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third n Θ₁ Θ₂) hc.le)

/-- A single geometric error for the whole fixed SOS marked family (§4 [`sec:model-grassmann`]). -/
def sosMarkedFamilyGeometryError (β : ℝ) : ℝ :=
  70 / historyRadius β + 32 * (sosMarkedWitnessConstant *
    (historyThinThreshold β + historyLength β / historyBudget β))

theorem sosMarkedFamilyGeometryError_tendsto :
    Tendsto sosMarkedFamilyGeometryError atTop (𝓝 0) := by
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hh := (sosFatGeometryError_tendsto sosMarkedWitnessConstant).add
    (hd.const_mul (32 * (sosMarkedWitnessConstant - 1)))
  convert hh using 1
  · funext β
    dsimp [sosMarkedFamilyGeometryError, sosFatGeometryError]
    ring
  · simp

/-- The source family contains every actual fat coefficient pattern; its distinct rooted
patterns have vanishing entropy and uniformly vanishing fatness error. Periodic-union scale
conditions are discharged with the torus threshold after β (§4 [`sec:model-grassmann`]). -/
theorem sosMarkedInput_familyProperties_node :
    ∃ (η e : ℝ → ℝ), Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β / 2) (n₀ : ℕ),
      ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n : ℕ) →
      (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
          periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂) ∧
      (∀ W ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂,
        IsFatTorusPattern n Θ₁ Θ₂ (W : Set _) ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩) ∧
      (∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        historyBudget β ≤ (s : ℝ) →
        Finite (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂ s root) ∧
        (Nat.card (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂ s root) : ℝ) ≤
          Real.exp (e β * (s : ℝ))) := by
  obtain ⟨C, c, hC, hc, hlim, hcount⟩ := sosMarkedWitnessFamily_uniformEntropy
  refine ⟨sosMarkedFamilyGeometryError, markedWitnessUniformRate C c sosMarkedWitnessConstant,
    sosMarkedFamilyGeometryError_tendsto, hlim, ?_⟩
  filter_upwards [sosMarkedInput_fatContainment, hcount,
    sosMarkedInput_periodicUnionScales C c (lt_of_lt_of_le zero_lt_one hC) hc,
    eventually_ge_atTop (0 : ℝ),
    (show Tendsto historyRadius atTop atTop from witnessPowerScale_atTop (by norm_num)).eventually
      (eventually_ge_atTop 2)] with β hcontain hcount hsc hβ hR
  obtain ⟨n₀, hn₀⟩ := hsc
  have hδ : 0 ≤ sosMarkedWitnessConstant *
      (historyThinThreshold β + historyLength β / historyBudget β) := by
    apply mul_nonneg sosMarkedWitnessConstant_properties.1.le
    apply add_nonneg (Real.rpow_nonneg hβ _)
    unfold historyLength historyBudget
    positivity
  have hη : 0 < sosMarkedFamilyGeometryError β := by
    unfold sosMarkedFamilyGeometryError
    exact add_pos_of_pos_of_nonneg (div_pos (by norm_num) (by linarith))
      (mul_nonneg (by norm_num) hδ)
  refine ⟨hη, by linarith, n₀, ?_⟩
  intro n Θ₁ Θ₂ hn
  refine ⟨hcontain n Θ₁ Θ₂, ?_, ?_⟩
  · intro W hW
    obtain ⟨_, root, p, hp⟩ := hW
    simpa only [hp, sosMarkedFamilyGeometryError] using p.isFatTorus hR hδ
  · intro root s hs
    exact hcount n Θ₁ Θ₂ s root (hn₀ n Θ₁ Θ₂ hn).2.2 hs

end
end TiltedIsing.Impl.Sos
end

/-!
## `thm:history-rg-input#family-properties`

Lean statement, verbatim:

```lean
theorem sosMarkedInput_familyProperties_node:
 ∃ (η e: ℝ → ℝ), Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr: 0 < historyRadius β / 2) (n₀ : ℕ),
 ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n: ℕ) →
 (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (S: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
 periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂) ∧
 (∀ W ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂,
 IsFatTorusPattern n Θ₁ Θ₂ (W: Set _) ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩) ∧
 (∀ (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ+),
 historyBudget β ≤ (s: ℝ) →
 Finite (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂ s root) ∧
 (Nat.card (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂ s root): ℝ) ≤
 Real.exp (e β * (s: ℝ)))
```

* Fixed source family: `sosMarkedWitnessFamily β n Θ₁ Θ₂`, the already defined duplicate-free
 six-class family with `sosMarkedWitnessConstant = 12 * max sosWitnessTorusRadiusConstant 1`.
* Uniform vanishing errors: `∃ η e` and both `Tendsto` clauses precede the temperature and periods.
* Large temperature and torus size: `∀ᶠ β`, then `∃ n₀`, then every `n Θ₁ Θ₂` with `n₀ ≤ n`.
 This is the ordering; `sosMarkedInput_periodicUnionScales` proves both `2 ≤ l ≤ R/C`
 and `R ≤ cλ`, taking `n₀ = ceil(3R/c)` and using `flatTorusSystole_ge_third`.
* Coefficient-pattern containment (§4 [`sec:model-grassmann`]): the first universal clause puts every
 nonzero actual fat coefficient pattern into the family. `sosMarkedInput_fatContainment`
 supplies the presentation from `sosEnlargedFatCoefficient_presentation`; it is not assumed.
* Fatness (§4 [`sec:model-grassmann`]): the second clause holds for every family member, with the same
 positive error `η β` and radius `historyRadius β / 2`.
* Rooted entropy (§4 [`sec:model-grassmann`]): the third clause counts `rootedMarkedWitnesses` for the
 fixed SOS constant, uniformly in every root and size above B. This is a set of actual
 patterns, so presentations, histories and references are not extra counting labels.
* Noncontractible supports remain in the quotient carrier throughout; no liftability premise
 or injectivity-radius restriction on the pattern is added.
* This node proves the family-properties step, not the full canonical-coefficient marked
 insertion estimate. Its antecedent is the actual enlarged fat coefficient, as in §4 [`sec:model-grassmann`].

## Definition — the marked witness family for Theorem 4.7 [`thm:history-rg-input`]

The existing public node definition from `SosMarkedInputFamily.lean` is used verbatim:

```lean
noncomputable def sosMarkedWitnessFamily (β : ℝ) (n Θ₁ Θ₂ : ℕ+):
 Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
 TiltedIsing.Impl.RG.markedWitnessFamily sosMarkedWitnessConstant β n Θ₁ Θ₂
```

* The source quantifiers are β and the three positive period parameters.
* Membership expands to `historyBudget β ≤ W.card` and existence of a six-class
 `PeriodicSixUnionPresentation`, with remainder budget `C_*(dβ + L/B)` and exceptional
 budget `C_*R²/L` (§4 [`sec:model-grassmann`]); its matching and connectedness are presentation fields.
* `sosMarkedWitnessConstant_properties` and `sosMarkedWitnessConstant_twoFamilyBudgets`
 are the previously compiled fixed-constant estimates at §4 [`sec:model-grassmann`].
* The carrier is a set of finite patterns: distinct patterns are counted once (§4 [`sec:model-grassmann`]).
* The scale obligations omitted by the source are proved by
 `sosMarkedInput_periodicUnionScales`, rather than added as hypotheses of that definition.
-/

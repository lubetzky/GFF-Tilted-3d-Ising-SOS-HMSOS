-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLocReduction

/-!
# The three interfaces of the Sobolev package

The Sobolev package (`SobolevPackageV2_2`) is split into four parts:

* S1 (`HsLocS1Interface`): real tests embed continuously in `𝓢(ℝ², ℂ)`; tempered localizations
 are unique; evaluation at a Schwartz test is continuous on `H^{-s}(ℝ²)`; Schwartz functions are
 dense in `H^{-s}(ℝ²)`.
* S2 (`HsLocS2Interface`): sampling. For each window `j`, the weighted window coordinates of
 `v ∈ H^{-s}(ℝ²)` form an `ℓ²` array of norm `≤ C_j ‖v‖`.
* S3 (`HsLocS3Interface`): synthesis. For each test `η` there is a window `j` such that
 `‖η g‖_{H^{-s}} ≤ C ‖window-j array of g‖` for every real test `g`.
* S4: `SobolevPackageV2_2` from the three interfaces.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal ContDiff Distributions SchwartzMap

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- S1: test embedding, uniqueness of tempered localizations, continuity of evaluation and
density of Schwartz functions in `H^{-s}(ℝ²)`. -/
def HsLocS1Interface : Prop :=
  (∃ J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ), ∀ φ x, J φ x = (φ x : ℂ)) ∧
  (∀ (u : PlaneDistribution) (η : PlaneTest) (v w : 𝓢'(Plane, ℂ)),
    IsTemperedLocalization u η v → IsTemperedLocalization u η w → v = w) ∧
  ∀ s : ℝ,
    (∀ Φ : 𝓢(Plane, ℂ),
      Continuous fun v : BesselPotentialSpace Plane ℂ (-s) 2 ↦ v.toDistr Φ) ∧
    ∀ v : BesselPotentialSpace Plane ℂ (-s) 2,
      ∃ f : ℕ → 𝓢(Plane, ℂ), ∃ b : ℕ → BesselPotentialSpace Plane ℂ (-s) 2,
        (∀ n, (b n).toDistr = (f n : 𝓢'(Plane, ℂ))) ∧ Tendsto b atTop (𝓝 v)

/-- S2: sampling on one window, `‖(a_m ⟨v, windowMode χ j (m, d)⟩)_{m,d}‖_{ℓ²} ≤ C_j ‖v‖`. -/
def HsLocS2Interface : Prop :=
  ∀ s : ℝ, 0 < s → ∀ χ : ℕ → Plane → ℝ, IsWindowCutoff χ → ∀ j : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ v : BesselPotentialSpace Plane ℂ (-s) 2,
      ∃ a : lp (fun _ : (ℤ × ℤ) × Bool ↦ ℝ) 2, ‖a‖ ≤ C * ‖v‖ ∧
        ∀ i : (ℤ × ℤ) × Bool, ∃ Φ : 𝓢(Plane, ℂ),
          (∀ x, Φ x = (windowMode χ j i x : ℂ)) ∧
          a i = modeWeight s i.1 * (v.toDistr Φ).re

/-- S3: synthesis, `‖η g‖_{H^{-s}(ℝ²)} ≤ C ‖window-j array of g‖_{ℓ²}` for real tests `g`. -/
def HsLocS3Interface : Prop :=
  ∀ s : ℝ, 0 < s → ∀ χ : ℕ → Plane → ℝ, IsWindowCutoff χ → ∀ η : PlaneTest,
    ∃ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneTest,
      ∃ a : lp (fun _ : (ℤ × ℤ) × Bool ↦ ℝ) 2, ∃ v : BesselPotentialSpace Plane ℂ (-s) 2,
        (∀ i, a i = modeWeight s i.1 * ∫ x, windowMode χ j i x * g x) ∧
        IsTemperedLocalization (Distribution.ofFun ⊤ g volume ⊤) η v.toDistr ∧
        ‖v‖ ≤ C * ‖a‖

end TiltedIsing.V2

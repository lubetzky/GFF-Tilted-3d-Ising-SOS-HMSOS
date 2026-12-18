-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryTest
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryAssembly
import Mathlib.Tactic

/-! # Low-field representative of the one-retained Wick subtraction -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The signed sum for a fixed retained jet word has a lattice representative
independent of the low-field test. The two hypotheses are the anchored
absolute masses of the contracted difference and of the sampled centered
term. The same representative works for all allowed adapted low fields
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_adaptedOutput_of_summable
    {ι : Type*} {n : ℕ} (D : AdaptedInfraredCutoffData) (j : ℕ)
    (y : ι → Fin n → ℤ × ℤ) (slot : Fin n) (source : ℤ × ℤ)
    (original centered : ι → ℂ) (weight : (Fin n → ℤ × ℤ) → ℝ)
    (hw : ∀ x, 1 ≤ weight x) :
    let K (t : ℤ × ℤ) :=
      shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement t)
    let update (i : ι) (t : ℤ × ℤ) := Function.update (y i) slot t
    let a (i : ι) := original i - centered i
    let sample (u : ι × (ℤ × ℤ)) :=
      centered u.1 * (K (y u.1 slot - u.2) - K (source - u.2))
    let A (i : ι) := weight (y i) * ‖a i‖
    let B (u : ι × (ℤ × ℤ)) := weight (update u.1 u.2) * ‖sample u‖
    Summable A → Summable B →
    ∃ W : (Fin n → ℤ × ℤ) → ℂ,
      (Summable (fun x => weight x * ‖W x‖) ∧
        (∑' x, weight x * ‖W x‖) ≤ (∑' i, A i) + (∑' u, B u)) ∧
      ∀ (α : Fin n → Fin 4) (m : Fin n → JetMultiIndex) {R : ℝ}
        (φ : (i : Fin n) → JetLowFunction R (α i)),
        R ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi →
        (∀ᵐ q ∂(φ slot).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
        let test (x : Fin n → ℤ × ℤ) := ∏ i, ((φ i).jet (m i)).value (jetShellSite (x i))
        HasSum (fun x => W x * test x)
          (∑' i, (original i * test (y i) - centered i * test (update i source))) := by
  intro K update a sample A B hA hB
  obtain ⟨hmass, htest⟩ := sourceRGRetainedHistory_outputKernel_of_summable
    y update a sample weight hw hA hB
  refine ⟨_, hmass, ?_⟩
  intro α m R φ hR hmargin hφ test
  let b := ∏ i, ∫ q, ‖((φ i).jet (m i)).density q‖ ∂((φ i).jet (m i)).spectralMeasure
  have hb : 0 ≤ b := Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have hbound (x : Fin n → ℤ × ℤ) : ‖test x‖ ≤ b := by
    rw [show test x = ∏ i, ((φ i).jet (m i)).value (jetShellSite (x i)) from rfl, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => ((φ i).jet (m i)).norm_value_le _)
  exact htest test hb hbound _ fun i =>
    sourceRGRetainedHistory_test_sub_eq_of_adaptedCutoff D j (y i) slot source α m φ hR
      hmargin hφ (original i) (centered i)

end TiltedIsing.Impl.RG

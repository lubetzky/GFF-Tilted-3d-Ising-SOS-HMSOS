-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRawMass
import Mathlib.Tactic

/-! # Transport the initial source degree reserve to the running space -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Multiplying each support coefficient by its degree weight and dividing
the running radius by that weight parameter gives the same ordered raw mass.
An injective ordered tuple has exactly its support cardinality many fields,
and repeated occurrences have zero signed coefficient (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_sourceRootedRawMass_degreeScale
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (κ ρ s : ℝ) {c : ℝ} (hc : 0 < c) :
    torusFirstTrees_sourceRootedRawMass E K p κ ρ s =
      torusFirstTrees_sourceRootedRawMass E (fun S => (c : ℂ) ^ S.card * K S) p κ (ρ / c) s := by
  classical
  unfold torusFirstTrees_sourceRootedRawMass
  apply tsum_congr
  intro k
  apply tsum_congr
  intro α
  apply tsum_congr
  intro x
  let n := 2 * k + 2
  let i : SourceRGRawSourceIndex := ⟨k, (fun j => (α j, JetMultiIndex.zero)), x⟩
  let y : Fin n → ℤ × ℤ := fun j => x j + (firstTreePlanarOccurrence E.val.1).2
  let v := initialEndpoint_originalTuple α y
  change ENNReal.ofReal (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i *
    ‖initialEndpoint_fermiKernel K p n α y‖) =
    ENNReal.ofReal (sourceRGRawAnchoredRemainderWeight 0 κ (ρ / c) s i *
      ‖initialEndpoint_fermiKernel (fun S => (c : ℂ) ^ S.card * K S) p n α y‖)
  rw [initialEndpoint_fermiKernel_norm, initialEndpoint_fermiKernel_norm]
  by_cases he : Function.Injective v
  · have hn : (Finset.univ.image v).card = n := by
      rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
    simp only [← show v = initialEndpoint_originalTuple α y from rfl, he, ite_true,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le, hn]
    congr 1
    have hpow : c ^ n * (ρ / c) ^ n = ρ ^ n := by
      rw [← mul_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
    have hdegree : ρ ^ n / (n.factorial : ℝ) =
        c ^ n * ((ρ / c) ^ n / (n.factorial : ℝ)) := by
      rw [← mul_div_assoc, hpow]
    simp only [sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight, sourceRGRawSourceWeight]
    change ρ ^ n / (n.factorial : ℝ) * _ * _ * _ * _ * _ =
      (ρ / c) ^ n / (n.factorial : ℝ) * _ * _ * _ * _ * (_ * _)
    rw [hdegree]
    ring
  · simp only [← show v = initialEndpoint_originalTuple α y from rfl, he, ite_false, mul_zero]

/-- A weighted first-step support estimate pays for a radius as large as
half the degree parameter. The spatial reserve and moment are unchanged
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_sourceRootedRawMass_le_of_degreeWeightedSupportMass
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    {κ ρ s b c : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ)
    (hρ : 0 ≤ ρ) (hc : 0 < c) (hρc : 2 * ρ ≤ c) (hb : κ * Real.sqrt s ≤ b) :
    let length (S : Finset FieldOccurrence) :=
      anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S)
    torusFirstTrees_sourceRootedRawMass E K p κ ρ s ≤
      ∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
        ENNReal.ofReal (‖K S.val‖ * c ^ S.val.card *
          ((1 + 2 * length S.val ^ 2) * Real.exp (b * length S.val))) := by
  intro length
  have hsmall : ρ / c ≤ 1 / 2 := (div_le_iff₀ hc).mpr (by linarith)
  rw [torusFirstTrees_sourceRootedRawMass_degreeScale E K p κ ρ s hc]
  refine (torusFirstTrees_sourceRootedRawMass_le_of_supportMass E _ p hs hs₁ hκ
    (div_nonneg hρ hc.le) hsmall hb).trans_eq ?_
  apply tsum_congr
  intro S
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_comm (c ^ S.val.card)]

end TiltedIsing.Impl.RG

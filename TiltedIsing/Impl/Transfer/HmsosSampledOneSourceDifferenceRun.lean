-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceRecenter
import Mathlib.Tactic

/-! # Propagating the source value envelope on the physical sampled recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- The centered finite-scale value bounds propagate on the actual
sampled source recursion under the ordinary shell estimates.
Differentiation gives the signed single-mark contraction and absolute
physical rows at every scale. The marked site and source degree weight
are common, and the auxiliary source radii may decrease with scale
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceRecursion_of_shellControls
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (h₀ : δ₀ 0 = fun _ _ _ => 0)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (u : ℤ × ℤ)
    (hζ : ∀ j, H.normalization j ≠ 0 ∧ ‖(H.normalization j)⁻¹‖ ≤ 2)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing D shells j) κ
      (infraredScale D.shell j) c₁ cΓ)
    (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hV : ∀ j, (sourceRGSourceFreeInput D shells H V₀ j).normAt κ ρ
      (infraredScale D.shell j) ≤ ENNReal.ofReal (x j))
    (hsmall : ∀ j, (c₁ / cΓ) * x j < 1 / 2)
    (hbase : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hself : ∀ j, Real.sqrt (‖(H.normalization j)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hbranch : ∀ j, Real.sqrt (‖(H.normalization j)⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
    let δ (j : ℕ) (t : ℂ) := sourceRGSourceFieldDifference D shells H V₀ δ₀ j (t • a)
    let U (j : ℕ) := sourceRGRawOneSource (sourceRGSourceFieldDifference D shells H V₀ δ₀ j) a
    let w (j : ℕ) := hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) u
    let DifferentiableRows (j : ℕ) := ∀ n α x, DifferentiableAt ℂ (fun t : ℂ => δ j t n α x) 0
    DifferentiableRows 0 →
    (∃ R > 0, HmsosSampledSourceValueEnvelope (δ 0) R (w 0)) →
    (∀ j, DifferentiableRows j ∧ ∃ R > 0, HmsosSampledSourceValueEnvelope (δ j) R (w j)) ∧
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j) ∧
    ∀ j n α, Summable (U j n α) := by
  intro δ U w DifferentiableRows hd₀ hv₀
  refine hmsosSampledSourceRecursion_of_weightedDifferenceMasses D shells H V₀ δ₀ a h₀
    hκ hρ u (fun j => (hζ j).2) hd₀ hv₀ ?_
  intro j R hR hd henv
  let V := sourceRGSourceFreeInput D shells H V₀ j
  let ζ := H.normalization j
  let s := infraredScale D.shell j
  let g := sourceRGPairing D shells j
  have hv : (V.recenterSource u).normAt κ ρ s ≤ ENNReal.ofReal (x j) := by
    rw [JetKernel.recenterSource_normAt]
    exact hV j
  have hzero : (fun t => sourceRGRawRecenter u (δ j t)) 0 = fun _ _ _ => 0 := by
    funext n α y
    simp only [sourceRGRawRecenter, δ, zero_smul, sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ h₀ j]
  obtain ⟨r, hr, hrR, ⟨B⟩⟩ := hmsosSampledSourceWeightedDifferenceMass_of_valueEnvelope
    (G j) hρ ζ (hζ j).1 (V.recenterSource u) (hx j) hv hbase (hsmall j) (hself j) (hbranch j)
    (fun t => sourceRGRawRecenter u (δ j t)) hzero hR
    (fun n α y => hd n α (fun l => y l + u)) (HmsosSampledSourceValueEnvelope.recenter henv)
  let P (t : ℂ) := sourceRGRawAdd V.value (δ j t)
  have B' : HmsosSampledSourceWeightedDifferenceMass g (fun t => sourceRGRawRecenter u (P t))
      (sourceRGRawRecenter u (U j)) r ζ (hmsosSampledSourceDiscWeight κ ρ (s / 2) 0) := B
  refine ⟨r, hr, hrR, ?_⟩
  dsimp only [w]
  rw [infraredScale_succ]
  exact B'.toPhysical u

end TiltedIsing.Impl.RG

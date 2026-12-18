-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepRunningSlices
public import TiltedIsing.Impl.RG.JetKernelLowEquivalence
import Mathlib.Tactic

/-!
# Low-form classes with the exact spectral region

The radius parameter permits using the existing finite spectral
carrier. An additional spectral support predicate records the
physical region itself, including the adapted ellipse at scale h.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- Equivalence of full low forms on fields with spectra in the
specified physical region, using a ball enclosing that region. -/
@[expose] def JetKernel.LowEquivalentOn
    {p : Fin 2 → ℝ × ℝ} (R : ℝ) (S : Set ℂ) (K L : JetKernel p) : Prop :=
  ∀ (n : ℕ) (φ : JetLowFamily R (n + 2)), φ.SummableFirst →
    (∀ i α, ∀ᵐ q ∂(φ i α).spectralMeasure, q ∈ S) →
    K.lowForm n φ = L.lowForm n φ

/-- Restrictions of the spectral region preserve equivalence. -/
theorem JetKernel.LowEquivalentOn.mono
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {S T : Set ℂ} {K L : JetKernel p}
    (h : K.LowEquivalentOn R T L) (hST : S ⊆ T) : K.LowEquivalentOn R S L := by
  intro n φ hφ hs
  exact h n φ hφ (fun i α => (hs i α).mono (fun _ hq => hST hq))

/-- On the circular region the exact-region relation is the original
low-form equivalence. -/
theorem JetKernel.lowEquivalentOn_closedBall_iff
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p} :
    K.LowEquivalentOn R (Metric.closedBall 0 R) L ↔ K.LowEquivalent R L := by
  constructor
  · intro h n φ hφ
    apply h n φ hφ
    intro i α
    filter_upwards [(φ i α).support] with q hq
    simpa using hq
  · intro h n φ hφ _
    exact h n φ hφ

/-- Exact-region equivalence supplies every circular low-form test
in an inner ball. This is the restriction needed for local jets at
the center of an adapted region. -/
theorem JetKernel.LowEquivalentOn.lowEquivalent_of_inner_ball
    {p : Fin 2 → ℝ × ℝ} {r R : ℝ} {S : Set ℂ} {K L : JetKernel p}
    (h : K.LowEquivalentOn R S L) (hr : r ≤ R)
    (hS : Metric.closedBall (0 : ℂ) r ⊆ S) : K.LowEquivalent r L := by
  intro n φ hφ
  let ψ : JetLowFamily R (n + 2) := fun i α => (φ i α).weaken hr
  have hv (i : Fin (n + 2)) (a : JetLeg) (x : ℤ × ℤ) :
      ψ.jetValue i a x = φ.jetValue i a x :=
    (φ i a.1).weaken_jet_value hr a.2 _
  have hs : ψ.SummableFirst := fun a => by simpa only [hv] using hφ a
  have hψ (i : Fin (n + 2)) (α : Fin 4) :
      ∀ᵐ q ∂(ψ i α).spectralMeasure, q ∈ S := by
    change ∀ᵐ q ∂(φ i α).spectralMeasure, q ∈ S
    filter_upwards [(φ i α).support] with q hq
    exact hS (by simpa using hq)
  simpa only [JetKernel.lowForm, hv] using h n ψ hs hψ

/-- The exact adapted low regions are nested in the infrared direction. -/
theorem jetAdaptedLowRegion_antitone (D : AdaptedInfraredCutoffData)
    {h k : ℕ} (hhk : h ≤ k) :
    jetAdaptedLowRegion D k ⊆ jetAdaptedLowRegion D h := by
  intro q hq
  exact hq.trans (mul_le_mul_of_nonneg_left
    (jetKernelOneStep_scale_antitone D.shell hhk) (by norm_num))

end TiltedIsing.Impl.RG

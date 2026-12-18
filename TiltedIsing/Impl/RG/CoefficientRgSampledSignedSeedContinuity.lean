-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import Mathlib.Tactic

/-! # Continuity of the physical lift of the moving signed series -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Lozenge
open scoped ENNReal

/-- A continuous signed first-step series gives continuous coefficients of
its actual physical Fermi split. The reflection and order sign are fixed
for each coefficient, and the momentum-dependent Fermi phase is retained
(§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgMovingFirstStep_jetKernel_continuous_of_signedCoefficients
    [LinearOrder FieldOccurrence] {X Y : Type*} [TopologicalSpace X]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {C : FirstStepFamilyConstants}
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (K : X → FirstStepFamilyData Y C) (y : X → Y) (a c r : {u : ℝ // 0 < u})
    (p : X → Fin 2 → ℝ × ℝ) (hp : ∀ w, Continuous fun x => p x w)
    (hSep : ∀ x w w', w ≠ w' → 2 * r.val < momentumTorusDistance (p x w) (p x w'))
    (hAnchor : ∀ x, anchoredKernelNorm (movingFirstStepSignedKernel split (K x) L packing 1 sites (y x))
      a c ≠ ⊤)
    (hSigned : ∀ S, Continuous fun x => movingFirstStepSignedKernel split (K x) L packing 1 sites (y x) S)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun x => (movingFirstStepPhysicalInteraction split L packing (K x) (y x) sites a c r
      (p x) (hSep x) (hAnchor x)).toJetKernel.value n l z := by
  classical
  let α : Fin n → Fin 4 := fun i => (l i).1
  let v := initialEndpoint_originalTuple α (fun i => -z i)
  have hphase : Continuous fun x => infraredFermiPhase (p x) α z := by
    unfold infraredFermiPhase
    apply Complex.continuous_exp.comp
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro i _
    apply Complex.continuous_ofReal.comp
    have h : Continuous fun x => infraredSignedMomentum (α i) (p x (infraredLabelFlavor (α i))) := by
      unfold infraredSignedMomentum
      split_ifs
      · exact hp _
      · exact (hp _).neg
    exact (h.fst.mul_const _).add (h.snd.mul_const _)
  let k (x : X) := movingFirstStepSignedKernel split (K x) L packing 1 sites (y x)
  have hKernel : Continuous fun x => initialEndpoint_orderedSupport (k x) v * infraredFermiPhase (p x) α z :=
    ((hSigned _).const_mul _).mul hphase
  by_cases h : 2 ≤ n ∧ ∀ i, (l i).2 = JetMultiIndex.zero
  · refine hKernel.congr fun x => ?_
    change _ = if 2 ≤ n ∧ ∀ i, (l i).2 = JetMultiIndex.zero then _ else 0
    rw [ite_eq_left h]
    rfl
  · simpa only [RenormalizedQuasiparticleInteraction.toJetKernel, h, ite_false] using
      (continuous_const : Continuous fun _ : X => (0 : ℂ))

/-- The mass, slope and initial quartic used by the matching solver use
one common spatial envelope, at the outer and half-chart readout scales
(§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgSampledInitialReadout_continuous_of_normBound
    {X : Type*} [TopologicalSpace X] (p : X → Fin 2 → ℝ × ℝ)
    (U : ∀ x, JetKernel (p x)) {κ ρ s B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : ∀ x, (U x).normAt κ ρ s ≤ ENNReal.ofReal B)
    (hU : ∀ n l z, Continuous fun x => (U x).value n l z) :
    (Continuous fun x => (U x).symbol 1 (jetQuadraticLabels 0) 0) ∧
    (Continuous fun x => ((U x).localReadout s |>.slope 0 0, (U x).localReadout s |>.slope 0 1)) ∧
    Continuous (fun x => ((U x).localReadout (s / 2)).quartic.re) := by
  have h (r : ℝ) (hr : 0 < r) := coefficientRgSampledReadout_continuous_of_normBound p U
    (fun _ => r) continuous_const (fun _ => hr) hκ hρ hs hB (fun n _ l z => hU (n + 1) l z.val)
  have hν := (continuous_apply (0 : Fin 2)).comp (h s hs).fst
  have hν' : Continuous fun x => (U x).symbol 1 (jetQuadraticLabels 0) 0 := by
    refine (hν.mul_const (s : ℂ)).congr ?_
    intro x
    change ((U x).symbol 1 (jetQuadraticLabels 0) 0 / (s : ℂ)) * (s : ℂ) = _
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hv := (continuous_apply (0 : Fin 2)).comp (h s hs).snd.fst
  exact ⟨hν', ((continuous_apply (0 : Fin 2)).comp hv).prodMk
    ((continuous_apply (1 : Fin 2)).comp hv), Complex.continuous_re.comp (h (s / 2) (half_pos hs)).snd.snd⟩

end TiltedIsing.Impl.RG

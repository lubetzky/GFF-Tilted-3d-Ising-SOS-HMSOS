-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3SignedContinuity
import all TiltedIsing.Impl.RG.CoefficientRgCompactPhysicalFirstReadouts
import Mathlib.Tactic

/-! # Full-scale first-step readouts on the C3 trial curve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51
open scoped ComplexConjugate ENNReal

/-- A marked first-step bound controls the full-scale signed endpoint and
its mass, slope and quartic readouts. The coefficients are tested on the
same moving chart used to construct the endpoint (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_c3TrialEndpoint_of_signedContinuity
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : C3FirstStepMember W support s b) (hs : s.val ≤ 1)
    (ε : ConditionalRGDegreeParameter) (a c : {x : ℝ // 0 < x}) (hc : 4 / ε.val ≤ c.val)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hWidth : 2 * κ * Real.sqrt s.val + a.val / 2 ≤ a.val) :
    ∃ A > (0 : ℝ),
    ∀ {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange},
    ∀ (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (sites : ℕ ≃ HexCoord),
      ∀ {X : Type} [TopologicalSpace X] (i : X → W.weights) (y : X → DressedSourceParameter s.val b),
      let D (x : X) := P.O (i x) (y x)
      let K (x : X) := movingFirstStepSignedKernel Q (P.K (i x)) P.packingSize
        (P.packing (i x)) 1 sites (y x)
      (∀ S, Continuous fun x => K x S) → (∀ w, Continuous fun x => (D x).shell.p w) →
      ∀ d : ℝ, 0 ≤ d →
      (∀ x, firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K (i x)) P.packingSize
        (P.packing (i x)) sites (y x)) a c 0 ≤ ENNReal.ofReal d) →
      ∃ (hp : ∀ x w w', w ≠ w' → 2 * s.val < momentumTorusDistance ((D x).shell.p w) ((D x).shell.p w'))
        (hK : ∀ x, anchoredKernelNorm (K x) a c ≠ ⊤),
        let E (x : X) := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing (i x))
          (P.K (i x)) (y x) sites a c s (D x).shell.p (hp x) (hK x)
        let U (x : X) := (E x).toJetKernel
        let σ (x : X) := (U x).symbol 1 (jetQuadraticLabels 0) 0
        let g (x : X) := ((U x).localReadout s.val |>.slope 0 0,
          (U x).localReadout s.val |>.slope 0 1)
        let t (x : X) := ((U x).localReadout (s.val / 2)).quartic.re
        (∀ x, CoefficientRgMovingEndpointBoundsAt (E x) ε s ⟨κ, hκ⟩ ρ (A * d)) ∧
        (∀ x, (U x).PhysicalReal ∧ CriticalLocalCoefficientsReal ((U x).localReadout (s.val / 2))) ∧
        Continuous σ ∧ Continuous g ∧ Continuous t ∧
        (∀ x, s.val⁻¹ * ‖σ x‖ + ‖g x‖ ≤ A * d ∧ |t x| ≤ A * d) := by
  obtain ⟨B, hB, hread⟩ := movingFirstStep_matchingReadout_of_anchoredNorm a c
  obtain ⟨T, hT, hquartic⟩ := movingFirstStep_quarticReadout_of_anchoredNorm a c
  let η := a.val / 2
  let N := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹
  let J := (s.val⁻¹ + 1) * B
  let A := max N (max J T)
  refine ⟨A, (show 0 < N by dsimp only [N, η]; positivity [s.property]).trans_le (le_max_left ..), ?_⟩
  intro F β hβ ξ hξ Q sites X _ i y D K hCont hPoints d hd hmark
  have hbound (x : X) : anchoredKernelNorm (K x) a c ≤ ENNReal.ofReal d := by
    have h := hmark x
    rw [firstBulkSourceMarkedNorm_zero, show
      (fun S => movingFirstStepBulkKernel Q (P.K (i x)) P.packingSize (P.packing (i x))
        sites (y x) S 0) = K x from
      funext (movingFirstStepBulkKernel_zero_index Q (P.K (i x)) P.packingSize
        (P.packing (i x)) sites (y x))] at h
    exact h
  have hp (x : X) (w w' : Fin 2) (hne : w ≠ w') :
      2 * s.val < momentumTorusDistance ((D x).shell.p w) ((D x).shell.p w') := by
    have hsep := (D x).shell.zero_separation
    rw [show (D x).shell.dStar = s from (P.chart (i x) (y x)).1] at hsep
    have hsmall : 2 * s.val < 8 * s.val := by linarith [s.property]
    fin_cases w <;> fin_cases w'
    · exact (hne rfl).elim
    · exact hsmall.trans hsep
    · exact hsmall.trans (by rwa [momentumTorusDistance_comm])
    · exact (hne rfl).elim
  let hK (x : X) := ((hbound x).trans_lt ENNReal.ofReal_lt_top).ne
  let E (x : X) := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing (i x))
    (P.K (i x)) (y x) sites a c s (D x).shell.p (hp x) (hK x)
  have hE (x : X) n α z : (E x).lattice.coefficient n α z =
      initialEndpoint_orderedSupport (K x) (initialEndpoint_originalTuple α (fun j => -z j)) := rfl
  have hreal (x : X) (I : Finset FieldOccurrence) : conj (K x I) = K x I := by
    apply movingFirstStepSignedKernel_real_of_kernels Q (P.K (i x)) (y x)
    · intro z
      rw [P.covariance_eq]
      apply witnessedKasteleynFastKernel_real (i x).val (P.fast (i x)) _ (y x) z
      intro y'
      funext k
      change (P.source (i x)).toDressedDispersionSourceData.chart.D.μ (physicalPlaneToComplex k) = _
      rw [P.source_eq]
      exact kasteleynBareDispersion_plane _ _
    · intro z
      rw [(P.K (i x)).external_fourier, funext (P.external_eq (i x) (y x))]
      exact movingFirstStepExternalKernel_real (i x).val
        (by positivity [P.C.scale_pos]) (by rw [P.scale_eq]; exact P.small (i x)) z
  obtain ⟨hσ, hg, hsmall⟩ := hread E K hE hCont (hPoints 0) d hd hbound s.val s.property
  obtain ⟨ht, htSmall⟩ := hquartic K (fun x w => -(D x).shell.p w) hCont
    (fun w => (hPoints w).neg) d hd hbound
  have hq (x : X) := movingFirstStep_quarticReadout_eq_of_reflectedLattice (E x) (K x) (hE x)
  refine ⟨hp, hK, ?_, ?_, hσ, hg, Complex.continuous_re.comp (ht.congr fun x => (hq x).symm), ?_⟩
  · intro x
    have h := coefficientRgMovingEndpointBoundsAt_of_anchored (E x) (K x) (hE x)
      a c ε s ⟨κ, hκ⟩ η ρ d hs (half_pos a.property) hWidth hc hρ.le hρε (hbound x)
    have hNA : N * d ≤ A * d := mul_le_mul_of_nonneg_right (le_max_left ..) hd
    exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal hNA), h.2.1.trans (ENNReal.ofReal_le_ofReal hNA), h.2.2⟩
  · intro x
    have hv := movingFirstStep_physicalReal_of_signedCoefficients (E x) (K x) (hE x)
      (hreal x) (D x).opposite_zeros
    exact ⟨hv, hv.localReadout _⟩
  · intro x
    refine ⟨(hsmall x).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left J T).trans (le_max_right N _)) hd
    · change |((E x).toJetKernel.symbol 3 id 0).re| ≤ _
      rw [hq x]
      exact (Complex.abs_re_le_norm _).trans ((htSmall x).trans
        (mul_le_mul_of_nonneg_right ((le_max_right J T).trans (le_max_right N _)) hd))

end TiltedIsing.Impl.RG.Packet3

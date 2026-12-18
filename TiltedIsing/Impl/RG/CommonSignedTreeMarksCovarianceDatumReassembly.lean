-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCovarianceExteriorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorDerivative

import Mathlib.Tactic

/-! # Signed covariance reassembly at a canonical datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

private theorem balanced_comp_perm {n : ℕ} (a : Fin n → Fin 4)
    (π : Equiv.Perm (Fin n)) :
    InfraredBalancedLabels (a ∘ π) ↔ InfraredBalancedLabels a := by
  unfold InfraredBalancedLabels
  simp only [Finset.card_filter, Function.comp_apply]
  rw [Equiv.sum_comp π (fun i => if (a i).val % 2 = 0 then (1 : ℕ) else 0),
    Equiv.sum_comp π (fun i => if (a i).val % 2 = 1 then (1 : ℕ) else 0)]

private theorem wickMarkedRoot_ne_degree {p : Fin 2 → ℝ × ℝ} {r q m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (w : WickMarkedRootIndex a)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (hne : n ≠ m) :
    (wickMarkedRoot g dg s ζ a mask K w).value n α x = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    cases n with
    | zero => exact (wickMarkedRoot g dg s ζ a mask K w).support _ _ (by omega) _
    | succ n =>
      have hnm : ¬ n = m := by omega
      unfold wickMarkedRoot wickMarkedCoefficientKernel
      change (jetAntisymmetrize (jetRestoreRelative p _)) (n + 1) α x = _
      simp [jetAntisymmetrize, jetRestoreRelative, hnm]

private theorem wickMarkedRoot_sum_at_external
    {p : Fin 2 → ℝ × ℝ} {r q m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
    {g dg : JetKernelOneStepPairingData p} {κ b s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s c₁' cΓ') (hb : 0 < b) (ζ : ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (hdeg : ∀ i, 2 ≤ (a.words i).length)
    (pin : Fin m) (hpin₀ : pin.val = 0)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (α : Fin m → JetLeg) (x : Fin m → Pt)
    (hα : 2 ≤ m ∧ Even m ∧ InfraredBalancedLabels (fun i => (α i).1)) :
    (∑' w : WickMarkedRootIndex a, (wickMarkedRoot g dg s ζ a mask K w).value m α x) =
      ζ⁻¹ ^ (m / 2) * ((r + 1).factorial : ℂ)⁻¹ *
        jetKernelOneStepAlternating (fun l y =>
          let c := (((2 * cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder l
          let A := jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul 1)
          let G := jetKernelOneStepUnitPairing s (2 * cΓ) g.value
          let dG := jetKernelOneStepUnitPairing s (2 * cΓ) dg.value
          renormalizedLatticeCharacter (jetWordMomentum p l) (y pin) *
            ((c⁻¹ * jetKernelOneStepDatumNormalization a) *
              ∑' u : Fin (q + q) → JetLeg × Pt, jetWickCompleteSignedMarks a G dG A
                (jetKernelOneStepOccurrences u l (fun i => y i - y pin)))) α x := by
  cases m with
  | zero => omega
  | succ m =>
    have he : pin = 0 := Fin.ext hpin₀
    subst pin
    rw [wickMarkedRoot_sum_eq_physicalMarks_of_finiteAt a S T hb ζ mask K hK hdeg root pivot
      hpin α x (fun π => ⟨hα.1, hα.2.1, (balanced_comp_perm _ π).mpr hα.2.2⟩)]
    let e := ζ⁻¹ ^ ((m + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹
    let F (l : Fin (m + 1) → JetLeg) (y : Fin (m + 1) → Pt) :=
      let c := (((2 * cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder l
      let A := jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul 1)
      let G := jetKernelOneStepUnitPairing s (2 * cΓ) g.value
      let dG := jetKernelOneStepUnitPairing s (2 * cΓ) dg.value
      renormalizedLatticeCharacter (jetWordMomentum p l) (y 0) *
        ((c⁻¹ * jetKernelOneStepDatumNormalization a) *
          ∑' u : Fin (q + q) → JetLeg × Pt, jetWickCompleteSignedMarks a G dG A
            (jetKernelOneStepOccurrences u l (fun i => y i - y 0)))
    let f := ((m + 1).factorial : ℂ)⁻¹
    change f * (∑ π : Equiv.Perm (Fin (m + 1)),
      (Equiv.Perm.sign π : ℂ) * (e * F (α ∘ π) (x ∘ π))) =
      e * (f * ∑ π : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign π : ℂ) * F (α ∘ π) (x ∘ π))
    rw [mul_left_comm e f]
    apply congrArg (f * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun π _ => mul_left_comm _ _ _)

/-- At a single canonical datum the actual marked line and cofactor roots
reassemble to the production covariance differential in the outgoing units.
The identity includes the exterior permutation average and sibling factorial.
The divisor is the prescribed incoming one, as in §5.4.1 [`sec:infrared-scales`]. -/
theorem wickMarkedRoot_sum_eq_signedCovarianceDatumCoefficient
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    {g dg : JetKernelOneStepPairingData p} {κ b s c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hb : 0 < b) (ζ : ℂ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑' w : WickMarkedRootIndex a.family,
      (wickMarkedRoot g dg s ζ a.family a.mask K w).value n α x) =
      ζ⁻¹ ^ (n / 2) * signedCovarianceDatumCoefficient a g dg s cΓ K n α x := by
  by_cases hs : 2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (α i).1)
  · by_cases hn : n = a.external
    · subst n
      let pin : Fin a.external := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) a.nonconstant⟩
      obtain ⟨root, pivot, hpin⟩ := a.retained_pivot_exists pin
      have hdeg i : 2 ≤ (a.family.words i).length := by rw [a.length]; omega
      refine (wickMarkedRoot_sum_at_external (q := a.pairs) (m := a.external) a.family S T
        hb ζ a.mask K hK hdeg pin rfl root pivot hpin α x hs).trans ?_
      simp only [signedCovarianceDatumCoefficient, dite_true, Fin.cast_refl, Function.comp_id]
      conv_rhs => rw [← mul_assoc]
      unfold physicalNormalizedContractionMarks
      rfl
    · simp only [signedCovarianceDatumCoefficient, dite_eq_right hn, mul_zero]
      simp only [wickMarkedRoot_ne_degree a.family g dg s ζ a.mask K _ n α x hn, tsum_zero]
  · have hcov := normalizedDatum_hasDerivAt_signedCovarianceCoefficient a g dg κ b s c₁ cΓ d
      S T hd hb K hK n α x
    have hz (θ : ℂ) := (jetPropagatorMarkNormalizedDatum a g dg K 1 θ).support n α hs x
    have hzero : signedCovarianceDatumCoefficient a g dg s cΓ K n α x = 0 :=
      hcov.unique ((hasDerivAt_const (x := (0 : ℂ)) (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ => hz θ))
    rw [hzero, mul_zero]
    have hw (w : WickMarkedRootIndex a.family) :=
      (wickMarkedRoot g dg s ζ a.family a.mask K w).support n α hs x
    simp only [hw, tsum_zero]

end TiltedIsing.Impl.RG.Packet3

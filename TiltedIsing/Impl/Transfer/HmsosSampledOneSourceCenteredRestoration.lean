-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeStep
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceProjectionTransport
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import Mathlib.Tactic

/-! # Restoring the source contact within the marked chart -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The correction at the marked origin preserves the exterior sign
and the charge restriction of the representative, since the
zero-momentum sums obey the same exterior identities. -/
theorem sourceRGRawRestoreMarkedRepresentative_exteriorField_at_zero
    (U W : SourceRGRawKernel) (hU : SourceRGRawExteriorField U) (hW : SourceRGRawExteriorField W) :
    SourceRGRawExteriorField (sourceRGRawRestoreMarkedRepresentative 0 U W) := by
  refine ⟨?_, ?_⟩
  · intro n α x π
    have hj : jetWordOrder (α ∘ π) = jetWordOrder α :=
      Equiv.sum_comp π (fun i => (α i).2.order)
    have hx : x ∘ π = (fun _ => (0 : ℤ × ℤ)) ↔ x = fun _ => 0 := by
      constructor
      · intro h
        funext i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (π.symm i)
      · rintro rfl
        rfl
    have hsum (K : SourceRGRawKernel) (hK : SourceRGRawExteriorField K) :
        (∑' y, K n (α ∘ π) y) = (Equiv.Perm.sign π : ℂ) * ∑' y, K n α y := by
      let e : (Fin n → ℤ × ℤ) ≃ (Fin n → ℤ × ℤ) :=
        Equiv.arrowCongr π.symm (Equiv.refl _)
      have he (y : Fin n → ℤ × ℤ) : e y = y ∘ π := by
        funext i
        simp [e]
      rw [← e.tsum_eq (K n (α ∘ π))]
      simp_rw [he, hK.1 n α _ π, tsum_mul_left]
    simp only [sourceRGRawRestoreMarkedRepresentative, sub_zero, hj, hx, hW.1 n α x π,
      hsum U hU, hsum W hW]
    split <;> ring
  · intro n α x h
    simp only [sourceRGRawRestoreMarkedRepresentative, hU.2 n α _ h, hW.2 n α _ h,
      tsum_zero, sub_zero, ite_self, zero_add]

/-- An adapted centered representative can be restored to a full
incoming representative on the same chart. Restoring the local
readout has zero cost in every weighted coordinate
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem hmsosSampledSourceCenteredPairingAt_restoreFull
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U W : SourceRGRawKernel)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2)
    (hU : ∀ k α, Summable (U (2 * k + 2) α))
    (hpair : HmsosSampledSourceCenteredPairingAt D j U W) :
    let V := sourceRGRawRestoreMarkedRepresentative 0 U W
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      V (2 * i.1 + 2) i.2.1 i.2.2) ∧
    sourceRGRawBilinearReadout U = sourceRGRawBilinearReadout V ∧
    ∀ n, 2 ≤ n → Even n → ∀ {R : ℝ} (φ : JetLowFamily R n), R ≤ Real.pi →
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, V n α x * ∏ l, φ.jetValue l (α l) (x l) := by
  intro V
  have hp := sourceRGRawRestoreMarkedRepresentative_fullLowPairing_of_centeredPairing
    D j 0 U W hκ hρ v hv hU
      (by
        intro k R φ hR hφ
        simpa only [add_zero] using hpair k φ hR hφ)
  refine ⟨?_, ?_, hp⟩
  · intro i
    have h := sourceRGRawRestoreMarkedRepresentative_weightedCoordinate
      (0 : ℤ × ℤ) U W κ ρ (infraredScale D.shell j) i
    simpa only [add_zero] using (hv i).trans h.symm
  · have h₀ : (0 : ℂ) ∈ jetAdaptedLowRegion D j := by
      have hs : 0 ≤ infraredScale D.shell j := div_nonneg D.shell.dStar.property.le (by positivity)
      change momentumNorm (D.A (0 : ℝ × ℝ)) ≤ _
      rw [map_zero]
      simpa [momentumNorm] using (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hs)
    exact sourceRGRawBilinearReadout_eq_of_fullLowPairing U V Real.pi_pos.le h₀
      (fun φ hφ => hp 2 le_rfl (by decide) φ le_rfl hφ)

end TiltedIsing.Impl.RG

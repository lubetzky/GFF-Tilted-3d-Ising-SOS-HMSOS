-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeStep
import Mathlib.Tactic

/-! # Summation of paired signed outgoing terms -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Pairing equality of the individual outgoing terms survives their
signed sum, provided the tested position and term indices have
joint absolute mass on both sides. This retains the same adapted
test region through the rearrangement (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceCenteredPairingAt_tsum_of_jointRows
    {A : Type*} (D : AdaptedInfraredCutoffData) (j : ℕ)
    (U W : A → SourceRGRawKernel)
    (hPair : ∀ a, HmsosSampledSourceCenteredPairingAt D j (U a) (W a))
    (hMass : ∀ (k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      ∀ α : Fin (2 * k + 2) → JetLeg,
        let ψ := sourceRGRawOutgoingLowTest φ
        Summable (fun z : (Fin (2 * k + 2) → ℤ × ℤ) × A =>
          ‖U z.2 (2 * k + 2) α z.1 * ψ α z.1‖) ∧
        Summable (fun z : (Fin (2 * k + 2) → ℤ × ℤ) × A =>
          ‖W z.2 (2 * k + 2) α z.1 * ψ α z.1‖)) :
    HmsosSampledSourceCenteredPairingAt D j
      (fun n α x => ∑' a, U a n α x) (fun n α x => ∑' a, W a n α x) := by
  intro k R φ hR hφ ψ
  let X := Fin (2 * k + 2) → ℤ × ℤ
  let L := Fin (2 * k + 2) → JetLeg
  let F (K : A → SourceRGRawKernel) (α : L) (z : X × A) :=
    K z.2 (2 * k + 2) α z.1 * ψ α z.1
  have hswap (K : A → SourceRGRawKernel) (α : L)
      (hK : Summable fun z => ‖F K α z‖) :
      Summable (fun x : X => (∑' a, K a (2 * k + 2) α x) * ψ α x) ∧
      (∑' x : X, (∑' a, K a (2 * k + 2) α x) * ψ α x) =
        ∑' a, ∑' x : X, F K α (x, a) := by
    have hrow (x : X) : (∑' a, F K α (x, a)) = (∑' a, K a (2 * k + 2) α x) * ψ α x := by
      change (∑' a, K a (2 * k + 2) α x * ψ α x) = _
      exact tsum_mul_right
    refine ⟨hK.of_norm.prod.congr hrow, ?_⟩
    simp_rw [← hrow]
    calc
      _ = ∑' z : X × A, F K α z := hK.of_norm.tsum_prod.symm
      _ = ∑' z : A × X, F K α (z.2, z.1) := ((Equiv.prodComm A X).tsum_eq (F K α)).symm
      _ = _ := hK.of_norm.prod_symm.tsum_prod
  have hm : ∀ α : L, Summable (fun z => ‖F U α z‖) ∧ Summable (fun z => ‖F W α z‖) :=
    hMass k φ hR hφ
  refine ⟨fun α => ⟨(hswap U α (hm α).1).1, (hswap W α (hm α).2).1⟩, ?_⟩
  have hf (K : A → SourceRGRawKernel) (hK : ∀ α : L, Summable (fun z => ‖F K α z‖)) :
      (∑ α : L, ∑' x : X, (∑' a, K a (2 * k + 2) α x) * ψ α x) =
        ∑' a, ∑ α : L, ∑' x : X, F K α (x, a) := by
    simp_rw [fun α => (hswap K α (hK α)).2]
    rw [Summable.tsum_finsetSum]
    exact fun α _ => (hK α).of_norm.prod_symm.prod
  rw [hf U (fun α => (hm α).1), hf W (fun α => (hm α).2)]
  exact tsum_congr fun a => (hPair a k φ hR hφ).2

end TiltedIsing.Impl.RG

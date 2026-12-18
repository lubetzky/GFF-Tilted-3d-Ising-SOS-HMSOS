-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingRawReadout
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingPairingSum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticDatumPairing
import Mathlib.Tactic

/-! # Pairing of an outgoing column with the physical marked branch -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- A product low test and its subtracted contact have a common uniform bound. -/
theorem sourceRGRawOutgoingLowTest_bounded {k : ℕ} {R : ℝ}
    (φ : JetLowFamily R (2 * k + 2)) (α : Fin (2 * k + 2) → JetLeg) :
    ∃ b ≥ 0, ∀ x, ‖sourceRGRawOutgoingLowTest φ α x‖ ≤ b := by
  let E (l : Fin (2 * k + 2)) :=
    ∫ q, ‖((φ l (α l).1).jet (α l).2).density q‖
      ∂((φ l (α l).1).jet (α l).2).spectralMeasure
  let A := ∏ l, E l
  have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hprod (x : Fin (2 * k + 2) → ℤ × ℤ) : ‖∏ l, φ.jetValue l (α l) (x l)‖ ≤ A := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun l _ => ((φ l (α l).1).jet (α l).2).norm_value_le _)
  refine ⟨A + A, add_nonneg hA hA, fun x => ?_⟩
  unfold sourceRGRawOutgoingLowTest
  split
  · exact (norm_sub_le _ _).trans (add_le_add (hprod x) (hprod 0))
  · rw [sub_zero]
    exact (hprod x).trans (le_add_of_nonneg_right hA)

/-- At half scale, absolute weighted mass bounds every unweighted
positive even row after accounting for its single contact. -/
theorem sourceRGRawOutgoingRows_summable_of_weightedMass
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (W : SourceRGRawKernel)
    (h : Summable (fun i : SourceRGRawSourceIndex =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i * ‖W (2 * i.1 + 2) i.2.1 i.2.2‖))
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) :
    Summable (W (2 * k + 2) α) := by
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
  let f (i : SourceRGRawSourceIndex) := (w i : ℂ) * W (2 * i.1 + 2) i.2.1 i.2.2
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hf : Summable (fun i => ‖f i‖) := h.congr fun i => by
    rw [show ‖f i‖ = ‖(w i : ℂ)‖ * ‖W (2 * i.1 + 2) i.2.1 i.2.2‖ from norm_mul _ _,
      Complex.norm_real, Real.norm_of_nonneg (hw i)]
  let v : SourceRGRawSourceSpace := ⟨f, memℓp_gen (by simpa using hf)⟩
  exact (sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ (half_pos hs) W v
    (fun _ => rfl) k α).of_norm

/-- Absolute outgoing mass and the tested identities of the individual
signed data identify the low-field tests of the whole outgoing column.
The same sum determines its weighted coordinates
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOutgoingColumnPairing_of_activeRepresentatives
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (g : JetKernelOneStepPairingData D.shell.p) (ζ : ℂ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (V U : SourceRGRawKernel) :
    let A := SourceRGRawActiveOutgoingDatum
    let s := infraredScale D.shell j
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V U
    let B := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V U)
    ∀ W : A → SourceRGRawKernel,
      (∀ a, HmsosSampledSourceCenteredPairingAt D (j + 1) (C a) (W a)) →
      Summable (fun z : SourceRGRawSourceIndex × A =>
        w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) →
      Summable (fun z : SourceRGRawSourceIndex × A =>
        w z.1 * ‖W z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) →
      ∀ v : SourceRGRawSourceSpace,
        (∀ i, v i = ∑' a, (w i : ℂ) * W a (2 * i.1 + 2) i.2.1 i.2.2) →
        let Q : SourceRGRawKernel := fun n α x => ∑' a, W a n α x
        HmsosSampledSourceCenteredPairingAt D (j + 1) B Q ∧
          ∀ i, v i = (w i : ℂ) * Q (2 * i.1 + 2) i.2.1 i.2.2 := by
  intro A s w C B W hPair hC hW v hv Q
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hMass (K : A → SourceRGRawKernel)
      (hK : Summable (fun z : SourceRGRawSourceIndex × A =>
        w z.1 * ‖K z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖))
      (k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)) (α : Fin (2 * k + 2) → JetLeg) :=
    sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ hρ hs
      (fun (i : SourceRGRawSourceIndex) (a : A) => K a (2 * i.1 + 2) i.2.1 i.2.2) hK k φ α
  have hSum := hmsosSampledSourceCenteredPairingAt_tsum_of_jointRows D (j + 1) C W hPair
    (fun k _ φ _ _ α => ⟨(hMass C hC k φ α).1, (hMass W hW k φ α).1⟩)
  refine ⟨?_, fun i => (hv i).trans tsum_mul_left⟩
  intro k R φ hR hφ ψ
  have hB (α : Fin (2 * k + 2) → JetLeg) :
      Summable (fun x => B (2 * k + 2) α x * ψ α x) ∧
        (∑' x, B (2 * k + 2) α x * ψ α x) = ∑' a, ∑' x, C a (2 * k + 2) α x * ψ α x := by
    obtain ⟨b, hb, htest⟩ := sourceRGRawOutgoingLowTest_bounded φ α
    exact hmsosSampledOneSourceOutgoingBranching_test_eq_of_activeMass
      g ζ hκ hρ hs V U k α (ψ α) hb htest
      (fun h => by simp [ψ, sourceRGRawOutgoingLowTest, h]) hC
  obtain ⟨hsum, heq⟩ := hSum k φ hR hφ
  refine ⟨fun α => ⟨(hB α).1, (hsum α).2⟩, ?_⟩
  exact (Finset.sum_congr rfl (fun α _ => (hB α).2.trans (hMass C hC k φ α).2.symm)).trans heq

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnSum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingState
import Mathlib.Tactic

/-! # One representative for a signed sum of outgoing columns -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The sum of the chosen outgoing representatives has the same
weighted coordinates as the column operator and the same adapted
tests as the raw signed sum. Both series use the centered test at
the marked origin (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOutgoingRepresentativeSum_of_columns
    {I : Type*} (D : AdaptedInfraredCutoffData) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (U : SourceRGRawKernel) (B W : I → SourceRGRawKernel)
    (col : I → SourceRGRawSourceSpace) (v : SourceRGRawSourceSpace)
    (hc : Summable (fun a => ‖col a‖)) (hv : HasSum col v)
    (hp : ∀ a, HmsosSampledSourceCenteredPairingAt D (j + 1) (B a) (W a)) :
    let s := infraredScale D.shell j
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let c (K : SourceRGRawKernel) (i : SourceRGRawSourceIndex) := K (2 * i.1 + 2) i.2.1 i.2.2
    (∀ a i, col a i = (w i : ℂ) * c (W a) i) →
    Summable (fun z : SourceRGRawSourceIndex × I => ‖(w z.1 : ℂ) * c (B z.2) z.1‖) →
    (∀ i, (w i : ℂ) * c U i = ∑' a, (w i : ℂ) * c (B a) i) →
    let R : SourceRGRawKernel := fun n α x => ∑' a, W a n α x
    HmsosSampledSourceCenteredPairingAt D (j + 1) U R ∧
      ∀ i, v i = (w i : ℂ) * c R i := by
  intro s w c hc' hB hU R
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hB' : Summable (fun z : SourceRGRawSourceIndex × I => w z.1 * ‖c (B z.2) z.1‖) :=
    hB.congr (fun z => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw z.1)])
  let A : SourceRGRawKernel := fun n α x => ∑' a, B a n α x
  obtain ⟨rawV, -, hrawV⟩ := hmsosSampledSourceOutgoingState_of_coordinateMass
    (fun a i => (w i : ℂ) * c (B a) i) hB.prod_symm
  have hA (i : SourceRGRawSourceIndex) : rawV i = (w i : ℂ) * c A i :=
    (hrawV i).trans tsum_mul_left
  have hU' (i : SourceRGRawSourceIndex) : rawV i = (w i : ℂ) * c U i := (hrawV i).trans (hU i).symm
  obtain ⟨hR, htest⟩ := sourceRGRawOutgoingLowTest_of_summedColumns
    hκ hρ (half_pos hs) W col hc' v hc hv
  have hpair : HmsosSampledSourceCenteredPairingAt D (j + 1) A R := by
    apply hmsosSampledSourceCenteredPairingAt_tsum_of_jointRows D (j + 1) B W hp
    intro k T φ _ _ α
    refine ⟨?_, (htest k φ α).1⟩
    exact (sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ hρ hs
      (fun i a => c (B a) i) hB' k φ α).1
  refine ⟨?_, hR⟩
  intro k T φ hT hφ
  obtain ⟨h₀, e₀⟩ := sourceRGRawOutgoingLowTest_pairing_of_weightedCoordinates
    hκ hρ (half_pos hs) U A rawV hU' hA k φ
  obtain ⟨h₁, e₁⟩ := hpair k φ hT hφ
  exact ⟨fun α => ⟨(h₀ α).1, (h₁ α).2⟩, e₀.trans e₁⟩

end TiltedIsing.Impl.RG

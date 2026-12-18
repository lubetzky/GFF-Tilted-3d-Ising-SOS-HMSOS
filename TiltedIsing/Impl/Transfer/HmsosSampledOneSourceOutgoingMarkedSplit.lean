-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnSum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalContactAction
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningBranchProjection
import Mathlib.Tactic

/-! # Normal summation of the ordered contacts and centered marked columns -/

public section

namespace TiltedIsing.Impl.RG

/-- The marked input of each outgoing branch column on the centered
chart, with its signed physical coefficient already attached. -/
@[expose] noncomputable def hmsosSampledSourceOutgoingMarkedColumn
    (κ ρ s : ℝ) (Γ : Fin 2 → Fin 2 → ℂ) (v : SourceRGRawSourceSpace) :
    HmsosSampledSourceContactIndex ⊕ SourceRGRawSourceIndex → SourceRGRawKernel :=
  Sum.elim (sourceRGRawOrderedSourceContact Γ)
    (fun i n α x => v i *
      sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) n α x)

set_option backward.isDefEq.respectTransparency false in
/-- The exact weighted branch of the restored incoming representative
is the normally summed branch of its contacts and centered columns.
The ordinary endpoint and both scales are shared by the two sums
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOutgoingMarkedSplit_of_weightedCoordinates
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hW : SourceRGRawExteriorField W)
    (hWdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0) :
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let Γ := sourceRGRawBilinearReadout W
    let Y := hmsosSampledSourceOutgoingMarkedColumn κ ρ s Γ v
    let B (U : SourceRGRawKernel) := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U)
    let wt := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    ∀ (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
      (hV : V.FiniteAt κ ρ s) (hVbound : (V.normAt κ ρ s).toReal ≤ M * O.dBeta),
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    Summable (fun z : (HmsosSampledSourceContactIndex ⊕ SourceRGRawSourceIndex) ×
      (Σ t : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber t) =>
      ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value (Y z.1) z.2‖) ∧
    (Summable (fun z : SourceRGRawSourceIndex × (HmsosSampledSourceContactIndex ⊕ SourceRGRawSourceIndex) =>
      ‖(wt z.1 : ℂ) * B (Y z.2) (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) ∧
    ∀ i, (wt i : ℂ) * B W (2 * i.1 + 2) i.2.1 i.2.2 =
      ∑' a, (wt i : ℂ) * B (Y a) (2 * i.1 + 2) i.2.1 i.2.2) := by
  intro s V ζ g Γ Y B wt G hs hV hVbound hv
  let I := HmsosSampledSourceContactIndex ⊕ SourceRGRawSourceIndex
  let X := HmsosSampledSourceCoefficient
  let R := sourceRGRawMarginalRemainder W
  let w := hmsosSampledSourceDiscWeight κ ρ s 0
  let L : Option HmsosSampledSourceContactIndex → SourceRGRawKernel :=
    fun t => t.elim R (sourceRGRawOrderedSourceContact Γ)
  have hdc (z : X) : 0 ≤ w z := by
    unfold w hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  let f (z : I × X) := w z.2 * ‖Y z.1 z.2.1 z.2.2.1 z.2.2.2‖
  have hY : Summable f := by
    refine (summable_prod_of_nonneg (fun z => mul_nonneg (hdc z.2) (norm_nonneg _))).mpr ⟨?_, ?_⟩
    · intro a
      cases a with
      | inl t => exact sourceRGRawOrderedSourceContact_discMass κ ρ s Γ t
      | inr i =>
        exact (hmsosSampledSourceCenteredColumns_fullDiscMass_of_weightedCoordinates
          hκ.le hρ G.scale_pos W v hv).prod_factor i
    · apply Summable.sum
      · exact Summable.of_finite
      · exact (hmsosSampledSourceCenteredColumns_fullDiscMass_of_weightedCoordinates
          hκ.le hρ G.scale_pos W v hv).prod
  have hL (t : Option HmsosSampledSourceContactIndex) :
      Summable (fun z : X => w z * ‖L t z.1 z.2.1 z.2.2‖) := by
    cases t with
    | none =>
      apply hmsosSampledSourceFullDiscMass_of_weightedCoordinates hρ G.scale_pos R v
      · intro n hn α x
        have hne := hn 0
        simp only [R, sourceRGRawMarginalRemainder, hne, false_and, ite_false, sub_zero,
          hWdeg n hn α x]
      · exact fun i => (hv i).trans (sourceRGRawMarginalRemainder_anchoredCoordinate W 0 κ ρ s i).symm
    | some t => exact sourceRGRawOrderedSourceContact_discMass κ ρ s Γ t
  have hsplit : W = fun n α x => ∑ t, L t n α x := by
    funext n α x
    simp only [Fintype.sum_option, L, Option.elim, sourceRGRawOrderedSourceContact_sum, Γ, R]
    exact sourceRGRaw_eq_marginalRemainder_add_contacts_of_exteriorField W hW n α x
  have hM' := hmsosSampledOneSourceOutgoingBranchSeries_columns_of_discMass
    O hcausal hnorm hnormSmall j hκ hρ hdegree hsmall hM Y G hV hVbound hY
  have hA := hmsosSampledOneSourceOutgoingBranching_columns_mass g ζ κ ρ s V.value Y hM'
  refine ⟨hM', hmsosSampledOneSourceOutgoingBranching_coordinate_sum_of_activeMass
    g ζ κ ρ s V.value W Y hA ?_⟩
  intro k a
  let C (U : SourceRGRawKernel) :=
    (wt k : ℂ) * sourceRGRawActiveOutgoingBranchKernel g ζ V.value U a
      (2 * k.1 + 2) k.2.1 k.2.2
  have hS : Summable (fun i : I => C (Y i)) := (hA.of_norm.prod_symm.prod_factor (k, a))
  have hL' : C W = C R + ∑ t, C (Y (.inl t)) := by
    conv_lhs => rw [hsplit]
    dsimp only [C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize]
    rw [sourceRGRawColorContraction_update_fintypeSum_of_discMass G hs hρ (r := a.val.1 + 1)
      a.val.2.1 a.val.2.2 V hV L hL]
    simp only [Fintype.sum_option, Finset.mul_sum, mul_add, L, Y, Option.elim,
      hmsosSampledSourceOutgoingMarkedColumn, Sum.elim_inl]
  have hR : C R = ∑' i : SourceRGRawSourceIndex, C (Y (.inr i)) := by
    dsimp only [C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize]
    rw [sourceRGRawColorContraction_centeredColumns_of_ordinaryFiniteAt
      G hs hρ (r := a.val.1 + 1) a.val.2.1 a.val.2.2 V hV W v hv]
    simp only [tsum_mul_left]
    rfl
  change C W = ∑' i : I, C (Y i)
  rw [Summable.tsum_sum (hS.comp_injective Sum.inl_injective) (hS.comp_injective Sum.inr_injective)]
  simp only [Function.comp_apply, tsum_fintype]
  rw [hL', hR, add_comm]

end TiltedIsing.Impl.RG

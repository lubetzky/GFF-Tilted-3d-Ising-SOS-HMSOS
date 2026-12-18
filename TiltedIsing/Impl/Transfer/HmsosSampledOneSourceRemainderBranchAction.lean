-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnActions
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingRepresentativeSum
import Mathlib.Tactic

/-! # The exact outgoing action of the bounded branching map -/

public section

namespace TiltedIsing.Impl.RG

local notation "E" => (Fin 2 → Fin 2 → ℂ)
local notation "X" => SourceRGRawSourceSpace

set_option backward.isDefEq.respectTransparency false in
/-- The bounded branch operator on an incoming exterior field has
the tested outgoing representative obtained by summing its exact
contact and centered columns. Its weighted coordinates give the
operator output at the same normalization and scale
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceRemainderBranchOperator_apply_of_weightedCoordinates
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (hcut : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (W : SourceRGRawKernel) (v : X) (hW : SourceRGRawExteriorField W)
    (hWdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0) :
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let Γ := sourceRGRawBilinearReadout W
    ∀ (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
      (hV : V.FiniteAt κ ρ s) (hVbound : (V.normAt κ ρ s).toReal ≤ M * O.dBeta),
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ (contact : Fin 2 → Fin 2 → Bool → X) (column : SourceRGRawSourceIndex → X)
      (T : (E × X) →L[ℂ] X),
    (∀ a b rev, HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V.value
      (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b rev)) (contact a b rev)) →
    (∀ i, i.1 + jetWordOrder i.2.1 ≠ 0 → HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s
      V.value (sourceRGRawWeightedCoordinateKernel κ ρ s i) (column i)) →
    (∀ (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ), jetWordOrder α = 0 → x ≠ 0 →
      HmsosSampledSourceQuadraticBranchColumn D j g ζ κ ρ V.value
        (sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩) (column ⟨0, α, x⟩)) →
    (∀ (γ : E) (v' : X), HasSum (fun i => v' i • column i)
      (T (γ, v') - ∑ a, ∑ b, γ a b • (contact a b false - contact a b true))) →
    ∃ R : SourceRGRawKernel,
      HmsosSampledSourceCenteredPairingAt D (j + 1)
        (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value W)) R ∧
        ∀ i, T (Γ, v) i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
          R (2 * i.1 + 2) i.2.1 i.2.2 := by
  classical
  intro s V ζ g Γ G hs hV hVbound hv contact column T hcontact hcolumn hquad hsum
  let A := HmsosSampledSourceContactIndex
  let I := SourceRGRawSourceIndex
  let Y := hmsosSampledSourceOutgoingMarkedColumn κ ρ s Γ v
  let c (t : A) := if t.2.2 then -Γ t.1 t.2.1 else Γ t.1 t.2.1
  let S (t : A) := c t • contact t.1 t.2.1 t.2.2
  let L : A ⊕ I → X := Sum.elim S (fun i => v i • column i)
  let wt := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
  let B (U : SourceRGRawKernel) := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U)
  obtain ⟨hM', hbm, hbe⟩ := hmsosSampledOneSourceOutgoingMarkedSplit_of_weightedCoordinates
    O hcausal hnorm hnormSmall j hκ hρ hdegree hsmall hM W v hW hWdeg G hs hV hVbound hv
  have hS : (∑ t, S t) = ∑ a, ∑ b, Γ a b • (contact a b false - contact a b true) := by
    simp only [A, HmsosSampledSourceContactIndex, Fintype.sum_prod_type, Fintype.sum_bool, S, c,
      ite_true, Bool.false_eq_true, ite_false, smul_sub, neg_smul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [sub_eq_add_neg, add_comm]
  have hL : HasSum L (T (Γ, v)) := by
    have h₁ : HasSum (L ∘ Sum.inl) (∑ t, S t) := hasSum_fintype _
    have h₂ := hsum Γ v
    have h := h₁.sum h₂
    rw [hS, add_comm, sub_add_cancel] at h
    exact h
  have hcolNorm (i : I) : ‖column i‖ ≤ ‖T‖ := by
    let u : X := lp.single 1 i 1
    have h := hsum 0 u
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at h
    have he : (fun k => u k • column k) = fun k => if k = i then column i else 0 := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [u, lp.single_apply_self]
      · simp [u, lp.single_apply_ne _ _ _ hki, hki]
    rw [he] at h
    have hsingle := hasSum_single (f := fun k : I => if k = i then column i else 0)
      i (fun k hk => ite_eq_right hk)
    have hx : T (0, u) = column i := h.unique (by simpa only [ite_true] using hsingle)
    rw [← hx]
    have hu : ‖u‖ = 1 := by simp [u, lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
    exact (T.le_opNorm (0, u)).trans_eq (by simp [Prod.norm_def, hu])
  have hLnorm : Summable (fun a => ‖L a‖) := by
    apply Summable.sum
    · exact Summable.of_finite
    · have h : Summable (fun i : I => ‖v i‖) := by simpa using v.2.summable
      refine (h.mul_right ‖T‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      change ‖v i • column i‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hcolNorm i) (norm_nonneg _)
  have hrep (a : A ⊕ I) : ∃ R : SourceRGRawKernel,
      HmsosSampledSourceCenteredPairingAt D (j + 1) (B (Y a)) R ∧
      ∀ i, L a i = (wt i : ℂ) * R (2 * i.1 + 2) i.2.1 i.2.2 := by
    cases a with
    | inl t =>
      let P := sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder t.1 t.2.1 t.2.2)
      let R := B (Y (Sum.inl t))
      have hpos : 0 < s := G.scale_pos
      have h := hmsosSampledOneSourceUncenteredColumn_coordinate_of_countedMass g ζ hρ hpos
        V.value P (contact t.1 t.2.1 t.2.2) (hcontact t.1 t.2.1 t.2.2)
      have hc (i : I) : L (Sum.inl t) i = (wt i : ℂ) * R (2 * i.1 + 2) i.2.1 i.2.2 := by
        change c t * contact t.1 t.2.1 t.2.2 i = _
        rw [h i]
        change c t * _ = (wt i : ℂ) * B (fun n α x => c t * P n α x) (2 * i.1 + 2) i.2.1 i.2.2
        rw [show B (fun n α x => c t * P n α x) (2 * i.1 + 2) i.2.1 i.2.2 =
          c t * B P (2 * i.1 + 2) i.2.1 i.2.2 from sourceRGRawNormalizedBranching_mul g ζ _ _ _ _ _ _]
        exact mul_left_comm _ _ _
      refine ⟨R, ?_, hc⟩
      intro k r φ _ _
      exact sourceRGRawOutgoingLowTest_pairing_of_weightedCoordinates hκ.le hρ (half_pos hpos)
        R R (L (Sum.inl t)) hc hc k φ
    | inr i =>
      exact hmsosSampledOneSourceOutgoingRemainderColumn_pairing_of_countedMass D j g ζ hκ.le hρ hcut
        V.value W v hW i (column i) hv (hcolumn i) (by
          rcases i with ⟨k, α, x⟩
          intro hk
          dsimp only at hk
          subst k
          exact hquad α x) (hM'.prod_factor (Sum.inr i))
  choose R hPair hCoord using hrep
  exact ⟨fun n α x => ∑' a, R a n α x,
    hmsosSampledOneSourceOutgoingRepresentativeSum_of_columns D j hκ.le hρ (B W)
      (fun a => B (Y a)) R L (T (Γ, v)) hLnorm hL hPair hCoord hbm hbe⟩

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningBranchReadout
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import Mathlib.Tactic

/-! # Exact action of the local branching operator on a running representative -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- When the scalar and odd sectors are absent, the weighted
representative controls its full anchored disc mass. The zero-weight
quadratic contact is handled by the fixed-degree mass estimate. -/
theorem hmsosSampledSourceFullDiscMass_of_weightedCoordinates
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hW : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) :
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖W z.1 z.2.1 z.2.2‖) := by
  let J (i : SourceRGRawSourceIndex) : HmsosSampledSourceCoefficient := ⟨2 * i.1 + 2, i.2⟩
  have hJ : Function.Injective J := by
    rintro ⟨k, α, x⟩ ⟨l, β, y⟩ h
    have he := congrArg Sigma.fst h
    change 2 * k + 2 = 2 * l + 2 at he
    obtain rfl : l = k := by omega
    have hp : (α, x) = (β, y) := (Sigma.mk.inj h).2.eq
    cases hp
    rfl
  let F (z : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖W z.1 z.2.1 z.2.2‖
  have h : Summable (F ∘ J) :=
    hmsosSampledSourceRepresentative_discMass_of_weightedCoordinates hρ hs W v hv
  have h' := h.hasSum
  rw [← hasSum_extend_zero hJ] at h'
  refine h'.summable.congr (fun z => ?_)
  by_cases hz : z ∈ Set.range J
  · obtain ⟨i, rfl⟩ := hz
    exact hJ.extend_apply _ _ i
  · rw [Function.extend_apply' _ _ _ hz]
    obtain ⟨n, α, x⟩ := z
    have hn k : n ≠ 2 * k + 2 := by
      intro hk
      subst n
      exact hz ⟨⟨k, α, x⟩, rfl⟩
    simp only [Pi.zero_apply, hW n hn α x, norm_zero, mul_zero]

/-- On an adapted running representative, the bounded local branching
operator applied to its four local readouts and its weighted state
is exactly the normalized signed branching readout. The paired input
is the same marked field in the full adapted tests, with the 
ordinary endpoint retained (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalBranchOperator_apply_of_adaptedRepresentative
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (U W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hW : SourceRGRawExteriorField W)
    (hdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0)
    (hPair : ∀ n, 2 ≤ n → Even n → ∀ φ : JetLowFamily Real.pi n,
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l))
    (hΓ : sourceRGRawBilinearReadout U = sourceRGRawBilinearReadout W) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let E := Fin 2 → Fin 2 → ℂ
    let Γ := sourceRGRawBilinearReadout U
    let contact := hmsosSampledSourceLocalContactColumn g ζ V.value
    let column := hmsosSampledSourceLocalRemainderColumn g ζ κ ρ s V.value
    s ≤ 1 → V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ T : (E × SourceRGRawSourceSpace) →L[ℂ] E,
      HasSum (fun i => v i • column i)
        (T (Γ, v) - ∑ a, ∑ b, Γ a b • contact a b) →
    ∀ w w' : Fin 2, T (Γ, v) w w' = ζ⁻¹ *
      sourceRGRawBilinearReadout (fun n α x =>
        ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
          ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
            sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V.value) i U) n α x)
        w w' := by
  intro s ζ g V E Γ contact column hs hV hVbound hU hv T hT w w'
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hWm := hmsosSampledSourceFullDiscMass_of_weightedCoordinates hρ G.scale_pos W v hdeg hv
  let R := sourceRGRawMarginalRemainder W
  have hRdeg (n : ℕ) (hn : ∀ k, n ≠ 2 * k + 2) (α : Fin n → JetLeg) x :
      R n α x = 0 := by
    have hn' : n ≠ 2 := hn 0
    simp only [R, sourceRGRawMarginalRemainder, hn', false_and, ite_false, sub_zero, hdeg n hn]
  have hRv i : v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      R (2 * i.1 + 2) i.2.1 i.2.2 :=
    (hv i).trans (sourceRGRawMarginalRemainder_anchoredCoordinate W 0 κ ρ s i).symm
  have hRm := hmsosSampledSourceFullDiscMass_of_weightedCoordinates hρ G.scale_pos R v hRdeg hRv
  have hcount (Y : SourceRGRawKernel) (hY : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖Y z.1 z.2.1 z.2.2‖)) :
      Summable (fun z => ‖sourceRGRawLocalSeriesTerm g ζ V.value Y w w' z‖) := by
    obtain ⟨hm, hP, -⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos Y hY
    exact (hmsosSampledOneSourceLocalSeries_of_markedDegreeMass
      O hcausal hnorm hnormSmall j hρ hdegree hsmall G hV hVbound Y w w' hm hP).1
  rw [sourceRGRawBilinearReadout_branching_eq_countedSum_of_mass g ζ V.value U w w' (hcount U hU)]
  have hreplace := hmsosSampledOneSourceLocalBranching_eq_of_adaptedPairing D O.normalizedShells
    j hρ hs H V hV ζ U W hU hWm hPair w w' (hcount U hU) (hcount W hWm)
  rw [hreplace, hmsosSampledOneSourceLocalSeries_split_contacts_of_discMass
    O hcausal hnorm hnormSmall j hρ hdegree hsmall W hW G hs hV hVbound hRm w w']
  have hr := hmsosSampledOneSourceLocalOperator_remainder_apply_of_weightedCoordinates
    O hcausal hnorm hnormSmall j hρ hdegree hsmall hM W v hW.2 G hs hV hVbound hv _ hT w w'
  rw [← hr, ← hΓ]
  let C : Fin 2 → Fin 2 → ℂ := ∑ a, ∑ b, Γ a b • contact a b
  change T (Γ, v) w w' = (T (Γ, v) - C) w w' + ∑ a, ∑ b, Γ a b * contact a b w w'
  have he : C w w' = ∑ a, ∑ b, Γ a b * contact a b w w' := by
    simp only [C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← he]
  exact congrArg (fun f : E => f w w') (sub_add_cancel (T (Γ, v)) C).symm

end TiltedIsing.Impl.RG

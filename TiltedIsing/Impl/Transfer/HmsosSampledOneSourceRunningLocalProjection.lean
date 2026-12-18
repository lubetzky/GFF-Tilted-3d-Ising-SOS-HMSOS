-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningBranchProjection
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfLocalAction
import Mathlib.Tactic

/-! # Exact running local projection of the signed one-source step -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

private theorem sourceRGRawNormalizedBranchingRow_summable_of_countedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable (fun z => ‖sourceRGRawLocalSeriesTerm g ζ V U w w' z‖)) :
    let α : Fin 2 → JetLeg :=
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
    Summable (fun x : Fin 2 → ℤ × ℤ =>
      ζ⁻¹ * ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
          sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V) i U) 2 α x) := by
  intro α
  let I := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
  let X := Fin 2 → ℤ × ℤ
  let T := sourceRGRawCanonicalLocalTerm g ζ V U w w'
  have hT : Summable T :=
    (sourceRGRawCanonicalLocalTerm_summable_of_countedMass g ζ V U w w' h).1.of_norm
  have hX (x : X) : Summable (fun i : I => T (i, x)) := hT.prod_symm.prod_factor x
  refine hT.prod_symm.prod.congr (fun x => ?_)
  change (∑' i : I, T (i, x)) = _
  rw [(hX x).tsum_sigma, ← tsum_mul_left]
  apply tsum_congr
  intro r
  have hr : Summable (fun i : Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2) =>
      T (⟨r, i⟩, x)) := (hX x).comp_injective (fun _ _ hi => (Sigma.mk.inj hi).2.eq)
  rw [hr.tsum_sigma, ← tsum_mul_left]
  apply tsum_congr
  intro d
  rw [tsum_fintype, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [T, sourceRGRawCanonicalLocalTerm, α]
  ring

/-- The local projection at one scale is the exact signed normalized
marked contraction on the same shell, after replacing the incoming
marked field by its adapted representative. This joins the local
single-child and branching columns and retains the actual input
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalProjection_of_adaptedRepresentative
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
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ (L : SourceRGRawSourceSpace →L[ℂ] E) (T : (E × SourceRGRawSourceSpace) →L[ℂ] E),
      HasSum (fun i => v i • sourceRGRawSelfLocalColumn g ζ κ ρ s i) (L v) →
      HasSum (fun i => v i • column i)
        (T (Γ, v) - ∑ a, ∑ b, Γ a b • contact a b) →
      ζ⁻¹ • sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value U) =
        L v + T (Γ, v) := by
  intro s ζ g V E Γ contact column hs hV hVbound hreserve hU hv L T hL hT
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hWd := hmsosSampledSourceFullDiscMass_of_weightedCoordinates hρ G.scale_pos W v hdeg hv
  funext w w'
  let I := JetKernelOneStepCanonicalSelfIndex
  let X := Fin 2 → ℤ × ℤ
  let α : Fin 2 → JetLeg :=
    ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
  let S (Y : SourceRGRawKernel) (z : I × X) := sourceRGRawSelfLocalTerm g ζ Y w w' z
  let B : SourceRGRawKernel := fun n β x =>
    ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
      ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
        sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V.value) i U) n β x
  have hS (Y : SourceRGRawKernel) (hY : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖Y i.1 i.2.1 i.2.2‖) :
      Summable (fun z => ‖S Y z‖) :=
    sourceRGRawSelfLocalTerm_summable_of_discMass G hρ ζ hreserve Y w w' hY
  have hSeq : (∑' z, S U z) = ∑' z, S W z := by
    rw [(hS U hU).of_norm.tsum_prod, (hS W hWd).of_norm.tsum_prod]
    apply tsum_congr
    intro z
    let d := z.datum
    have h := hmsosSampledOneSourceColorContraction_bilinearReadout_eq_of_discMass D
      O.normalizedShells j hρ hs H (r := 0) d (0 : Fin 1) V hV U W hU hWd
      (hPair _ (by omega) (d.even 0)) w w'
    have hslot (Y : SourceRGRawKernel) : Function.update (fun _ : Fin 1 => V.value) 0 Y =
        fun _ => Y := by
      funext i
      rw [Fin.eq_zero i, Function.update_self]
    simp only [hslot] at h
    simp only [S, sourceRGRawSelfLocalTerm, tsum_mul_left]
    exact congrArg (ζ⁻¹ * ·) h
  have hSloc := hmsosSampledOneSourceSelfLocalOperator_apply_of_weightedCoordinates
    G hs hρ ζ hreserve V hV W v hv (L v) hL w w'
  have hBloc := hmsosSampledOneSourceLocalBranchOperator_apply_of_adaptedRepresentative
    O hcausal hnorm hnormSmall j hρ hdegree hsmall hM H U W v hW hdeg hPair hΓ
    hs hV hVbound hU hv T hT w w'
  obtain ⟨hm, hP, -⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  have hcount := (hmsosSampledOneSourceLocalSeries_of_markedDegreeMass O hcausal hnorm hnormSmall
    j hρ hdegree hsmall G hV hVbound U w w' hm hP).1
  have hB : Summable (fun x : X => ζ⁻¹ * B 2 α x) :=
    sourceRGRawNormalizedBranchingRow_summable_of_countedMass g ζ V.value U w w' hcount
  change ζ⁻¹ * (∑' x : X,
    ((∑' z : I, sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 α x) + B 2 α x)) =
      L v w w' + T (Γ, v) w w'
  rw [hSloc, ← hSeq, hBloc]
  change _ = (∑' z, S U z) + ζ⁻¹ * (∑' x : X, B 2 α x)
  rw [← tsum_mul_left, ← tsum_mul_left]
  simp only [mul_add]
  have hSrow : Summable (fun x : X => ∑' z : I, S U (z, x)) := (hS U hU).of_norm.prod_symm.prod
  have hpoint (x : X) :
      ζ⁻¹ * (∑' z : I, sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 α x) =
        ∑' z : I, S U (z, x) := tsum_mul_left.symm
  simp_rw [hpoint]
  rw [hSrow.tsum_add hB]
  congr 1
  exact ((hS U hU).of_norm.prod_symm.tsum_prod).symm.trans
    ((Equiv.prodComm X I).tsum_eq (S U))

end TiltedIsing.Impl.RG

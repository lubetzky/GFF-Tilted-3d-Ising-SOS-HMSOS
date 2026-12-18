-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceRun
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalReindex
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredColumnMass
import Mathlib.Tactic

/-! # Absolute local branching on the running source chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- A finite anchored coefficient mass on the centered chart supplies
the marked endpoint degree mass in the complete local Wick count
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGChildMassTerm_marked_of_discWeight
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
    let P (n : ℕ) := if 2 ≤ n then
      ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y
      else 0
    (∀ n, Summable (mass n)) ∧ Summable P ∧
      (∑' n, P n) ≤ ∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖ := by
  intro mass P
  let f (n : ℕ) (y : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 ⟨n, y⟩ * ‖U n y.1 y.2‖
  have hf : ∀ n y, 0 ≤ f n y := by
    intro n y
    unfold f hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have h := (summable_sigma_of_nonneg (fun z : HmsosSampledSourceCoefficient =>
    hf z.1 z.2)).mp hU
  let E (n : ℕ) : (Fin n → JetLeg × (ℤ × ℤ)) ≃
      (Fin n → JetLeg) × (Fin n → ℤ × ℤ) :=
    ⟨fun y => (fun i => (y i).1, fun i => (y i).2), fun y i => (y.1 i, y.2 i),
      fun y => funext fun i => Prod.eta _, fun _ => rfl⟩
  let c (n : ℕ) := (ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)
  have hc n : 0 < c n := by unfold c; positivity
  have he (n) (y : Fin (n + 2) → JetLeg × (ℤ × ℤ)) :
      f (n + 2) (E (n + 2) y) = c (n + 2) * mass n y := by
    change f (n + 2) (fun i => (y i).1, fun i => (y i).2) = _
    simp only [f, mass, c, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight,
      sourceRGChildMassTerm, ite_true, zero_mul, add_zero, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    ring
  have hm (n : ℕ) : Summable (mass n) := by
    have hrow := (h.1 (n + 2)).comp_injective (E (n + 2)).injective
    refine (hrow.div_const (c (n + 2))).congr (fun y => ?_)
    change f (n + 2) (E (n + 2) y) / c (n + 2) = mass n y
    rw [he, mul_comm, mul_div_cancel_right₀ _ (hc _).ne']
  have hP₀ (n : ℕ) : 0 ≤ P n := by
    unfold P
    split
    · apply mul_nonneg (hc _).le
      apply tsum_nonneg
      intro y
      unfold mass sourceRGChildMassTerm jetPositionWeight
      simp only [ite_true]
      positivity
    · exact le_rfl
  have hP_le (n : ℕ) : P n ≤ ∑' y, f n y := by
    unfold P
    by_cases hn : 2 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
      change (if 2 ≤ m + 2 then c (m + 2 - 2 + 2) * ∑' y, mass (m + 2 - 2) y else 0) ≤
        ∑' y, f (m + 2) y
      have hsub : m + 2 - 2 = m := by omega
      simp only [hn, hsub, ite_true]
      rw [congrArg (fun k => ∑' y, mass k y) hsub]
      rw [← (E (m + 2)).tsum_eq (f (m + 2))]
      simp only [he, tsum_mul_left, le_refl]
    · rw [ite_eq_right hn]
      exact tsum_nonneg (hf n)
  have hP := h.2.of_nonneg_of_le hP₀ hP_le
  refine ⟨hm, hP, ?_⟩
  rw [hU.tsum_sigma' h.1]
  exact hP.tsum_le_tsum hP_le h.2

/-- The physical source value envelope justifies the joint arity,
color, and outgoing-position exchange for the running derivative on
the centered sampled chart (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalReadout_of_valueEnvelope
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M R : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2)
    (u : ℤ × ℤ) (δ : ℂ → SourceRGRawKernel)
    (hR : 0 < R) (hδ : δ 0 = fun _ _ _ => 0)
    (hE : HmsosSampledSourceValueEnvelope δ R
      (hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) u)) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j)
    let U : SourceRGRawKernel := fun n α x => deriv (fun t => δ t n α (fun l => x l + u)) 0
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    ∀ w w' : Fin 2,
      let T := sourceRGRawLocalSeriesTerm g ζ V.value U w w'
      Summable (fun v => ‖T v‖) ∧
      ζ⁻¹ * sourceRGRawBilinearReadout (fun n α x =>
        ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
          ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
            sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V.value) i U) n α x)
        w w' = ∑' v, T v := by
  intro s ζ g V U G hV hVbound w w' T
  let δc (t : ℂ) := sourceRGRawRecenter u (δ t)
  have hc : δc 0 = fun _ _ _ => 0 := by
    funext n α x
    simp only [δc, sourceRGRawRecenter, hδ]
  have hw (i : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight κ ρ s 0 i := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  have hmass := hmsosSampledSource_derivative_summable_of_valueEnvelope δc hR _ hw hc
    (HmsosSampledSourceValueEnvelope.recenter hE)
  obtain ⟨hm, hP, -⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hmass
  have hsum := (hmsosSampledOneSourceLocalSeries_of_markedDegreeMass
    O hcausal hnorm hnormSmall j hρ hdegree hsmall G hV hVbound U w w' hm hP).1
  exact ⟨hsum, sourceRGRawBilinearReadout_branching_eq_countedSum_of_mass g ζ V.value U w w' hsum⟩

/-- The local Wick count preserves joint summability over the marked
expansion index. The fixed shell bound retains one ordinary
endpoint for every column (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalSeries_columns_of_discMass
    {I : Type*} {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M) (L : I → SourceRGRawKernel) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Summable (fun z : I × HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z.2 * ‖L z.1 z.2.1 z.2.2.1 z.2.2.2‖) →
    ∀ w w' : Fin 2, Summable (fun z : I × SourceRGRawLocalSeriesIndex =>
      ‖sourceRGRawLocalSeriesTerm g ζ V.value (L z.1) w w' z.2‖) := by
  intro s ζ g V G hV hVbound hL w w'
  let F (i : I) (z : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖L i z.1 z.2.1 z.2.2‖
  have hF (i : I) (z : HmsosSampledSourceCoefficient) : 0 ≤ F i z := by
    unfold F hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  have h := (summable_prod_of_nonneg (fun z : I × HmsosSampledSourceCoefficient => hF z.1 z.2)).mp hL
  let T (i : I) := sourceRGRawLocalSeriesTerm g ζ V.value (L i) w w'
  let b := (2 * (c₁ / cΓ) * M / ρ ^ 2) * O.dBeta * s
  have hb : 0 ≤ b := by
    have hd : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
    unfold b
    positivity [G.scale_pos, G.line_pos, G.gram_pos]
  have hT (i : I) : Summable (fun z => ‖T i z‖) ∧
      (∑' z, ‖T i z‖) ≤ b * ∑' z, F i z := by
    obtain ⟨hm, hP, hle⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos (L i) (h.1 i)
    obtain ⟨hS, hB⟩ := hmsosSampledOneSourceLocalSeries_of_markedDegreeMass
      O hcausal hnorm hnormSmall j hρ hdegree hsmall G hV hVbound (L i) w w' hm hP
    refine ⟨hS, ?_⟩
    rw [← mul_assoc] at hB
    exact hB.trans (mul_le_mul_of_nonneg_left hle hb)
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun i => (hT i).1, (h.2.mul_left b).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) fun i => (hT i).2⟩

/-- For a joint absolutely summable expansion the signed complete
local sum can be taken over columns after contracting each datum.
The hypothesis `hpoint` records the signed expansion at the datum
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawLocalSeries_tsum_eq_columns_of_jointMass
    {I : Type*} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (L : I → SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable (fun z : I × SourceRGRawLocalSeriesIndex =>
      ‖sourceRGRawLocalSeriesTerm g ζ V (L z.1) w w' z.2‖))
    (hpoint : ∀ v, sourceRGRawLocalSeriesTerm g ζ V U w w' v =
      ∑' i, sourceRGRawLocalSeriesTerm g ζ V (L i) w w' v) :
    (∑' v, sourceRGRawLocalSeriesTerm g ζ V U w w' v) =
      ∑' i, ∑' v, sourceRGRawLocalSeriesTerm g ζ V (L i) w w' v := by
  let T (z : I × SourceRGRawLocalSeriesIndex) := sourceRGRawLocalSeriesTerm g ζ V (L z.1) w w' z.2
  let e := Equiv.prodComm SourceRGRawLocalSeriesIndex I
  calc
    _ = ∑' v, ∑' i, T (i, v) := tsum_congr hpoint
    _ = ∑' z, T (e z) := h.of_norm.prod_symm.tsum_prod.symm
    _ = ∑' z, T z := e.tsum_eq T
    _ = _ := h.of_norm.tsum_prod

/-- The centered weighted state supplies the absolute mass for exchanging
the incoming column with the full signed outgoing local sum. This is a
fixed-scale exchange with the already centered columns, so their
marginal subtraction is kept intact (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalSeries_centeredColumns_of_weightedCoordinates
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ w w' : Fin 2,
      let L (i : SourceRGRawSourceIndex) : SourceRGRawKernel := fun n α x =>
        v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) n α x
      Summable (fun z : SourceRGRawSourceIndex × SourceRGRawLocalSeriesIndex =>
        ‖sourceRGRawLocalSeriesTerm g ζ V.value (L z.1) w w' z.2‖) := by
  intro s ζ g V G hV hVbound hv w w' L
  exact hmsosSampledOneSourceLocalSeries_columns_of_discMass O hcausal hnorm hnormSmall j
    hρ hdegree hsmall hM L G hV hVbound
    (hmsosSampledSourceCenteredColumns_fullDiscMass_of_weightedCoordinates
      G.kappa_nonneg hρ G.scale_pos U v hv) w w'

end TiltedIsing.Impl.RG

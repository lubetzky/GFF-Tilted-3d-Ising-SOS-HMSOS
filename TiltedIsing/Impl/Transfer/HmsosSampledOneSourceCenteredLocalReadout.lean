-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedWickMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryDegreeMass
import Mathlib.Tactic

/-! # Signed local branching of a centered running representative -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- At fixed degree, the finite ordinary norm controls the spatially weighted pinned row. -/
theorem sourceRGRawOrdinary_pinnedMass_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {V : JetKernel p} {κ ρ s : ℝ}
    (hV : V.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (n : ℕ) (hn : 2 ≤ n) (pin : Fin n) :
    Summable (fun z : {z : Fin n → JetLeg × (ℤ × ℤ) // (z pin).2 = 0} =>
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2) *
        ‖V.value n (fun j => (z.val j).1) (fun j => (z.val j).2)‖) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let Z := {z : Fin (m + 2) → JetLeg × (ℤ × ℤ) // (z pin).2 = 0}
  let F (z : Z) := (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2) *
    ‖V.value (m + 2) (fun j => (z.val j).1) (fun j => (z.val j).2)‖
  let q := Finset.univ.sup (jetWordOrder (n := m + 2))
  have hC : 0 < s ^ q := pow_pos hs _
  have h := (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ hs 0 m pin).1
  have h' : Summable (fun z : Z => sourceRGChildMassTerm False pin κ s 0 V.value z.val / (s ^ q)) :=
    (h.comp_injective Subtype.val_injective).div_const _
  change Summable F
  refine h'.of_nonneg_of_le (fun z => by unfold F jetPositionWeight; positivity) (fun z => ?_)
  apply (le_div_iff₀ hC).mpr
  have hq : jetWordOrder (fun j => (z.val j).1) ≤ q := Finset.le_sup (f := jetWordOrder)
    (Finset.mem_univ (fun j => (z.val j).1))
  have hb : s ^ q ≤ s ^ jetWordOrder (fun j => (z.val j).1) :=
    pow_le_pow_of_le_one hs.le hs₁ hq
  simp only [F, sourceRGChildMassTerm, ite_false, z.property, ite_true,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
  calc
    _ = s ^ q * F z := by unfold F; ring
    _ ≤ s ^ jetWordOrder (fun j => (z.val j).1) * F z :=
      mul_le_mul_of_nonneg_right hb (by unfold F jetPositionWeight; positivity)
    _ = _ := by unfold F; ring

/-- The centered marked columns sum to the original signed datum
when the ordinary input has finite norm on the same shell. -/
theorem sourceRGRawColorContraction_centeredColumns_of_ordinaryFiniteAt
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let L (i : SourceRGRawSourceIndex) : SourceRGRawKernel := fun n β y =>
      v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) n β y
    sourceRGRawColorContraction g (r + 1) d
        (Function.update (fun _ => V.value) root (sourceRGRawMarginalRemainder U)) n α x =
      ∑' i, sourceRGRawColorContraction g (r + 1) d
        (Function.update (fun _ => V.value) root (L i)) n α x := by
  intro L
  by_cases hn : n = d.external
  · subst n
    let pin (i : Fin (r + 1)) : Fin (d.family.words i).length := Fin.cast (d.length i).symm 0
    let A := sourceRGRawMaskedInput d.family d.mask (fun _ => V.value)
    have htrans i β y t : ‖A i β (fun l => y l + t)‖ = ‖A i β y‖ := by
      by_cases hm : d.mask i β
      · simp only [A, sourceRGRawMaskedInput, hm, ite_true, V.norm_translate]
      · simp only [A, sourceRGRawMaskedInput, hm, ite_false]
    have hOrd (i : Fin (r + 1)) :
        Summable (fun z : {z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (z (pin i)).2 = 0} =>
          (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2) *
            ‖A i (fun j => (z.val j).1) (fun j => (z.val j).2)‖) := by
      have hi : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
      refine (sourceRGRawOrdinary_pinnedMass_of_finiteAt hV hρ G.scale_pos hs₁ _ hi (pin i)).of_nonneg_of_le
        (fun z => by unfold jetPositionWeight; positivity) (fun z => ?_)
      by_cases hm : d.mask i (fun j => (z.val j).1)
      · simp only [A, sourceRGRawMaskedInput, hm, ite_true, le_refl]
      · simp only [A, sourceRGRawMaskedInput, hm, ite_false, norm_zero, mul_zero]
        unfold jetPositionWeight
        positivity
    exact (sourceRGRawColorContraction_centeredColumns_of_shellControl
      G hs₁ hρ d root pin (fun _ => V.value) U v hv α
      (fun i _ β y t => htrans i β y t) (fun i _ => hOrd i)).2 x
  · have hz (W : Fin (r + 1) → SourceRGRawKernel) :
        sourceRGRawColorContraction g (r + 1) d W n α x = 0 := dite_eq_right hn
    simp only [hz, tsum_zero]

/-- Exact signed branching projection of the centered part of a running
representative. The weighted columns retain the marginal subtraction
until after the position sum. The joint exchange uses the same 
ordinary endpoint as the local count (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceCenteredLocalSeries_eq_columns_of_weightedCoordinates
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
    JetKernelTreeShellControl g κ s c₁ cΓ → s ≤ 1 →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ w w' : Fin 2,
      let L (i : SourceRGRawSourceIndex) : SourceRGRawKernel := fun n α x =>
        v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) n α x
      (∑' z, sourceRGRawLocalSeriesTerm g ζ V.value (sourceRGRawMarginalRemainder U) w w' z) =
        ∑' i, ∑' z, sourceRGRawLocalSeriesTerm g ζ V.value (L i) w w' z := by
  intro s ζ g V G hs₁ hV hVbound hv w w' L
  refine sourceRGRawLocalSeries_tsum_eq_columns_of_jointMass g ζ V.value
    (sourceRGRawMarginalRemainder U) L w w'
    (hmsosSampledOneSourceLocalSeries_centeredColumns_of_weightedCoordinates O hcausal hnorm hnormSmall
      j hρ hdegree hsmall hM U v G hV hVbound hv w w') ?_
  rintro ⟨⟨r, root, f⟩, z, x⟩
  by_cases hf : ∀ i, 2 ≤ f i ∧ Even (f i)
  · simp only [sourceRGRawLocalSeriesTerm, ite_eq_left hf, sourceRGRawLocalFiberTerm]
    rw [tsum_mul_left, tsum_mul_left]
    congr 2
    exact sourceRGRawColorContraction_centeredColumns_of_ordinaryFiniteAt G hs₁ hρ _ root V hV U v hv _ _ x
  · simp only [sourceRGRawLocalSeriesTerm, ite_eq_right hf, tsum_zero]

end TiltedIsing.Impl.RG

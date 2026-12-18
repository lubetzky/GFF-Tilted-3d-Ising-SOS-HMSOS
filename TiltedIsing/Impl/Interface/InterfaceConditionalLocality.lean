-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceQuenchedLocality
public import TiltedIsing.Impl.Interface.InterfaceImageMeasureProbability

/-! # The perturbed conditional locality: the full proposition from the quenched clauses and the tail

Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], with the
annealed estimate eq. (6.29) [`eq:sos-annealed-locality`] (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]) obtained in
the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) by averaging the quenched bounds over the image
law with the interacting witness tail eq. (6.15) [`eq:history-witness-tail`] at `s = c R r`.

This is the form of `InterfacePerturbedAnnealedAverage` for the witness family and enlargement with the
perturbation argument (`InterfaceSixClassFamily`, `InterfaceSixClassEnlargement`: the
source's `𝒲_n^U` depends on `U`, §4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The image law `interfaceImageMeasure` is a
probability measure for `β` at least the threshold of the positive budget
(`interfaceImageMeasure_isProbabilityMeasure`, C5), so the annealed clauses and the tail are
statements about a probability law, not about the zero measure.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- eq. (6.15) [`eq:history-witness-tail`], for the witness family
`𝒲_n^U` with its perturbation argument: uniformly over large tori in a compact slope range,
`ν^U_{β,Γ}(B_x^U(s)) ≤ C e^{-c max(s, B)}`. Output of the RG side, NOT proved here. -/
def InterfaceInteractingWitnessTail (Wfam : InterfaceSixClassFamily) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
        interfaceInteractingWitnessProbability U (Wfam U) β hn x s ≤
          C * Real.exp (-c * max (s : ℝ) (historyBudget β))

/-- **`prop:interface-perturbed-conditional-locality`**, Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], for the witness family
`𝒲_n^U` and the witness enlargement (all four clauses): the quenched total variation and covariance
clauses (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]) and their annealed counterparts under the image law (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The
parameters `Wfam`, `enlarge` are the RG side's; the Prop is not claimed for a free instance.
Constants and quantifier order as in `InterfaceQuenchedLocalityStatement`; the annealed
clauses carry the same constants. -/
def InterfaceConditionalLocalityStatement (Wfam : InterfaceSixClassFamily)
    (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c cw cstar β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < cw ∧ 0 < cstar ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (r : ℕ), (r : ℝ) ≤ cstar * (n : ℝ) →
        ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (o : FlatDiagonalTorus n Θ₁ Θ₂),
            A ⊆ sosTriangleBall n Θ₁ Θ₂ o ((r : ℝ) / 2) →
            interfaceEventTV (interfaceCompleteMeasure U β hn M (enlarge U β M) A)
                (interfaceRestrictedMeasure U β hn M (enlarge U β M) o r A) ≤
              ENNReal.ofReal (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError (Wfam U) cw β A r M)) ∧
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
            (A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            SosTriangleSetsSeparated A A' r →
            ∀ (F G : InterfaceObservationOf M → ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
            (∀ S, |F S| ≤ u) → (∀ S, |G S| ≤ v) →
            |interfaceCompleteCovariance U β hn M (enlarge U β M) A A' F G| ≤
              (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError (Wfam U) cw β A r M) * u * v) ∧
          (∀ (o : FlatDiagonalTorus n Θ₁ Θ₂),
            A ⊆ sosTriangleBall n Θ₁ Θ₂ o ((r : ℝ) / 2) →
            interfaceImageExpectationENN U β hn (fun M =>
              interfaceEventTV (interfaceCompleteMeasure U β hn M (enlarge U β M) A)
                (interfaceRestrictedMeasure U β hn M (enlarge U β M) o r A)) ≤
              ENNReal.ofReal (C * A.card * (Real.exp (-c * Real.rpow β (3 / 10) * r) +
                Real.exp (-c * historyRadius β * r)))) ∧
          (∀ (A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            SosTriangleSetsSeparated A A' r →
            ∀ (F G : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceObservationOf M → ℝ)
              (u v : ℝ), 0 ≤ u → 0 ≤ v →
            (∀ M S, |F M S| ≤ u) → (∀ M S, |G M S| ≤ v) →
            interfaceImageExpectationENN U β hn (fun M =>
              ENNReal.ofReal |interfaceCompleteCovariance U β hn M (enlarge U β M) A A'
                (F M) (G M)|) ≤
              ENNReal.ofReal (C * A.card * (Real.exp (-c * Real.rpow β (3 / 10) * r) +
                Real.exp (-c * historyRadius β * r)) * u * v))

/-- The proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the quenched clauses and the witness tail
give the full proposition, i.e. the annealed clauses eq. (6.29) [`eq:sos-annealed-locality`].
PROVEN UNDER FURTHER ASSUMPTIONS (the two named hypotheses). Same proof as
`interfacePerturbedConditionalLocality_of_quenched_and_witnessTail`, for the perturbation-indexed
family and enlargement. -/
theorem interfaceConditionalLocality_of_quenched_and_witnessTail
    (Wfam : InterfaceSixClassFamily) (enlarge : InterfaceSixClassEnlargement)
    (hq : InterfaceQuenchedLocalityStatement Wfam enlarge)
    (ht : InterfaceInteractingWitnessTail Wfam) :
    InterfaceConditionalLocalityStatement Wfam enlarge := by
  intro C₀ U K hK
  obtain ⟨C, c, cw, cs, β₀, hC, hc, hcw, hcs, hβ₀, hqβ⟩ := hq U K hK
  obtain ⟨Ct, ct, βt, hCt, hct, htβ⟩ := ht U K hK
  let T : ℝ := max 1 Ct
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  let c2 : ℝ := min c (ct * cw)
  have hc2 : 0 < c2 := lt_min hc (mul_pos hct hcw)
  refine ⟨C * T, c2, cw, cs, max β₀ βt, mul_pos hC hTpos, hc2, hcw, hcs,
    lt_max_of_lt_left hβ₀, ?_⟩
  intro β hβ
  have hβ0 : 0 < β := lt_of_lt_of_le hβ₀ ((le_max_left _ _).trans hβ)
  obtain ⟨n₀, hn₀⟩ := hqβ β ((le_max_left _ _).trans hβ)
  obtain ⟨N, hN⟩ := htβ β ((le_max_right _ _).trans hβ)
  refine ⟨max n₀ N, ?_⟩
  intro n Θ₁ Θ₂ hn hKs hn3 r hr A
  have hq1 := hn₀ n Θ₁ Θ₂ ((le_max_left _ _).trans hn) hKs hn3 r hr A
  have hN' := hN n Θ₁ Θ₂ ((le_max_right _ _).trans hn) hKs hn3
  have hx : 0 ≤ Real.rpow β (3 / 10) * r := mul_nonneg (Real.rpow_nonneg hβ0.le _) (Nat.cast_nonneg _)
  have hR : 0 ≤ historyRadius β * r := mul_nonneg (by unfold historyRadius; positivity) (Nat.cast_nonneg _)
  have he1 : Real.exp (-c * Real.rpow β (3 / 10) * r) ≤ Real.exp (-c2 * Real.rpow β (3 / 10) * r) := by
    apply Real.exp_le_exp.2
    nlinarith [min_le_left c (ct * cw), mul_nonneg (sub_nonneg.2 (min_le_left c (ct * cw))) hx]
  -- the witness probability bound at s = ⌈cw R r⌉
  have hwit : ∀ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      interfaceImageMeasure U β hn3
        {M | interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * r⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))} ≤
        ENNReal.ofReal (T * Real.exp (-c2 * historyRadius β * r)) := by
    intro x
    have hfin : interfaceImageMeasure U β hn3
        {M | interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * r⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans (interfaceImageMeasure_univ_le_one U β hn3))
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    change interfaceInteractingWitnessProbability U (Wfam U) β hn3 x ⌈cw * historyRadius β * r⌉₊ ≤ _
    have hprob1 : interfaceInteractingWitnessProbability U (Wfam U) β hn3 x ⌈cw * historyRadius β * r⌉₊ ≤ 1 := by
      unfold interfaceInteractingWitnessProbability
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      simpa using (measure_mono (Set.subset_univ _)).trans (interfaceImageMeasure_univ_le_one U β hn3)
    have hexp2 : Real.exp (-(ct * (cw * historyRadius β * r))) ≤ Real.exp (-c2 * historyRadius β * r) := by
      apply Real.exp_le_exp.2
      have : c2 ≤ ct * cw := min_le_right _ _
      nlinarith [mul_nonneg (sub_nonneg.2 this) hR]
    by_cases hs : 1 ≤ ⌈cw * historyRadius β * r⌉₊
    · have := hN' x _ hs
      refine this.trans ?_
      have hmax : cw * historyRadius β * r ≤ max (⌈cw * historyRadius β * r⌉₊ : ℝ) (historyBudget β) :=
        (Nat.le_ceil _).trans (le_max_left _ _)
      calc Ct * Real.exp (-ct * max (⌈cw * historyRadius β * r⌉₊ : ℝ) (historyBudget β))
          ≤ T * Real.exp (-(ct * (cw * historyRadius β * r))) := by
            apply mul_le_mul (le_max_right _ _) _ (Real.exp_nonneg _) hTpos.le
            apply Real.exp_le_exp.2
            nlinarith
        _ ≤ T * Real.exp (-c2 * historyRadius β * r) := mul_le_mul_of_nonneg_left hexp2 hTpos.le
    · have hs0 : ⌈cw * historyRadius β * r⌉₊ = 0 := by omega
      have hle : cw * historyRadius β * r ≤ 0 := by
        have := Nat.ceil_eq_zero.1 hs0
        exact this
      have h1 : 1 ≤ Real.exp (-c2 * historyRadius β * r) := by
        apply Real.one_le_exp
        nlinarith [mul_nonneg hc2.le hR, mul_nonneg hc2.le hR]
      calc _ ≤ 1 := hprob1
        _ ≤ 1 * 1 := by norm_num
        _ ≤ T * Real.exp (-c2 * historyRadius β * r) := mul_le_mul hT1 h1 zero_le_one hTpos.le
  have hAc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have he2 : 0 ≤ Real.exp (-c2 * historyRadius β * r) := Real.exp_nonneg _
  have hmono (u : ℝ) (hu : 0 ≤ u) (err : ℝ) (herr : 0 ≤ err) :
      (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) + C * err) * u ≤
        (C * T * A.card * Real.exp (-c2 * Real.rpow β (3 / 10) * r) + C * T * err) * u := by
    apply mul_le_mul_of_nonneg_right _ hu
    have h1 : C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) ≤
        C * T * A.card * Real.exp (-c2 * Real.rpow β (3 / 10) * r) := by
      calc _ ≤ C * A.card * Real.exp (-c2 * Real.rpow β (3 / 10) * r) :=
            mul_le_mul_of_nonneg_left he1 (mul_nonneg hC.le hAc)
        _ ≤ C * T * A.card * Real.exp (-c2 * Real.rpow β (3 / 10) * r) := by
            have := Real.exp_nonneg (-c2 * Real.rpow β (3 / 10) * r)
            nlinarith [mul_nonneg hC.le hAc, mul_nonneg (mul_nonneg hC.le hAc) this]
    have h2 : C * err ≤ C * T * err := by nlinarith [mul_nonneg hC.le herr]
    linarith
  have hAnn (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (g : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ≥0∞)
      (hg : ∀ M, g M ≤ ENNReal.ofReal (a + b * ∑ x ∈ A, if M ∈ {M | interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x
        ⌈cw * historyRadius β * r⌉₊ (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))} then (1 : ℝ) else 0)) :
      ∫⁻ M, g M ∂(interfaceImageMeasure U β hn3) ≤ ENNReal.ofReal (a + b * A.card * (T * Real.exp (-c2 * historyRadius β * r))) :=
    interfaceLintegral_le_of_witness_bound _ (interfaceImageMeasure_univ_le_one U β hn3) A
      (fun x => {M | interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * r⌉₊
        (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))}) g a b _ ha hb
      (mul_nonneg hTpos.le he2) hg (fun x _ => hwit x)
  have herrsum (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceLocalityReferenceError (Wfam U) cw β A r M = ∑ x ∈ A, if M ∈ {M | interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x
        ⌈cw * historyRadius β * r⌉₊ (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))} then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ => by simp [interfaceIndicator]
  have hfin (a e : ℝ) (he : 0 ≤ e) (u : ℝ) (hu : 0 ≤ u) (ha : a = C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r)) :
      (a + C * A.card * (T * Real.exp (-c2 * historyRadius β * r))) * u ≤
        C * T * A.card * (Real.exp (-c2 * Real.rpow β (3 / 10) * r) + Real.exp (-c2 * historyRadius β * r)) * u := by
    apply mul_le_mul_of_nonneg_right _ hu
    have h1 : a ≤ C * T * A.card * Real.exp (-c2 * Real.rpow β (3 / 10) * r) := by
      rw [ha]
      calc _ ≤ C * A.card * Real.exp (-c2 * Real.rpow β (3 / 10) * r) :=
            mul_le_mul_of_nonneg_left he1 (mul_nonneg hC.le hAc)
        _ ≤ _ := by
            have := Real.exp_nonneg (-c2 * Real.rpow β (3 / 10) * r)
            nlinarith [mul_nonneg hC.le hAc, mul_nonneg (mul_nonneg hC.le hAc) this]
    nlinarith [mul_nonneg hC.le hAc, mul_nonneg (mul_nonneg hC.le hAc) he2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M o hA
    refine (hq1.1 M o hA).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hmono 1 zero_le_one _ (interfaceLocalityReferenceError_nonneg (Wfam U) cw β A r M)
    simpa using this
  · intro M A' hsep F G u v hu hv hF hG
    refine (hq1.2 M A' hsep F G u v hu hv hF hG).trans ?_
    have := hmono u hu _ (interfaceLocalityReferenceError_nonneg (Wfam U) cw β A r M)
    exact mul_le_mul_of_nonneg_right this hv
  · intro o hA
    unfold interfaceImageExpectationENN
    refine (hAnn (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r)) C
      (mul_nonneg (mul_nonneg hC.le hAc) (Real.exp_nonneg _)) hC.le _ ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · intro M
      refine (hq1.1 M o hA).trans (le_of_eq ?_)
      rw [herrsum M]
    · have := hfin (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r)) 0 le_rfl 1 zero_le_one rfl
      simpa using this
  · intro A' hsep F G u v hu hv hF hG
    unfold interfaceImageExpectationENN
    refine (hAnn (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) * u * v) (C * u * v)
      (by positivity) (by positivity) _ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro M
      calc _ ≤ ENNReal.ofReal ((C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
              C * interfaceLocalityReferenceError (Wfam U) cw β A r M) * u * v) :=
            ENNReal.ofReal_le_ofReal (hq1.2 M A' hsep (F M) (G M) u v hu hv (hF M) (hG M))
        _ = _ := by
            rw [herrsum M]
            congr 1
            ring
    · have := hfin (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r)) 0 le_rfl (u * v)
        (mul_nonneg hu hv) rfl
      nlinarith [this, mul_nonneg hC.le hAc, mul_nonneg hu hv]

/-- **The perturbed conditional locality from the connection step, the witness tail and the
unconditional properties of the enlargement.** PROVEN UNDER FURTHER ASSUMPTIONS: `hE`
(`InterfaceEnlargementPropsAll`: clauses (i), (iv) and the reference-face clause of the specification
of the witness enlargement; unconditional for the concrete enlargement), `hin` (`InterfaceQuenchedAnalyticInputs`: the
enhanced a priori budget and the witness alternative of the connecting-union estimate for the
concrete groups and marks, as in the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]) and `ht` (the interacting witness tail);
all three are RG-side outputs and none is proved here. -/
theorem interfaceConditionalLocality_of_budget_witness_tail {Wfam : InterfaceSixClassFamily}
    {enlarge : InterfaceSixClassEnlargement} (hE : InterfaceEnlargementPropsAll enlarge)
    (hin : InterfaceQuenchedAnalyticInputs Wfam enlarge) (ht : InterfaceInteractingWitnessTail Wfam) :
    InterfaceConditionalLocalityStatement Wfam enlarge :=
  interfaceConditionalLocality_of_quenched_and_witnessTail Wfam enlarge
    (interfaceQuenchedLocality_of_budget_witness hE hin) ht

end

end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfaceConditionalLocalityStatement` and the annealed assembly

Source: Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] (all four clauses),
the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] (annealing), witness tail
eq. (6.15) [`eq:history-witness-tail`].
`InterfaceConditionalLocalityStatement Wfam enlarge` is the successor of
`InterfacePerturbedConditionalLocalityStatement` (free parameters without the perturbation
argument) with the types: the family `Wfam U β n Θ₁ Θ₂` (`𝒲_n^U`) and the enlargement
`enlarge U β M` depend on the perturbation `U`. Clauses (1), (2): as in `InterfaceQuenchedLocalityStatement`;
clauses (3), (4): the image-law averages (`interfaceImageExpectationENN`, `interfaceImageMeasure`) of the
TV and of the covariance magnitude are at most `C|A|(e^{-cβ^{3/10}r} + e^{-cRr})` (times `u v`), with the
same constants. `InterfaceInteractingWitnessTail Wfam`: `ν^U(B_x^U(s)) ≤ C e^{-c max(s, B)}` for
`s ≥ 1`, large tori in `K` (RG side, NOT proved). Both are parameter-dependent Props (schemas until the
concrete `Wfam`, `enlarge` exist). `interfaceConditionalLocality_of_quenched_and_witnessTail`
(PROVEN UNDER FURTHER ASSUMPTIONS: the quenched clauses, the tail): constants `C·max(1, C_t)`,
`min(c, c_t c_w)`, thresholds `max(β₀, β_t)`, `max(n₀, N)`. It uses only `ν(univ) ≤ 1`
(`interfaceImageMeasure_univ_le_one`); that `ν` is a probability measure for `β ≥ β₀(U)` is
`interfaceImageMeasure_isProbabilityMeasure` (file `InterfaceImageMeasureProbability`).
`interfaceConditionalLocality_of_budget_witness_tail` (PROVEN UNDER FURTHER ASSUMPTIONS: `hE`, the
two analytic inputs `InterfaceQuenchedAnalyticInputs`, the tail). Axioms: `[propext, Classical.choice,
Quot.sound]`.
-/

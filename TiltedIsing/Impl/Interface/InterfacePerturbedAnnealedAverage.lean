-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement

/-! # Annealed averaging of the quenched conditional-locality bounds

the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: averaging the conditional
total-variation and covariance bounds over the image law, with the witness tail
eq. (6.15) [`eq:history-witness-tail`] at `s = c R r`, gives the annealed estimate
eq. (6.29) [`eq:sos-annealed-locality`]. This module proves that step: the two annealed clauses
of `InterfacePerturbedConditionalLocalityStatement` follow from its two quenched clauses and the
witness tail.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

namespace InterfaceDiscreteMeasurable

-- The power-set structure on the tilings is discrete (scoped).
scoped instance {n Θ₁ Θ₂ : ℕ+} : DiscreteMeasurableSpace (RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end InterfaceDiscreteMeasurable

open scoped InterfaceDiscreteMeasurable

/-- Integration of a pointwise bound `a + b Σ_x 1_{B_x}` against a measure of total mass at most
one on a discrete measurable space. -/
theorem interfaceLintegral_le_of_indicator_bound {τ X : Type*} [MeasurableSpace τ]
    [DiscreteMeasurableSpace τ] (ν : Measure τ) (hν : ν Set.univ ≤ 1) (A : Finset X)
    (B : X → Set τ) (g : τ → ℝ≥0∞) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ M, g M ≤ ENNReal.ofReal (a + b * ∑ x ∈ A, if M ∈ B x then (1 : ℝ) else 0)) :
    ∫⁻ M, g M ∂ν ≤ ENNReal.ofReal a + ENNReal.ofReal b * ∑ x ∈ A, ν (B x) := by
  have hpt : ∀ M, g M ≤ ENNReal.ofReal a + ENNReal.ofReal b *
      ∑ x ∈ A, (B x).indicator (fun _ => (1 : ℝ≥0∞)) M := by
    intro M
    refine (hg M).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add ha (mul_nonneg hb (Finset.sum_nonneg fun x _ => by
        split_ifs <;> norm_num)),
      ENNReal.ofReal_mul hb, ENNReal.ofReal_sum_of_nonneg (fun x _ => by split_ifs <;> norm_num)]
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : M ∈ B x <;> simp [Set.indicator, h]
  calc ∫⁻ M, g M ∂ν ≤ ∫⁻ M, (ENNReal.ofReal a + ENNReal.ofReal b *
      ∑ x ∈ A, (B x).indicator (fun _ => (1 : ℝ≥0∞)) M) ∂ν := lintegral_mono hpt
    _ = ENNReal.ofReal a * ν Set.univ + ENNReal.ofReal b * ∑ x ∈ A, ν (B x) := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul _ (Finset.measurable_sum _ fun x _ =>
          measurable_const.indicator (MeasurableSet.of_discrete)),
        lintegral_finsetSum _ fun x _ =>
          measurable_const.indicator (MeasurableSet.of_discrete)]
      refine congrArg (fun t => ENNReal.ofReal a * ν Set.univ + ENNReal.ofReal b * t) ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [lintegral_indicator MeasurableSet.of_discrete]
      simp
    _ ≤ _ := by
      gcongr
      calc ENNReal.ofReal a * ν Set.univ ≤ ENNReal.ofReal a * 1 := by gcongr
        _ = ENNReal.ofReal a := mul_one _

/-- The image law has total mass at most one (it is zero when the normalizer is zero or infinite). -/
theorem interfaceImageMeasure_univ_le_one {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) :
    interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn Set.univ ≤ 1 := by
  unfold interfaceImageMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      (interfaceImageMass U β hn M • Measure.dirac M) Set.univ = interfaceImageMass U β hn M := by
    intro M
    simp
  simp_rw [h]
  simp only [smul_eq_mul]
  by_cases h0 : ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn M = 0
  · rw [h0]; simp
  by_cases hT : ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn M = ⊤
  · rw [hT]; simp
  · rw [ENNReal.inv_mul_cancel h0 hT]

/-- The integral of a pointwise indicator bound, with each witness probability at most `t`. -/
theorem interfaceLintegral_le_of_witness_bound {τ X : Type*} [MeasurableSpace τ]
    [DiscreteMeasurableSpace τ] (ν : Measure τ) (hν : ν Set.univ ≤ 1) (A : Finset X)
    (B : X → Set τ) (g : τ → ℝ≥0∞) (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hg : ∀ M, g M ≤ ENNReal.ofReal (a + b * ∑ x ∈ A, if M ∈ B x then (1 : ℝ) else 0))
    (hB : ∀ x ∈ A, ν (B x) ≤ ENNReal.ofReal t) :
    ∫⁻ M, g M ∂ν ≤ ENNReal.ofReal (a + b * A.card * t) := by
  refine (interfaceLintegral_le_of_indicator_bound ν hν A B g a b ha hb hg).trans ?_
  have hs : ∑ x ∈ A, ν (B x) ≤ A.card • ENNReal.ofReal t := Finset.sum_le_card_nsmul _ _ _ hB
  calc ENNReal.ofReal a + ENNReal.ofReal b * ∑ x ∈ A, ν (B x)
      ≤ ENNReal.ofReal a + ENNReal.ofReal b * (A.card • ENNReal.ofReal t) := by gcongr
    _ = ENNReal.ofReal (a + b * A.card * t) := by
      rw [nsmul_eq_mul, ENNReal.ofReal_add ha (by positivity),
        ENNReal.ofReal_mul (mul_nonneg hb (Nat.cast_nonneg _)), ENNReal.ofReal_mul hb,
        ENNReal.ofReal_natCast, mul_assoc]

/-- The quenched clauses (1) and (2) of `InterfacePerturbedConditionalLocalityStatement`,
Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], without the annealed clauses. -/
def InterfacePerturbedConditionalLocalityQuenchedStatement
    (Wfam : InterfaceWitnessFamily) (enlarge : InterfaceEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c cw cstar β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < cw ∧ 0 < cstar ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (r : ℕ), (r : ℝ) ≤ cstar * (n : ℝ) →
        ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (o : FlatDiagonalTorus n Θ₁ Θ₂),
            A ⊆ sosTriangleBall n Θ₁ Θ₂ o ((r : ℝ) / 2) →
            interfaceEventTV (interfaceCompleteMeasure U β hn M (enlarge β M) A)
                (interfaceRestrictedMeasure U β hn M (enlarge β M) o r A) ≤
              ENNReal.ofReal (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError Wfam cw β A r M)) ∧
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
            (A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            SosTriangleSetsSeparated A A' r →
            ∀ (F G : InterfaceObservationOf M → ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
            (∀ S, |F S| ≤ u) → (∀ S, |G S| ≤ v) →
            |interfaceCompleteCovariance U β hn M (enlarge β M) A A' F G| ≤
              (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError Wfam cw β A r M) * u * v)

theorem interfaceLocalityReferenceError_nonneg (Wfam : InterfaceWitnessFamily) (cw β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    0 ≤ interfaceLocalityReferenceError Wfam cw β A r M :=
  Finset.sum_nonneg fun x _ => by unfold interfaceIndicator; split_ifs <;> norm_num

/-- The proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the quenched clauses and the witness tail
eq. (6.15) [`eq:history-witness-tail`] give the full proposition, i.e. the annealed
clauses eq. (6.29) [`eq:sos-annealed-locality`]. -/
theorem interfacePerturbedConditionalLocality_of_quenched_and_witnessTail
    (Wfam : InterfaceWitnessFamily) (enlarge : InterfaceEnlargement)
    (hq : InterfacePerturbedConditionalLocalityQuenchedStatement Wfam enlarge)
    (ht : InterfaceInteractingWitnessTailStatement Wfam) :
    InterfacePerturbedConditionalLocalityStatement Wfam enlarge := by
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
        {M | interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x ⌈cw * historyRadius β * r⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))} ≤
        ENNReal.ofReal (T * Real.exp (-c2 * historyRadius β * r)) := by
    intro x
    have hfin : interfaceImageMeasure U β hn3
        {M | interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x ⌈cw * historyRadius β * r⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans (interfaceImageMeasure_univ_le_one U β hn3))
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    change interfaceInteractingWitnessProbability U Wfam β hn3 x ⌈cw * historyRadius β * r⌉₊ ≤ _
    have hprob1 : interfaceInteractingWitnessProbability U Wfam β hn3 x ⌈cw * historyRadius β * r⌉₊ ≤ 1 := by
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
      (hg : ∀ M, g M ≤ ENNReal.ofReal (a + b * ∑ x ∈ A, if M ∈ {M | interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x
        ⌈cw * historyRadius β * r⌉₊ (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))} then (1 : ℝ) else 0)) :
      ∫⁻ M, g M ∂(interfaceImageMeasure U β hn3) ≤ ENNReal.ofReal (a + b * A.card * (T * Real.exp (-c2 * historyRadius β * r))) :=
    interfaceLintegral_le_of_witness_bound _ (interfaceImageMeasure_univ_le_one U β hn3) A
      (fun x => {M | interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x ⌈cw * historyRadius β * r⌉₊
        (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))}) g a b _ ha hb
      (mul_nonneg hTpos.le he2) hg (fun x _ => hwit x)
  have herrsum (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceLocalityReferenceError Wfam cw β A r M = ∑ x ∈ A, if M ∈ {M | interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x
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
    have := hmono 1 zero_le_one _ (interfaceLocalityReferenceError_nonneg Wfam cw β A r M)
    simpa using this
  · intro M A' hsep F G u v hu hv hF hG
    refine (hq1.2 M A' hsep F G u v hu hv hF hG).trans ?_
    have := hmono u hu _ (interfaceLocalityReferenceError_nonneg Wfam cw β A r M)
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
              C * interfaceLocalityReferenceError Wfam cw β A r M) * u * v) :=
            ENNReal.ofReal_le_ofReal (hq1.2 M A' hsep (F M) (G M) u v hu hv (hF M) (hG M))
        _ = _ := by
            rw [herrsum M]
            congr 1
            ring
    · have := hfin (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r)) 0 le_rfl (u * v)
        (mul_nonneg hu hv) rfl
      nlinarith [this, mul_nonneg hC.le hAc, mul_nonneg hu hv]

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfacePerturbedConditionalLocality_of_quenched_and_witnessTail`

Source: the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("Averaging over the perturbed image law gives the bound in `eq:sos-annealed-locality`, with the same observable factor for the covariance"; "`eq:history-witness-tail` gives the averaged bounds"). Conditional helper (name contains `_of_`); it is a
proof step, not a source result.

Lean statement: for every witness family `Wfam` and enlargement `enlarge`,
`InterfacePerturbedConditionalLocalityQuenchedStatement Wfam enlarge` (clauses 1 and 2 of the
proposition) and `InterfaceInteractingWitnessTailStatement Wfam` imply
`InterfacePerturbedConditionalLocalityStatement Wfam enlarge` (all four clauses).
Constants: from `C, c` (quenched) and `C_t, c_t` (tail) the new constants are `C·max(1,C_t)` and
`min(c, c_t·cw)`; the thresholds are `max β₀ β_t` and `max n₀ N`; `cw`, `c_*` are unchanged. Both
quenched clauses are weakened monotonically to the new constants. The case `⌈cw R r⌉ = 0` is
handled by the trivial bound `ν(B) ≤ 1` (no size-one property of the witness family is used).
No premise beyond the two named hypotheses.
-/

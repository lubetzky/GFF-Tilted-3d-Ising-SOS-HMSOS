-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceHorizontalFaceEvent
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional

/-! # The Palm identity of the diagonal history law

Proposition 6.19 [`prop:physical-interface-law`]: its rooting statement is that of `prop:history-rooting` at depth three, namely that the physical law, in the common lift `φ(o)=0`, is the diagonal law conditioned on the horizontal face `A_3(o)`, an event of probability `n^2/N_0`.

The diagonal history law is realized on the joint carrier by the coupling `interfaceCouplingOf`
(`Transfer/InterfaceCoupling.lean`) of the encoded configuration `interfaceJointEncode U β M X` with a
reading of the physical history.  Here the reading is the face-rooted history `interfacePalmHistory`:
for a pair `(M, X)` whose diagonal history lies in the horizontal-face event, it is the physical
history `(I, S, H, phi)` of the unique face-rooted representative of its diagonal orbit, i.e. of the
common-rooted history of the sampling correspondence (`physicalInterfaceDiagonalCommonRootSectionEquiv`)
rerooted by `phi(0)` (`interfaceCommonRootPhysicalHistory`, the law `Q_n` of
`interfaceReferenceRootedHistoryLawSequence` is its image under `interfacePhysicalHistoryShift 0`);
outside the event it is a junk constant.  `interface_palm_identity` proves that the coupling of the
horizontal-face event `interfaceJointHorizontalFace` of the encoded configuration with a history event
`B` has mass `n^2/N_0` times the `phi(0)`-rooted physical law of `B`.

Ingredients: the pair weight identity and the reindexing to the diagonal carrier
(`Transfer/InterfaceCouplingDiagonal.lean`), the identification of the two horizontal-face events
(`Transfer/InterfaceHorizontalFaceEvent.lean`), and the sampling correspondence
`physicalInterface_samplingStationarity` (partition identity, face probability `n^2/N_0`, expectation
under the common-root equivalence), with the Gibbs normalization of the rooted physical law.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Sos TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

theorem interfacePerturbedWeight_eq_gibbs {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hβ : β ≠ 0)
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    interfacePerturbedWeight U β hn φ hφ I.1 =
      ENNReal.ofReal (Real.exp (β * torusArea n Θ₁ Θ₂)) *
        ENNReal.ofReal (Real.exp (-β * interfacePerturbedPhysicalEnergy U β hn φ hφ I)) := by
  unfold interfacePerturbedWeight interfacePerturbedPhysicalEnergy
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem interfaceRootLaw_shift_apply {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hβ : β ≠ 0)
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (B : Set InterfacePhysicalHistory) (hB : MeasurableSet B) :
    ((interfacePhysicalHistoryRootLaw U β hn φ hφ).map (interfacePhysicalHistoryShift 0)) B =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, physicalInterfaceRootProbability U β hn φ hφ I *
        B.indicator 1 (interfacePhysicalHistoryShift 0 (interfacePhysicalHistoryOfRoot I)) := by
  rw [Measure.map_apply (measurable_interfacePhysicalHistoryShift 0) hB]
  unfold interfacePhysicalHistoryRootLaw TiltedIsing.gibbsLaw
  rw [Measure.smul_apply, Measure.sum_apply _ ((measurable_interfacePhysicalHistoryShift 0) hB)]
  simp only [smul_eq_mul]
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (β * torusArea n Θ₁ Θ₂)) with hc
  set g : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ := fun I =>
    ENNReal.ofReal (Real.exp (-β * interfacePerturbedPhysicalEnergy U β hn φ hφ I)) with hg
  have hc0 : c ≠ 0 := by simp [hc, Real.exp_pos]
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw : ∀ I, interfacePerturbedWeight U β hn φ hφ I.1 = c * g I :=
    fun I => interfacePerturbedWeight_eq_gibbs U β hβ hn φ hφ I
  have hZ : physicalInterfaceRootPartitionENN U β hn φ hφ = c * ∑' I, g I := by
    unfold physicalInterfaceRootPartitionENN
    simp_rw [hw]
    rw [ENNReal.tsum_mul_left]
  have hp : ∀ I, physicalInterfaceRootProbability U β hn φ hφ I = (∑' I, g I)⁻¹ * g I := by
    intro I
    unfold physicalInterfaceRootProbability
    rw [hZ, hw I, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hcT)]
    calc c * g I * (c⁻¹ * (∑' I, g I)⁻¹) = (c * c⁻¹) * ((∑' I, g I)⁻¹ * g I) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hc0 hcT, one_mul]
  simp_rw [hp]
  rw [tsum_univ (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => g I)] 
  rw [tsum_univ (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
    (ENNReal.ofReal (Real.exp (-β * interfacePerturbedPhysicalEnergy U β hn φ hφ I)) •
      Measure.dirac (interfacePhysicalHistoryOfRoot I)) (interfacePhysicalHistoryShift 0 ⁻¹' B)),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun I => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ ((measurable_interfacePhysicalHistoryShift 0) hB)]
  by_cases h : interfacePhysicalHistoryShift 0 (interfacePhysicalHistoryOfRoot I) ∈ B <;>
    simp [Set.indicator, h, hg, mul_comm]

/-- The physical history of a common-rooted history, rerooted by `φ(0)`. -/
noncomputable def interfaceCommonRootPhysicalHistory (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    InterfacePhysicalHistory :=
  interfacePhysicalHistoryShift 0 (interfacePhysicalHistoryOfRoot
    ((physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P))

noncomputable def interfaceDiagPalmHistory (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    InterfacePhysicalHistory :=
  if h : physicalInterfaceDiagonalHorizontalFaceEvent D then
    interfaceCommonRootPhysicalHistory
      ((physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm ⟨D, h⟩)
  else ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩

noncomputable def interfacePalmHistory (p : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) :
    InterfacePhysicalHistory :=
  interfaceDiagPalmHistory (interfacePairEquiv n Θ₁ Θ₂ p)

theorem interfaceCommonRootPhysicalHistory_equiv (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    interfaceCommonRootPhysicalHistory
        (physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I) =
      interfacePhysicalHistoryShift 0 (interfacePhysicalHistoryOfRoot I) := by
  unfold interfaceCommonRootPhysicalHistory
  rw [Equiv.symm_apply_apply]

theorem interface_palm_identity {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
      (B : Set InterfacePhysicalHistory), MeasurableSet B →
      interfaceCouplingOf (Θ₁ := Θ₁) (Θ₂ := Θ₂) interfacePalmHistory U β hn
          (interfaceJointHorizontalFace ×ˢ B) =
        ENNReal.ofReal (((n : ℕ) : ℝ) ^ 2 /
            ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)) *
          ((interfacePhysicalHistoryRootLaw U β hn φ hφ).map (interfacePhysicalHistoryShift 0)) B := by
  obtain ⟨β₁, hβ₁⟩ := physicalInterface_samplingStationarity U
  obtain ⟨β₂, hβ₂⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  refine ⟨max (max β₁ β₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ hn φ hφ B hB
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβpos : β ≠ 0 := by
    have : (1 : ℝ) ≤ β := (le_max_right _ _).trans hβ
    linarith
  obtain ⟨_, _, hprob, hexp, _⟩ := hβ₁ hn φ hφ β hβ1
  have hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞ := fun M =>
    let h := hβ₂ β hβ2 (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) hn M.1 M.2
    ⟨h.1, h.2.1⟩
  have hmeas : MeasurableSet (interfaceJointHorizontalFace ×ˢ B :
      Set (InterfaceJointLimitConfiguration × InterfacePhysicalHistory)) :=
    measurableSet_interfaceJointHorizontalFace.prod hB
  rw [interfaceCouplingOf_apply_diagonal interfacePalmHistory U β hn hZ _ hmeas]
  -- the summand
  have hsum : (∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
      if (let p := (interfacePairEquiv n Θ₁ Θ₂).symm D;
          interfacePairReadWith interfacePalmHistory U β p.1 p.2) ∈ interfaceJointHorizontalFace ×ˢ B then
        physicalInterfaceDiagonalHistoryWeight U β hn D else 0) =
      ∑' D : PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂,
        physicalInterfaceDiagonalHistoryWeight U β hn D.1 *
          (B.indicator 1 (interfaceCommonRootPhysicalHistory
            ((physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm D))) := by
    have hpt : ∀ D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
        (if (let p := (interfacePairEquiv n Θ₁ Θ₂).symm D;
            interfacePairReadWith interfacePalmHistory U β p.1 p.2) ∈
              interfaceJointHorizontalFace ×ˢ B then
          physicalInterfaceDiagonalHistoryWeight U β hn D else 0) =
        ({D | physicalInterfaceDiagonalHorizontalFaceEvent D} : Set _).indicator
          (fun D => physicalInterfaceDiagonalHistoryWeight U β hn D *
            B.indicator 1 (interfaceDiagPalmHistory D)) D := by
      intro D
      have h1 := interfaceJointHorizontalFace_iff_event U β ((interfacePairEquiv n Θ₁ Θ₂).symm D)
      rw [Equiv.apply_symm_apply] at h1
      have h2 : interfacePalmHistory ((interfacePairEquiv n Θ₁ Θ₂).symm D) =
          interfaceDiagPalmHistory D := by
        unfold interfacePalmHistory; rw [Equiv.apply_symm_apply]
      have h3 : (let p := (interfacePairEquiv n Θ₁ Θ₂).symm D;
          interfacePairReadWith interfacePalmHistory U β p.1 p.2) ∈
            interfaceJointHorizontalFace ×ˢ B ↔
          (physicalInterfaceDiagonalHorizontalFaceEvent D ∧ interfaceDiagPalmHistory D ∈ B) := by
        simp only [Set.mem_prod, interfacePairReadWith]
        rw [h1]
        exact and_congr Iff.rfl (by rw [← h2])
      by_cases hE : physicalInterfaceDiagonalHorizontalFaceEvent D <;>
        by_cases hB' : interfaceDiagPalmHistory D ∈ B <;>
        simp [h3, hE, hB', Set.indicator]
    calc _ = ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
          ({D | physicalInterfaceDiagonalHorizontalFaceEvent D} : Set _).indicator
            (fun D => physicalInterfaceDiagonalHistoryWeight U β hn D *
              B.indicator 1 (interfaceDiagPalmHistory D)) D := tsum_congr hpt
      _ = ∑' D : ↥({D | physicalInterfaceDiagonalHorizontalFaceEvent D} : Set _),
          physicalInterfaceDiagonalHistoryWeight U β hn D.1 *
            B.indicator 1 (interfaceDiagPalmHistory D.1) :=
        (tsum_subtype ({D | physicalInterfaceDiagonalHorizontalFaceEvent D} : Set _)
          (fun D => physicalInterfaceDiagonalHistoryWeight U β hn D *
            B.indicator 1 (interfaceDiagPalmHistory D))).symm
      _ = _ := by
        refine tsum_congr fun D => ?_
        congr 2
        unfold interfaceDiagPalmHistory
        have hD : physicalInterfaceDiagonalHorizontalFaceEvent D.1 := D.2
        simp only [hD, ↓reduceDIte]
        rfl
  refine Eq.trans (?_ : _ = (physicalInterfaceDiagonalHistoryPartitionENN (n := n)
    (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)⁻¹ *
      ∑' D : PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂,
        physicalInterfaceDiagonalHistoryWeight U β hn D.1 *
          (B.indicator 1 (interfaceCommonRootPhysicalHistory
            ((physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm D)))) ?_
  · congr 1
    convert hsum
  set g : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞ :=
    fun P => B.indicator 1 (interfaceCommonRootPhysicalHistory P) with hgdef
  have h4 := hexp g
  have hnum : physicalInterfaceDiagonalHorizontalFaceExpectationENN U β hn φ hφ g =
      (physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)⁻¹ *
        ∑' D : PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂,
          physicalInterfaceDiagonalHistoryWeight U β hn D.1 *
            (B.indicator 1 (interfaceCommonRootPhysicalHistory
              ((physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm D))) := by
    unfold physicalInterfaceDiagonalHorizontalFaceExpectationENN
    rw [div_eq_mul_inv, mul_comm]
  rw [← hnum, interfaceRootLaw_shift_apply U β hβpos hn φ hφ B hB]
  have hr : 0 < (((n : ℕ) : ℝ) ^ 2 / ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)) := by
    have : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    positivity
  have hp0 : physicalInterfaceDiagonalHorizontalFaceProbabilityENN U β hn φ hφ ≠ 0 := by
    rw [hprob]; exact (ENNReal.ofReal_pos.mpr hr).ne'
  have hpT : physicalInterfaceDiagonalHorizontalFaceProbabilityENN U β hn φ hφ ≠ ⊤ := by
    rw [hprob]; exact ENNReal.ofReal_ne_top
  have h5' : ∀ (E S0 p : ℝ≥0∞), p ≠ 0 → p ≠ ⊤ → E / p = S0 → E = S0 * p := by
    intro E S0 p h0 hT h
    rw [← h, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel h0 hT, mul_one]
  have h5 := h5' _ _ _ hp0 hpT h4
  rw [h5, hprob]
  rw [mul_comm]
  refine congrArg _ (tsum_congr fun I => ?_)
  rw [hgdef]
  dsimp only
  rw [interfaceCommonRootPhysicalHistory_equiv]

/-- The root partition function is positive (the rooted carrier is nonempty). -/
theorem physicalInterfaceRootPartitionENN_ne_zero {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    physicalInterfaceRootPartitionENN U β hn φ hφ ≠ 0 := by
  obtain ⟨σ, hσ, hNB⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ 1
  let I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ := ⟨σ, ⟨1, hσ, hNB⟩⟩
  let R := physicalInterfaceRootOf I
  have hweight : 0 < interfacePerturbedWeight U β hn φ hφ R.1 := by
    unfold interfacePerturbedWeight
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact (lt_of_lt_of_le hweight (ENNReal.le_tsum (f := fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
    interfacePerturbedWeight U β hn φ hφ J.1) R)).ne'

/-- The `φ(0)`-rooted physical law is a probability measure when the root partition is finite. -/
theorem interfaceRootLaw_shift_univ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hβ : β ≠ 0)
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hfin : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤) :
    ((interfacePhysicalHistoryRootLaw U β hn φ hφ).map (interfacePhysicalHistoryShift 0))
      Set.univ = 1 := by
  rw [interfaceRootLaw_shift_apply U β hβ hn φ hφ Set.univ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  unfold physicalInterfaceRootProbability
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (physicalInterfaceRootPartitionENN_ne_zero U β hn φ hφ) hfin

/-- **Palm identity, conditional form** (Proposition 6.19 [`prop:physical-interface-law`]): the
horizontal-face event of the diagonal history law has probability `n²/N₀`, and conditionally on it
the law of the face-rooted physical history is the `φ(0)`-rooted physical law `Q_n`. -/
theorem interface_palm_conditional {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
      interfaceCouplingOf (Θ₁ := Θ₁) (Θ₂ := Θ₂) interfacePalmHistory U β hn
          (interfaceJointHorizontalFace ×ˢ Set.univ) =
        ENNReal.ofReal (((n : ℕ) : ℝ) ^ 2 /
          ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)) ∧
      ∀ B : Set InterfacePhysicalHistory, MeasurableSet B →
        ProbabilityTheory.cond (interfaceCouplingOf (Θ₁ := Θ₁) (Θ₂ := Θ₂) interfacePalmHistory U β hn)
            (interfaceJointHorizontalFace ×ˢ Set.univ) (Set.univ ×ˢ B) =
          ((interfacePhysicalHistoryRootLaw U β hn φ hφ).map (interfacePhysicalHistoryShift 0)) B := by
  obtain ⟨β₁, hβ₁0, hβ₁⟩ := interface_palm_identity U
  obtain ⟨β₂, hβ₂⟩ := physicalInterface_samplingStationarity U
  refine ⟨max β₁ β₂, lt_of_lt_of_le hβ₁0 (le_max_left _ _), fun β hβ n Θ₁ Θ₂ hn φ hφ => ?_⟩
  have hb1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hb2 : β₂ ≤ β := (le_max_right _ _).trans hβ
  have hβpos : β ≠ 0 := by
    have := lt_of_lt_of_le hβ₁0 hb1
    exact this.ne'
  obtain ⟨hfin, _, _, _, _⟩ := hβ₂ hn φ hφ β hb2
  have hQ := interfaceRootLaw_shift_univ U β hβpos hn φ hφ hfin
  have hface := hβ₁ β hb1 hn φ hφ Set.univ MeasurableSet.univ
  rw [hQ, mul_one] at hface
  refine ⟨hface, fun B hB => ?_⟩
  have hr : 0 < (((n : ℕ) : ℝ) ^ 2 / ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)) := by
    have : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    positivity
  rw [ProbabilityTheory.cond_apply (measurableSet_interfaceJointHorizontalFace.prod MeasurableSet.univ),
    hface]
  have hinter : (interfaceJointHorizontalFace ×ˢ (Set.univ : Set InterfacePhysicalHistory)) ∩
      (Set.univ ×ˢ B) = interfaceJointHorizontalFace ×ˢ B := by
    ext c; simp
  rw [hinter, hβ₁ β hb1 hn φ hφ B hB, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Off the junk branch (`3 ≤ n`) the `φ(0)`-rooted finite-volume physical law of the K4 contracts
(`interfaceReferenceRootedHistoryLawSequence`) is the rooted Gibbs law on the canonical reference
pushed by the rerooting `interfacePhysicalHistoryShift 0`. -/
theorem interfaceReferenceRootedHistoryLawSequence_of_three_le {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
    (hn : 3 ≤ (n : ℕ)) :
    interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n =
      (interfacePhysicalHistoryRootLaw U β hn (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
        (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2)).map
        (interfacePhysicalHistoryShift 0) := by
  unfold interfaceReferenceRootedHistoryLawSequence interfacePhysicalHistoryLawSequence
  simp only [dif_pos hn]

/-- **The Palm identity at the actual K4 laws** (Proposition 6.19 [`prop:physical-interface-law`];
the finite-volume content of `InterfaceDecoderFiniteVolumeAgreement`): for `β ≥ β₀`, every winding
sequence and `3 ≤ n`, the diagonal history law (the coupling of the joint law `P_n =
interfaceJointLaw` with the face-rooted physical history) conditioned on the horizontal-face event
`A₃(o)` has second marginal the `φ(0)`-rooted physical law `Q_n =
interfaceReferenceRootedHistoryLawSequence`, and the event has probability `n²/N₀`. -/
theorem interface_palm_conditional_actual {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)),
      interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) interfacePalmHistory U β hn
          (interfaceJointHorizontalFace ×ˢ Set.univ) =
        ENNReal.ofReal (((n : ℕ) : ℝ) ^ 2 /
          ((n : ℕ) * ((n : ℕ) + ((Θ n).1 : ℕ) + ((Θ n).2 : ℕ)) : ℕ)) ∧
      ∀ B : Set InterfacePhysicalHistory, MeasurableSet B →
        ProbabilityTheory.cond
            (interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) interfacePalmHistory U β hn)
            (interfaceJointHorizontalFace ×ˢ Set.univ) (Set.univ ×ˢ B) =
          interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n B := by
  obtain ⟨β₀, hβ₀, h⟩ := interface_palm_conditional U
  refine ⟨β₀, hβ₀, fun β hβ θ₁ θ₂ Θ n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h β hβ hn (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
    (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2)
  refine ⟨h1, fun B hB => ?_⟩
  rw [h2 B hB, interfaceReferenceRootedHistoryLawSequence_of_three_le U β θ₁ θ₂ Θ n hn]

/-! ## Statement

Source: Proposition 6.19 [`prop:physical-interface-law`]: its rooting statement is that of `prop:history-rooting` at depth three, namely that the physical law, in the common lift `φ(o)=0`, is the diagonal law conditioned on the horizontal face `A_3(o)`, an event of probability `n^2/N_0`.
Lean: `interface_palm_conditional_actual`.  For every admissible perturbation `U` there is `β₀ > 0`
such that for all `β ≥ β₀`, all `θ₁ θ₂`, all winding sequences `Θ` and all `n` with `3 ≤ n`
(quantifier order: `U`, `β₀`, `β`, `θ₁ θ₂ Θ n`; `β₀` independent of the torus, as in the sampling
correspondence): (i) the diagonal history coupling `interfaceCouplingOf interfacePalmHistory U β hn`
of the encoded configuration `interfaceJointEncode` with the face-rooted physical history gives the
event `interfaceJointHorizontalFace` (the reference lozenge at the origin has orientation `2`) mass
`n²/N₀` with `N₀ = n(n+Θ₁+Θ₂)`; (ii) conditionally on that event, for every measurable set `B` of
physical histories, the mass of `B` is `interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n B`,
the `phi(0)`-rooted finite-volume physical law `Q_n` of the K4 contracts.  The first marginal of the
coupling is the actual joint law `P_n` (`interfaceCouplingOf_map_fst`, `interfaceJointLaw_coe_of_large_beta`).
Premises: none (all discharged: normalizers by `interfacePerturbedPrimitiveLaw_of_positive_budget`,
finiteness and the face probability by `physicalInterface_samplingStationarity`).  NOT claimed: the
face-rooted history `interfacePalmHistory` is DEFINED through the common-root section of the sampling
correspondence; its explicit description as the unrooted reading `(I,S,H,phi_M)` translated by the
anchor of the origin is not proved here. -/

end

end TiltedIsing.Impl.Transfer

end

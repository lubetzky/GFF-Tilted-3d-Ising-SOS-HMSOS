-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementPrimitiveReduction
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementTails
import TiltedIsing.Impl.Transfer.InterfaceDisplacementPeriodicGeometry
import all TiltedIsing.Impl.Transfer.InterfaceActualWitnessTail
import TiltedIsing.Impl.Transfer.InterfacePrimitiveFatWitness
import all TiltedIsing.Impl.Transfer.InterfaceDisplacementNode
import Mathlib.Tactic
import all TiltedIsing.Impl.Transfer.InterfaceDisplacementFiniteBound
import TiltedIsing.Impl.Transfer.InterfaceLocalDecoding
import TiltedIsing.Impl.Transfer.InterfaceTransferSteps
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitMoments
import TiltedIsing.Impl.Transfer.InterfaceDisplacementSpinLimit

/-! # Interface displacement tails from the physical witness tail -/

public section

namespace TiltedIsing.Impl.Transfer.PhysicalRg

open Lozenge Sos Interface Ising MeasureTheory Filter Topology
open scoped Classical ENNReal InterfaceDiscreteMeasurable
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

section
open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

/-- The primitive-group tail at the physical interface history budget. -/
@[expose] def InterfacePrimitiveGroupTail {C₀ : ℕ} (U : InterfacePerturbation C₀) : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ), ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
          1 ≤ s → interfacePrimitiveGroupProbability U β hn x s ≤
            ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c s)
end

section
open Filter MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

/-- Derive the primitive-group tail from the prescribed-sector six-class witness tail. -/
theorem interfacePrimitiveGroupTail_of_imageWitnessTail {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hRG : Tail (interfaceImageMeasure U)) :
    InterfacePrimitiveGroupTail U := by
  intro K hK
  obtain ⟨C,c,hC,hc,hh⟩ := hRG K hK
  obtain ⟨β₁,hRG'⟩ := eventually_atTop.mp hh
  obtain ⟨β₂, hfat'⟩ := interfacePrimitiveFatWitness U
  obtain ⟨β₃, hthin⟩ := eventually_atTop.mp (interfacePrimitiveThinMass_le U)
  obtain ⟨β₄, hnorm⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  let C' := max 2 C
  let c' := min (1 / 64 : ℝ) c
  let β₀ := max 1 (max (max β₁ β₂) (max β₃ β₄))
  have hC' : 0 < C' := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hc' : 0 < c' := lt_min (by norm_num) hc
  have hβ₀ : 0 < β₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C', c', β₀, hC', hc', hβ₀, fun β hβ => ?_⟩
  have hβ₁ := ((le_max_left β₁ β₂).trans (le_max_left _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβ₂ := ((le_max_right β₁ β₂).trans (le_max_left _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβ₃ := ((le_max_left β₃ β₄).trans (le_max_right _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβ₄ := ((le_max_right β₃ β₄).trans (le_max_right _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβpos := hβ₀.trans_le hβ
  obtain ⟨N₁, hN₁⟩ := hRG' β hβ₁
  obtain ⟨N₂, hN₂⟩ := hfat' β hβ₂
  refine ⟨max N₁ N₂, fun n Θ₁ Θ₂ hN hslopes hn x s hs => ?_⟩
  have hN₁' := (le_max_left N₁ N₂).trans hN
  have hN₂' := (le_max_right N₁ N₂).trans hN
  have hprob (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceCompleteHistoryMeasure U β hn M Set.univ ≤ 1 := by
    have h := hnorm β hβ₄ (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) hn M.1 M.2
    exact (interfaceCompleteHistoryMeasure_isProbabilityMeasure U β hn M h.1 h.2.1).measure_univ.le
  have hW : interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s) ≤
      ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) (interfaceHistoryBudget β))) := by
    have h := hN₁ n Θ₁ Θ₂ hN₁' hslopes hn x s hs
    change (interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s)).toReal ≤ _ at h
    have hf : interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans (interfaceImageMeasure_univ_le_one U β hn))
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal h
  have hInput : InterfacePrimitiveGroupTailInputs U β (1 / 64) C c hn x s :=
    ⟨fun M => hthin β hβ₃ hn M x s,
      fun M X G hG hf hx hsG => hN₂ n Θ₁ Θ₂ hN₂' M X G hG hf x s hx hsG, hW⟩
  refine (interfacePrimitiveGroupProbability_le_of_tailInputs U β (1 / 64) C c hn x s
    hC.le hprob hInput).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold interfacePhysicalDisplacementTailBound
  rw [max_comm (interfaceHistoryBudget β) (s : ℝ)]
  apply add_le_add
  · apply mul_le_mul (le_max_left _ _) _ (Real.exp_nonneg _) hC'.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg s)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg hβpos.le _)
  · apply mul_le_mul (le_max_right _ _) _ (Real.exp_nonneg _) hC'.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
      ((Nat.cast_nonneg s : (0 : ℝ) ≤ s).trans
        (le_max_left (s : ℝ) (interfaceHistoryBudget β)))

end

section
open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped ENNReal

private def InterfaceFiniteDisplacementTail {C₀ : ℕ} (U : InterfacePerturbation C₀) : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ N : ℕ, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+),
        N ≤ (n : ℕ) →
        (((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)),
          ((((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ))) ∈ K →
        ∀ r : ℕ, 1 ≤ r → 2 * r ≤ (n : ℕ) →
          interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n
            (interfacePhysicalDisplacementEvent r) ≤
              ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)
private theorem interfaceFiniteDisplacementTail_of_primitiveGroupTail {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hGroup : InterfacePrimitiveGroupTail U) : InterfaceFiniteDisplacementTail U := by
  intro K hK
  obtain ⟨C, c, βG, hC, hc, _, hGroupAt⟩ := hGroup K hK
  obtain ⟨βP, _, hPalmAt⟩ := interfaceDisplacement_finite_le_primitiveGroup U
  have hcompact : IsCompact ((fun z : ℝ × ℝ => z.1 + z.2) '' K) :=
    hK.1.image (continuous_fst.add continuous_snd)
  obtain ⟨D, hD⟩ := hcompact.bddAbove
  let A := max 1 (1 + D)
  have hA : 0 < A := one_pos.trans_le (le_max_left _ _)
  refine ⟨A * C, c / 4, max 1 (max βG βP), mul_pos hA hC, by positivity, le_max_left _ _, ?_⟩
  intro β hβ
  have hβG : βG ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβP : βP ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hβnonneg : 0 ≤ β := zero_le_one.trans ((le_max_left _ _).trans hβ)
  obtain ⟨N, hN⟩ := hGroupAt β hβG
  refine ⟨max 3 N, ?_⟩
  intro θ₁ θ₂ Θ n hn hKratio r hr hrn
  have hn₃ : 3 ≤ (n : ℕ) := (le_max_left _ _).trans hn
  let s := (r + 3) / 4
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hrs : r ≤ 4 * s := by dsimp [s]; omega
  have hPrimitive := hN n (Θ n).1 (Θ n).2 ((le_max_right _ _).trans hn) hKratio hn₃
    (quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex 0)) s hs
  let faceMass : ℝ := ((n : ℕ) : ℝ) ^ 2 /
    ((n : ℕ) * ((n : ℕ) + ((Θ n).1 : ℕ) + ((Θ n).2 : ℕ)) : ℕ)
  have hnpos : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hFacePos : 0 < faceMass := by dsimp [faceMass]; positivity
  have hRatio : faceMass⁻¹ =
      1 + (((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
        (((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by
    dsimp [faceMass]
    push_cast
    rw [inv_div]
    field_simp
  have hFactorReal : faceMass⁻¹ ≤ A := by
    rw [hRatio]
    have hle := hD (Set.mem_image_of_mem (fun z : ℝ × ℝ => z.1 + z.2) hKratio)
    apply le_trans _ (le_max_right _ _)
    dsimp at hle
    linarith
  have hFactor : (ENNReal.ofReal faceMass)⁻¹ ≤ ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_inv_of_pos hFacePos]
    exact ENNReal.ofReal_le_ofReal hFactorReal
  refine (hPalmAt β hβP θ₁ θ₂ Θ n hn₃ r hr hrn).trans ?_
  have hTail := hPrimitive.trans (ENNReal.ofReal_le_ofReal
    (interfaceTailBound_rescale β C c hβnonneg hC.le hc.le r s hrs))
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C (c / 4) r) :=
      mul_le_mul' hFactor hTail
    _ = ENNReal.ofReal (interfacePhysicalDisplacementTailBound β (A * C) (c / 4) r) := by
      rw [← ENNReal.ofReal_mul hA.le]
      congr 1
      unfold interfacePhysicalDisplacementTailBound
      ring

end

section
open MeasureTheory Filter
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped ENNReal

/-- The finite and limiting displacement bounds in the common lift (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
@[expose] def InterfaceDisplacementEstimates {C₀ : ℕ} (U : InterfacePerturbation C₀) : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c η β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ 1 ≤ β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
        (∀ᶠ n : ℕ+ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ η * (n : ℕ) →
          interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n
            (interfacePhysicalDisplacementEvent r) ≤
              ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)) ∧
        ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
          InterfaceJointConvergesLocally
            (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
          InterfaceJointStationaryMixing μJ →
          InterfaceJointGroupsFinitePlanar μJ →
          InterfaceLocalDecoderData (interfaceJointLaw U β θ₁ θ₂ Θ)
            (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) μJ →
          InterfaceLimitDisplacementTails μJ β C c
end

section
open MeasureTheory Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

/-- Transfer the primitive-group tail to the finite and limiting common-lift displacements. -/
theorem interfaceDisplacementTails_of_primitiveGroupTail {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hGroup : InterfacePrimitiveGroupTail U) : InterfaceDisplacementEstimates U := by
  intro K hK
  by_cases hne : K.Nonempty
  · obtain ⟨a, b, ha, hbox⟩ := interfaceCompactSlopeBox K hK hne
    let K' : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
    have hK' : CompactPositiveSlopes K' := by
      refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
      intro p hp
      exact ⟨ha.trans_le hp.1.1, ha.trans_le hp.2.1⟩
    obtain ⟨C, c, β₁, hC, hc, hβ₁, hfinite⟩ :=
      interfaceFiniteDisplacementTail_of_primitiveGroupTail U hGroup K' hK'
    obtain ⟨β₂, hBase⟩ := interfaceLimit_base_hypotheses U
    obtain ⟨β₃, _, hGraph⟩ := interfacePhysicalLowerGraphs_eventually_actual U
    obtain ⟨β₄, _, hRoot⟩ := interfacePhysicalRooted_eventually_actual U
    obtain ⟨β₅, hProb⟩ := eventually_isProbabilityMeasure_interfaceReferenceRootedHistoryLawSequence U
    let β₀ := max β₁ (max β₂ (max β₃ (max β₄ β₅)))
    refine ⟨C, c, 1 / 2, β₀, hC, hc, by norm_num, hβ₁.trans (le_max_left _ _), ?_⟩
    intro β hβ θ₁ θ₂ hθ Θ hΘ
    have hB₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
    have hBrest : max β₂ (max β₃ (max β₄ β₅)) ≤ β := (le_max_right _ _).trans hβ
    have hB₂ : β₂ ≤ β := (le_max_left _ _).trans hBrest
    have hBrest' : max β₃ (max β₄ β₅) ≤ β := (le_max_right _ _).trans hBrest
    have hB₃ : β₃ ≤ β := (le_max_left _ _).trans hBrest'
    have hBrest'' : max β₄ β₅ ≤ β := (le_max_right _ _).trans hBrest'
    have hB₄ : β₄ ≤ β := (le_max_left _ _).trans hBrest''
    have hB₅ : β₅ ≤ β := (le_max_right _ _).trans hBrest''
    obtain ⟨ha₁, hb₁, ha₂, hb₂⟩ := hbox (θ₁, θ₂) hθ
    have hratio : ∀ᶠ n : ℕ+ in atTop,
        (((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)),
          ((((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ))) ∈ K' := by
      filter_upwards [hΘ.1 (Ioo_mem_nhds ha₁ hb₁), hΘ.2 (Ioo_mem_nhds ha₂ hb₂)] with n hn₁ hn₂
      exact ⟨⟨hn₁.1.le, hn₁.2.le⟩, ⟨hn₂.1.le, hn₂.2.le⟩⟩
    obtain ⟨N, hN⟩ := hfinite β hB₁
    let Q := interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ
    have hFinite : ∀ᶠ n : ℕ+ in atTop, ∀ r : ℕ, 1 ≤ r → 2 * r ≤ (n : ℕ) →
        Q n (interfacePhysicalDisplacementEvent r) ≤
          ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r) := by
      filter_upwards [hratio, eventually_ge_atTop (Nat.succPNat N)] with n hn hnN
      have hNn : N ≤ (n : ℕ) := by
        change (Nat.succPNat N : ℕ) ≤ (n : ℕ) at hnN
        rw [Nat.succPNat_coe] at hnN
        omega
      exact hN θ₁ θ₂ Θ n hNn hn
    refine ⟨?_, ?_⟩
    · filter_upwards [hFinite] with n hn
      intro r hr hnr
      apply hn r hr
      have hnr' : (2 : ℝ) * (r : ℝ) ≤ ((n : ℕ) : ℝ) := by linarith
      exact_mod_cast hnr'
    · intro μJ hconv hmix _hplanar hdecode
      obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ hθ
      obtain ⟨_, hpositive⟩ := hBase β hB₂ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
      have hcond := interfaceHorizontalConditioning_of_local
        (interfaceJointLaw U β θ₁ θ₂ Θ) μJ hconv (hpositive 2)
      have hLocal := interfacePhysicalHistoryLocalLimit_of_decoding hcond hdecode
        (hProb β hB₅ θ₁ θ₂ Θ)
      intro r hr
      have ht := interfacePhysicalDisplacementTail_limit_of_spinLocal Q _ hLocal
        (hGraph β hB₃ θ₁ θ₂ Θ) (hRoot β hB₄ θ₁ θ₂ Θ) β C c hFinite r hr
      have hEvent : MeasurableSet (interfacePhysicalDisplacementEvent r) :=
        measurable_interfacePhysicalDisplacementMagnitude 0 (measurableSet_Ici (a := r))
      rw [Measure.map_apply hdecode.measurable hEvent] at ht
      exact ht
  · refine ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, le_rfl, ?_⟩
    intro β hβ θ₁ θ₂ hθ
    exact (hne ⟨_, hθ⟩).elim
end

end TiltedIsing.Impl.Transfer.PhysicalRg

end

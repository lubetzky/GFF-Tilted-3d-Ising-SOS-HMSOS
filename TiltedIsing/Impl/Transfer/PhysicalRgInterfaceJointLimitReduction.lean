-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRestrictedAssembly
import TiltedIsing.Impl.Transfer.CoordinateMatrix
import all TiltedIsing.Impl.Interface.InterfaceConditionalLocality
import TiltedIsing.Impl.Interface.InterfaceQuenchedLocality
import TiltedIsing.Impl.Interface.InterfaceImageMeasureProbability
import all TiltedIsing.Impl.Transfer.InterfaceJointDiagonalLocality
import TiltedIsing.Impl.Transfer.InterfaceActualWitnessTail
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedBudget
import all TiltedIsing.Impl.Transfer.InterfaceJointDiagonalGeometricAnnealed
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeTarget
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalSeparation
import all TiltedIsing.Impl.Transfer.InterfaceJointDiagonalAnnealedInput
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalAnnealed
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRealization
import TiltedIsing.Impl.Probability.JointLimitTVEvents
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalCovariance
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalBase
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePhysicalSites
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeWindow
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalSector

/-! # The interface joint limit from the physical witness tail -/

public section

namespace TiltedIsing.Impl.Transfer.PhysicalRg

open Lozenge Sos Interface Ising MeasureTheory Filter Topology
open scoped Classical ENNReal InterfaceDiscreteMeasurable
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

section
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
open Interface
private def InterfaceWitnessTailAtSosBudget {C₀ : ℕ} (U : InterfacePerturbation C₀) (Wfam : InterfaceSixClassFamily) : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
        interfaceInteractingWitnessProbability U (Wfam U) β hn x s ≤
          C * Real.exp (-c * max (s : ℝ) (historyBudget β))
private def InterfaceWitnessLocalityEstimates {C₀ : ℕ} (U : InterfacePerturbation C₀) (Wfam : InterfaceSixClassFamily)
    (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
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
private theorem interfaceLocalityEstimates_of_quenched_and_witnessTail {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (Wfam : InterfaceSixClassFamily) (enlarge : InterfaceSixClassEnlargement)
    (hq : InterfaceQuenchedLocalityStatement Wfam enlarge)
    (ht : InterfaceWitnessTailAtSosBudget U Wfam) :
    InterfaceWitnessLocalityEstimates U Wfam enlarge := by
  intro K hK
  obtain ⟨C, c, cw, cs, β₀, hC, hc, hcw, hcs, hβ₀, hqβ⟩ := hq U K hK
  obtain ⟨Ct, ct, βt, hCt, hct, htβ⟩ := ht K hK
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
end

section
open TiltedIsing.Impl.Interface

private theorem interfaceLocalityEstimates_of_imageWitnessTail {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (htail : Tail (interfaceImageMeasure U)) :
    InterfaceWitnessLocalityEstimates U
      (fun {_} U β n a b => interfaceSixClassFamily U β n a b) interfaceWitnessEnlargementFn := by
  apply interfaceLocalityEstimates_of_quenched_and_witnessTail U _ _
    interfaceQuenchedLocalityStatement_concrete
  intro K hK
  obtain ⟨C, c, hC, hc, hh⟩ := htail K hK
  obtain ⟨β₀, htail⟩ := eventually_atTop.mp hh
  refine ⟨C, c, β₀, hC, hc, fun β hβ => ?_⟩
  obtain ⟨N, hN⟩ := htail β hβ
  refine ⟨N, fun n a b hn hslopes hn3 x s hs => ?_⟩
  refine (hN n a b hn hslopes hn3 x s hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (max_le_max_left _ (historyBudget_le_interfaceHistoryBudget β)) (neg_nonpos.mpr hc.le)
end

section
open MeasureTheory Filter
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal InterfaceDiscreteMeasurable

private theorem interfaceJointGeometricAnnealed_of_imageWitnessTail {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (htail : Tail (interfaceImageMeasure U)) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β ≥ β₀, ∀ (Θ : ℕ+ → ℕ+ × ℕ+),
        (∀ᶠ n : ℕ in atTop,
          ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
           (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ K) →
        ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), 25 ≤ r → interfaceKernelLawGood A r →
          ∀ᶠ n : ℕ in atTop, ∃ hn : 3 ≤ (n.succPNat : ℕ),
            let m := n.succPNat
            let T := A.image (fun x =>
              quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x))
            let o := flatTorusProjection m (Θ m).1 (Θ m).2 0
            interfaceImageExpectationENN U β hn (fun M =>
              interfaceEventTV
                (interfaceCompleteMeasure U β hn M (interfaceWitnessEnlargement U β M) T)
                (interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T)) ≤
              ENNReal.ofReal (C * A.card * (Real.exp (-c * Real.rpow β (3 / 10) * r) +
                Real.exp (-c * historyRadius β * r))) := by
  obtain ⟨C, c, cw, cs, β₀, hC, hc, _, hcs, hβ₀, hloc⟩ :=
    interfaceLocalityEstimates_of_imageWitnessTail U htail K hK
  refine ⟨C, c, β₀, hC, hc, hβ₀, fun β hβ Θ hΘ A r hr hg => ?_⟩
  obtain ⟨N, hN⟩ := hloc β hβ
  obtain ⟨L, hL⟩ := exists_nat_ge ((r : ℝ) / cs)
  filter_upwards [hΘ, eventually_ge_atTop (max 3 (max N L))] with n hslopes hn
  let m := n.succPNat
  have hn3 : 3 ≤ (m : ℕ) := le_trans ((le_max_left 3 _).trans hn) (Nat.le_succ _)
  have hnN : N ≤ (m : ℕ) :=
    le_trans (((le_max_left N L).trans (le_max_right 3 _)).trans hn) (Nat.le_succ _)
  have hnL : (L : ℝ) ≤ (m : ℕ) := by
    exact_mod_cast (show L ≤ (m : ℕ) from
      le_trans (((le_max_right N L).trans (le_max_right 3 _)).trans hn) (Nat.le_succ _))
  have hrn : (r : ℝ) ≤ cs * (m : ℕ) := by
    simpa only [mul_comm] using (div_le_iff₀ hcs).mp (hL.trans hnL)
  refine ⟨hn3, ?_⟩
  let tri (x : ℤ × ℤ) := quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x)
  have hbound := (hN m (Θ m).1 (Θ m).2 hnN hslopes hn3 r hrn (A.image tri)).2.2.1 _
    (interfaceJointWindow_subset_halfBall m (Θ m).1 (Θ m).2 A r hr hg)
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ((A.image tri).card : ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_image_le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le) (by positivity)
end

section
open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal InterfaceDiscreteMeasurable

private theorem interfaceJointRestrictedAnnealed_of_imageWitnessTail {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (htail : Tail (interfaceImageMeasure U)) :
    ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∃ Ca : ℝ, 0 < Ca ∧
      ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+),
        (∀ᶠ n : ℕ in atTop,
          ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
           (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ K) →
        ∀ (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ), interfaceKernelLawGood A r →
          ∀ (Kt : ℕ → Kernel (interfaceKernelLawPatch margin A r → InterfaceKernelLawV)
            (A → InterfaceKernelLawW)),
          (∀ n, IsMarkovKernel (Kt n)) →
          (∀ᶠ n : ℕ in atTop, ∀ (hn : 3 ≤ (n.succPNat : ℕ))
            (M : RootingVolumeTorusTiling n.succPNat (Θ n.succPNat).1 (Θ n.succPNat).2),
            let m := n.succPNat
            let enl := interfaceWitnessEnlargement U β M
            let T := A.image (fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x))
            Kt n ((interfaceKernelLawPatch margin A r).restrict (interfaceJointBaseField M)) =
              (interfaceRestrictedMeasure U β hn M enl (flatTorusProjection m (Θ m).1 (Θ m).2 0) r T).map
                (fun G => interfaceKernelLawPhysicalSites enl G A)) →
          ∀ᶠ n : ℕ in atTop,
            let law := interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
            let P := (law : Measure InterfaceJointLimitConfiguration)
            letI lawIsProbability : IsProbabilityMeasure P := law.property
            ∫ p, jointLimitTV (jointLimitConditional P A p.2)
              (Kt n ((interfaceKernelLawPatch margin A r).restrict p.2)) ∂P ≤
              Ca * A.card * (Real.exp (-(c * Real.rpow β (3 / 10) * r / 3)) +
                Real.exp (-(c * historyRadius β * r / 3))) := by
  obtain ⟨C, c, β₁, hC, hc, hβ₁, hgeom⟩ :=
    interfaceJointGeometricAnnealed_of_imageWitnessTail U K hK htail
  obtain ⟨β₂, htransfer⟩ := interfaceJointLaw_annealedTV_le_of_kernelRestrictedComparison U
  refine ⟨c, max β₁ β₂, hc, hβ₁.trans_le (le_max_left _ _), fun β hβ => ?_⟩
  have hb₁ := (le_max_left β₁ β₂).trans hβ
  have hb₂ := (le_max_right β₁ β₂).trans hβ
  have hβpos := hβ₁.trans_le hb₁
  let a := c * Real.rpow β (3 / 10)
  let b := c * historyRadius β
  have ha : 0 ≤ a := mul_nonneg hc.le (Real.rpow_nonneg hβpos.le _)
  have hb : 0 ≤ b := mul_nonneg hc.le (by unfold historyRadius; positivity)
  let Ca := max (2 * C) (2 * Real.exp (a * 25 / 3))
  refine ⟨Ca, (by positivity : 0 < 2 * C).trans_le (le_max_left _ _), ?_⟩
  intro θ₁ θ₂ Θ hΘ margin A r hg Kt hKt hrestrict
  by_cases hr : 25 ≤ r
  · filter_upwards [hgeom β hb₁ Θ hΘ A r hr hg, hrestrict]
      with n hbound hrest
    obtain ⟨hn, hbound⟩ := hbound
    dsimp only at hbound ⊢
    let d := C * A.card * (Real.exp (-(a * r)) + Real.exp (-(b * r)))
    have hd : 0 ≤ d := by positivity
    letI finiteMarkov : IsMarkovKernel (Kt n) := hKt n
    have h := htransfer β hb₂ θ₁ θ₂ Θ n.succPNat hn margin A r d (Kt n)
      (fun M _ => hrest hn M) (by simpa only [d, a, b, neg_mul] using hbound) hd
    refine h.trans ?_
    calc
      2 * d = 2 * C * A.card * (Real.exp (-(a * r)) + Real.exp (-(b * r))) := by
        dsimp [d]
        ring
      _ ≤ Ca * A.card * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3))) := by
        have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
        have hea : Real.exp (-(a * r)) ≤ Real.exp (-(a * r / 3)) :=
          Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha hr₀])
        have heb : Real.exp (-(b * r)) ≤ Real.exp (-(b * r / 3)) :=
          Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hb hr₀])
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (add_le_add hea heb) (by positivity) (by positivity)
  · apply Eventually.of_forall
    intro n
    dsimp only
    letI finiteMarkov : IsMarkovKernel (Kt n) := hKt n
    refine (interfaceJointLaw_annealedTV_le_smallWindow_of_markovKernel U β θ₁ θ₂ Θ n.succPNat margin A r
      (Kt n)).trans ?_
    have hr₀ : (r : ℝ) ≤ 25 := by exact_mod_cast (show r ≤ 25 by omega)
    have he : Real.exp (-(a * 25 / 3)) ≤ Real.exp (-(a * r / 3)) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hr₀)])
    calc
      2 * (A.card : ℝ) =
          (2 * Real.exp (a * 25 / 3)) * A.card * Real.exp (-(a * 25 / 3)) := by
        have hinv := Real.exp_add (a * 25 / 3) (-(a * 25 / 3))
        rw [add_neg_cancel, Real.exp_zero] at hinv
        calc
          _ = 2 * A.card * (Real.exp (a * 25 / 3) * Real.exp (-(a * 25 / 3))) := by rw [← hinv, mul_one]
          _ = _ := by ring
      _ ≤ Ca * A.card * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
          (he.trans (le_add_of_nonneg_right (Real.exp_nonneg _))) (by positivity) (by positivity)

end

section
open MeasureTheory ProbabilityTheory Filter TiltedIsing.Impl TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped InterfaceDiscreteMeasurable ENNReal Classical

private theorem interfaceJointCovariance_of_localityEstimates {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (hloc : InterfaceWitnessLocalityEstimates U
      (fun {_} U β n a b => interfaceSixClassFamily U β n a b) interfaceWitnessEnlargementFn) :
    ∃ c β₀ : ℝ, 0 < c ∧ ∀ β ≥ β₀, ∃ Cc : ℝ, 0 < Cc ∧
      ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+),
      (∀ᶠ n : ℕ in atTop,
        ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
         (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ K) →
      ∀ (f h : JointLimitCylinder (ℤ × ℤ) InterfaceJointLimitSurface)
        (r : ℕ) (g : JointDiagonalShift),
      (∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖) →
      ∀ᶠ n : ℕ in atTop,
        let law := interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
        letI lawIsProbability : IsProbabilityMeasure (law : Measure InterfaceJointLimitConfiguration) := law.property
        @jointLimitConditionalCovariance JointDiagonalShift (ℤ × ℤ) (ℤ × ℤ)
          InterfaceJointLimitBase InterfaceJointLimitSurface _ jointDiagonalSiteAction _ _ _ _ _
          law _ f h g ≤ Cc * f.bound * h.bound * f.window.card *
          (Real.exp (-(c * Real.rpow β (3 / 10) * r / 3)) +
            Real.exp (-(c * historyRadius β * r / 3))) := by
  obtain ⟨C, c, cw, cs, β₁, hC, hc, _, hcs, hβ₁, hloc⟩ := hloc K hK
  obtain ⟨β₂, hcov⟩ := interfaceJointLaw_conditionalCovariance_eq_largeBeta U
  refine ⟨c, max β₁ β₂, hc, fun β hβ => ?_⟩
  have hβ1 := (le_max_left β₁ β₂).trans hβ
  have hβ2 := (le_max_right β₁ β₂).trans hβ
  have hβpos := hβ₁.trans_le hβ1
  let a := c * Real.rpow β (3 / 10)
  let b := c * historyRadius β
  have ha : 0 ≤ a := mul_nonneg hc.le (Real.rpow_nonneg hβpos.le _)
  have hb : 0 ≤ b := mul_nonneg hc.le (by unfold historyRadius; positivity)
  let D := max (Real.exp (5 * a)) (Real.exp (5 * b))
  have hD : 0 < D := (Real.exp_pos _).trans_le (le_max_left _ _)
  obtain ⟨N, hN⟩ := hloc β hβ1
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro θ₁ θ₂ Θ hΘ f h r g hsep
  let h' := h.reindex (fun i => i + g.toAdd)
  let k := r / 3 - 4
  have hseparation := interfaceJointWindows_separated_eventually_of_norm Θ f.window h'.window r
    (by
      intro x hx y hy
      letI coordinateDecidableEq : DecidableEq (ℤ × ℤ) := Classical.decEq _
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact hsep x hx z hz)
  obtain ⟨L, hL⟩ := exists_nat_ge ((k : ℝ) / cs)
  filter_upwards [hΘ, hseparation, eventually_ge_atTop (max 3 (max N L))] with n hslopes hsep' hn
  dsimp only
  let m := n.succPNat
  have hn3 : 3 ≤ (m : ℕ) := by
    have := (le_max_left 3 (max N L)).trans hn
    change 3 ≤ n + 1
    omega
  have hnN : N ≤ (m : ℕ) := by
    have := ((le_max_left N L).trans (le_max_right 3 _)).trans hn
    change N ≤ n + 1
    omega
  have hnL : (L : ℝ) ≤ (m : ℕ) := by
    have := ((le_max_right N L).trans (le_max_right 3 _)).trans hn
    exact_mod_cast (show L ≤ n + 1 by omega)
  have hk : (k : ℝ) ≤ cs * (m : ℕ) := by
    have hp := (div_le_iff₀ hcs).mp (hL.trans hnL)
    linarith
  let tri := fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x)
  let F (M : RootingVolumeTorusTiling m (Θ m).1 (Θ m).2) (S : InterfaceObservationOf M) :=
    f.value (interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M) S f.window)
  let G (M : RootingVolumeTorusTiling m (Θ m).1 (Θ m).2) (S : InterfaceObservationOf M) :=
    h'.value (interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M) S h'.window)
  have hbound := (hN m (Θ m).1 (Θ m).2 hnN hslopes hn3 k hk (f.window.image tri)).2.2.2
    (h'.window.image tri) hsep' F G f.bound h.bound f.bound_nonneg h.bound_nonneg
    (fun _ _ => f.bounded _) (fun _ _ => h'.bounded _)
  rw [hcov β hβ2 θ₁ θ₂ Θ m hn3 f h g]
  let J (M : RootingVolumeTorusTiling m (Θ m).1 (Θ m).2) :=
    |interfaceCompleteCovariance U β hn3 M (interfaceWitnessEnlargement U β M)
      (f.window.image tri) (h'.window.image tri) (F M) (G M)|
  change (∫ M, J M ∂(interfaceImageMeasure U β hn3)) ≤ _
  have hJ : Measurable J := measurable_from_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    hJ.aestronglyMeasurable]
  have hfbound := f.bound_nonneg
  have hhbound := h.bound_nonneg
  have hreal := ENNReal.toReal_le_of_le_ofReal
    (show 0 ≤ C * (f.window.image tri).card *
      (Real.exp (-(a * k)) + Real.exp (-(b * k))) * f.bound * h.bound by positivity)
    (show (∫⁻ M, ENNReal.ofReal (J M) ∂(interfaceImageMeasure U β hn3)) ≤ _ from by
      change (∫⁻ M, ENNReal.ofReal (J M) ∂(interfaceImageMeasure U β hn3)) ≤
        ENNReal.ofReal (C * (f.window.image tri).card *
          (Real.exp (-c * Real.rpow β (3 / 10) * k) +
            Real.exp (-c * historyRadius β * k)) * f.bound * h.bound) at hbound
      simpa only [a, b, neg_mul] using hbound)
  have hkr : (r : ℝ) ≤ 3 * (k : ℝ) + 15 := by
    exact_mod_cast (show r ≤ 3 * k + 15 by dsimp [k]; omega)
  have hexp (x : ℝ) (hx : 0 ≤ x) (hxD : Real.exp (5 * x) ≤ D) :
      Real.exp (-(x * k)) ≤ D * Real.exp (-(x * r / 3)) := by
    calc
      _ ≤ Real.exp (5 * x - x * r / 3) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hkr)]
      _ ≤ _ := by
        rw [show 5 * x - x * r / 3 = 5 * x + -(x * r / 3) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hxD (Real.exp_nonneg _)
  have hsum : Real.exp (-(a * k)) + Real.exp (-(b * k)) ≤
      D * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3))) := by
    rw [mul_add]
    exact add_le_add (hexp a ha (le_max_left _ _)) (hexp b hb (le_max_right _ _))
  have hcard : ((f.window.image tri).card : ℝ) ≤ f.window.card := by
    exact_mod_cast Finset.card_image_le
  refine hreal.trans ?_
  calc
    _ ≤ C * f.window.card *
        (D * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3)))) * f.bound * h.bound :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hcard hC.le) hsum (by positivity)
          (by positivity)) f.bound_nonneg) h.bound_nonneg
    _ = _ := by dsimp [a, b]; ring
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical InterfaceDiscreteMeasurable

/-- The finite and planar restricted kernels give the interface joint limit from the
prescribed-sector convergence and the physical witness tail (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceJointDiagonalLimit_of_imageWitnessTail {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (S : Set (ℝ × ℝ)) (hS : CompactPositiveSlopes S)
    (htail : Tail (interfaceImageMeasure U)) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ → S ∈ 𝓝 (θ₁, θ₂) →
      ∀ (L : StationaryErgodicLozengeLaw),
      InterfaceSectorOrientationConvergence U β θ₁ θ₂ L → HmsosMixingLozengeLaw L →
      ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ (margin : ℕ → ℕ) (Good : Finset (ℤ × ℤ) → ℕ → Prop)
        (K : (A : Finset (ℤ × ℤ)) → (r : ℕ) →
          Kernel (interfaceKernelLawPatch (margin r) A r → InterfaceKernelLawV) (A → InterfaceKernelLawW))
        (Kt : ℕ → (A : Finset (ℤ × ℤ)) → (r : ℕ) →
          Kernel (interfaceKernelLawPatch (margin r) A r → InterfaceKernelLawV) (A → InterfaceKernelLawW)),
      InterfaceJointDiagonalRestrictedKernelInputs U β θ₁ θ₂ Θ margin Good K Kt →
      InterfaceJointDiagonalLimitStatement (interfaceJointLaw U β θ₁ θ₂ Θ) := by
  obtain ⟨a, βa, ha, hβa, hann⟩ :=
    interfaceJointRestrictedAnnealed_of_imageWitnessTail U S hS htail
  obtain ⟨c, βc, hc, hcov⟩ := interfaceJointCovariance_of_localityEstimates U S hS
    (interfaceLocalityEstimates_of_imageWitnessTail U htail)
  obtain ⟨βb, hbase⟩ := interfaceJointDiagonal_base_of_sectorConvergence U
  obtain ⟨βs, hstat⟩ := interfaceJointLaw_stationarity_largeBeta U
  obtain ⟨βf, hface⟩ := interfaceJointLaw_horizontalFace_tendsto_largeBeta U
  let β₀ := max βa (max βc (max βb (max βs βf)))
  refine ⟨β₀, hβa.trans_le (le_max_left _ _), ?_⟩
  intro β hβ θ₁ θ₂ hθ₁ hθ₂ hSnhds L hsector hmix Θ hΘ margin Good K Kt inputs
  have ⟨hba, hbc, hbb, hbs, hbf⟩ :
      βa ≤ β ∧ βc ≤ β ∧ βb ≤ β ∧ βs ≤ β ∧ βf ≤ β := by
    simpa only [β₀, max_le_iff] using hβ
  have hβpos := hβa.trans_le hba
  obtain ⟨Ca, hCa, hann⟩ := hann β hba
  obtain ⟨Cc, hCc, hcov⟩ := hcov β hbc
  obtain ⟨hbasemix, hbaseconv⟩ := hbase β hbb θ₁ θ₂ L hsector hmix
  have hslopes : ∀ᶠ n : ℕ in atTop,
      ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
       (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ S :=
    ((tendsto_pnat_atTop_iff _).mp (hΘ.1.prodMk_nhds hΘ.2)).eventually hSnhds
  let error (d : ℝ) (r : ℕ) :=
    Real.exp (-(d * Real.rpow β (3 / 10) * r / 3)) +
      Real.exp (-(d * historyRadius β * r / 3))
  have herror (d : ℝ) (hd : 0 < d) : Tendsto (error d) atTop (𝓝 0) := by
    have hR : 0 < historyRadius β := by
      unfold historyRadius
      exact_mod_cast Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hβpos _)
    have hpow : 0 < Real.rpow β (3 / 10) := Real.rpow_pos_of_pos hβpos _
    convert interfaceJointDiagonal_errorTendsto_of_pos
      (show 0 < d * Real.rpow β (3 / 10) / 3 from by positivity)
      (show 0 < d * historyRadius β / 3 from by positivity) using 1
    ext r
    dsimp only [error]
    rw [mul_div_right_comm (d * Real.rpow β (3 / 10)) (r : ℝ),
      mul_div_right_comm (d * historyRadius β) (r : ℝ)]
  let P (n : ℕ) : Measure InterfaceJointLimitConfiguration :=
    interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
  letI volumeProbability : ∀ n, IsProbabilityMeasure (P n) := fun n =>
    (interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat).property
  letI planarMarkov : ∀ A r, IsMarkovKernel (K A r) := inputs.planarMarkov
  let ν := interfaceSectorBaseProbability L
  let F : Set InterfaceKernelLawV := {b | b = 2}
  have hface' := (tendsto_pnat_atTop_iff _).mp (hface β hbf θ₁ θ₂ hθ₁ hθ₂ Θ hΘ)
  apply interfaceJointDiagonalLimit_of_jointDiagonalLimitStatement
  refine jointDiagonal_of_annealedLocality_of_kernelLaw P
    (fun n => hstat β hbs θ₁ θ₂ Θ n.succPNat) ν
    (fun C η => (tendsto_pnat_atTop_iff _).mp (hbaseconv Θ hΘ C η))
    hbasemix Good inputs.goodEventually
    (fun A r => interfaceKernelLawPatch (margin r) A r) K Kt Ca Cc
    (fun r => error a r + error c r) (by simpa using (herror a ha).add (herror c hc))
    ?_ inputs.kernelLift ?_ interfaceKernelLawPlanar inputs.planar
    F (physicalFaceDensities θ₁ θ₂ 2) (physicalFaceDensities_pos hθ₁ hθ₂ 2) hface'
  · intro A r hg η hη
    filter_upwards [hann θ₁ θ₂ Θ hslopes (margin r) A r (inputs.goodWindow A r hg)
      (fun n => Kt n A r) (fun n => inputs.finiteMarkov n A r) (inputs.finiteRestricted A r hg)]
      with n hn
    refine hn.trans ((mul_le_mul_of_nonneg_left
      (show error a r ≤ error a r + error c r from
        le_add_of_nonneg_right (by positivity)) (by positivity : 0 ≤ Ca * (A.card : ℝ))).trans
      (le_add_of_nonneg_right hη.le))
  · intro f h r g hsep η hη
    filter_upwards [hcov θ₁ θ₂ Θ hslopes f h r g hsep] with n hn
    have hnonneg : 0 ≤ Cc * f.bound * h.bound * (f.window.card : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCc.le f.bound_nonneg) h.bound_nonneg) (by positivity)
    refine hn.trans ((mul_le_mul_of_nonneg_left
      (show error c r ≤ error a r + error c r from
        le_add_of_nonneg_left (by positivity)) hnonneg).trans (le_add_of_nonneg_right hη.le))
end

end TiltedIsing.Impl.Transfer.PhysicalRg

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstChosenCoefficient
public import TiltedIsing.Impl.Transfer.InterfaceActualWitnessTailFromRg
import TiltedIsing.Impl.RG.InterfaceRgAdmissiblePhysicalCompletion
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleTorusCollections
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgHeightLaw
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedTail

/-! # Lift-first base contract and interacting witness tail -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open scoped BigOperators Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

/-- Statement (Definition 4.3 [`def:rg-admissible`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
The admissible family covers the fixed compact slope range and all sufficiently large
diagonal tori at each sufficiently large inverse temperature. On patterns
realized by physical sector matchings its torus coefficients are the chosen
signed coefficients at the same geometry and weight temperature.
The minimum fat size is the interface budget. -/
structure InterfaceWitnessRgBaseFamilyLiftFirst {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (F : RGAdmissible (ℝ × ℝ)) : Prop where
  slopes : K ⊆ F.parameterRange
  temperatures : ∃ β₀ : ℝ, ∀ β ≥ β₀, β ∈ F.betaRange
  budget : ∀ β ∈ F.betaRange, F.fatSize β = interfaceHistoryBudget β
  diagonal : ∀ β ∈ F.betaRange, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
    ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K → (n, Θ₁, Θ₂) ∈ F.diagonalTori
  coefficients : ∀ {β : ℝ}, β ∈ F.betaRange → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
    ∀ (_ : ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K)
      (hn : 3 ≤ (n : ℕ)) (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori),
    let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
    let hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
    ∀ P : RGTorusPattern T, InterfaceRgPatternRepresented T hL P →
      F.torusCoefficient β ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) T
          (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag) P =
        interfaceRgChosenCoefficientLiftFirst U hn β β T hL P

/-- The selected family satisfies the lift-first base contract at every
compact positive slope range. -/
def InterfaceWitnessRgBaseStatementLiftFirst (families : InterfaceWitnessRgFamilies) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K),
    InterfaceWitnessRgBaseFamilyLiftFirst U K (families U K hK)

/-- Change the coefficient on a selected diagonal torus from the family's
coefficient to the lift-first chosen coefficient, then use the signed
completion of the lift-first primitive expansion (§6.5.1 [`sec:interface-rooting`]). -/
theorem InterfaceWitnessRgBaseFamilyLiftFirst.eventually_imageMass
    {C₀ : ℕ} {U : InterfacePerturbation C₀} {K : Set (ℝ × ℝ)} {F : RGAdmissible (ℝ × ℝ)}
    (hF : InterfaceWitnessRgBaseFamilyLiftFirst U K F) :
    ∀ᶠ β : ℝ in atTop, ∀ (_ : β ∈ F.betaRange),
      ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
        ∀ (_ : ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K)
          (hn : 3 ≤ (n : ℕ)) (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori)
          (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
        let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
        let hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
        ENNReal.ofReal (rgTorusPatternCompletion
          (F.torusCoefficient β ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) T
            (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag))
          (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).val.val) =
            interfaceImageMass U β hn M := by
  filter_upwards [interfaceImageMass_eq_liftFirstChosenCompletion_on_selectedTorus U] with β hmass
  intro hβ
  obtain ⟨N, hN⟩ := hF.coefficients hβ
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hNn hθ hn hdiag M T hL
  refine (congrArg ENNReal.ofReal (interfaceRgTorusCompletion_eq_of_coefficients _ _ _ ?_)).trans
    (hmass F hn hdiag M)
  intro P hP
  exact hN n Θ₁ Θ₂ hNn hθ hn hdiag P
    ⟨M, (interfaceRgMatchingEdges_eq_physicalSector hL M).symm ▸ hP⟩

private theorem imageWitnessProbability_le_sectorEvent
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (F : RGAdmissible (ℝ × ℝ))
    (hβ : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂)
    (hw : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
        (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1) = interfaceImageMass U β hn M)
    (W : RGMarkedWitnessBounds F)
    (hW : W.marked β ξ T hT = interfaceRgMarkedFamily U β T hL)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    [Fintype (RGTorusPerfectEdgeMatching T)] :
    interfaceInteractingWitnessProbability U (interfaceSixClassFamily U) β hn
        (rgQuotientVertexEquiv hL x) s ≤
      coefficientRgPMFEventMass
        (coefficientRgSectorLaw F hβ hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk)
        (coefficientRgMarkedTailEvent W hβ hξ T hT x s) := by
  let e := coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL
  let k := coefficientRgDiagonalCounts n Θ₁ Θ₂
  have hkcounts : k = physicalTorusOrientationCounts n Θ₁ Θ₂ :=
    coefficientRgDiagonalCounts_eq_physical n Θ₁ Θ₂
  let w := coefficientRgSectorWeight F hβ hξ T hT k
  let p := coefficientRgSectorLaw F hβ hξ T hT k hk
  let E := {M : RootingVolumeTorusTiling n Θ₁ Θ₂ |
    interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂
      (rgQuotientVertexEquiv hL x) s (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))}
  let D := coefficientRgMarkedTailEvent W hβ hξ T hT x s
  have hE : MeasurableSet E := trivial
  have hwe (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      w (e M).1 = interfaceImageMass U β hn M := by
    have hcounts : rgTorusPerfectMatchingOrientationCounts (e M).1 = k :=
      (e M).2.trans hkcounts.symm
    exact (ite_eq_left hcounts).trans (hw M)
  have ht (f : RGTorusPerfectEdgeMatching T → ℝ≥0∞)
      (hf : ∀ a, rgTorusPerfectMatchingOrientationCounts a ≠ physicalTorusOrientationCounts n Θ₁ Θ₂ →
        f a = 0) : (∑' a, f a) = ∑' M, f (e M).1 := by
    let S := {a : RGTorusPerfectEdgeMatching T |
      rgTorusPerfectMatchingOrientationCounts a = physicalTorusOrientationCounts n Θ₁ Θ₂}
    calc
      _ = ∑' a, S.indicator f a := by
        apply tsum_congr
        intro a
        by_cases ha : a ∈ S
        · exact (Set.indicator_of_mem ha _).symm
        · rw [Set.indicator_of_notMem ha, hf a ha]
      _ = ∑' a : S, f a.1 := (tsum_subtype S f).symm
      _ = _ := (e.tsum_eq (fun a : S => f a.1)).symm
  have hzero (a) (ha : rgTorusPerfectMatchingOrientationCounts a ≠
      physicalTorusOrientationCounts n Θ₁ Θ₂) : w a = 0 := by
    apply ite_eq_right
    rwa [hkcounts]
  have hp (a) : p a = w a * (∑' b, w b)⁻¹ := by
    change coefficientRgSectorLaw F hβ hξ T hT k hk a =
      coefficientRgSectorWeight F hβ hξ T hT k a *
        (∑' b, coefficientRgSectorWeight F hβ hξ T hT k b)⁻¹
    rw [coefficientRgSectorLaw, PMF.normalize_apply]
  have hp' (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      p (e M).1 =
        interfaceImageMass U β hn M *
          (∑' N : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn N)⁻¹ := by
    rw [hp, hwe, ht w hzero]
    simp_rw [hwe]
  have hD (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (hM : M ∈ E) : D (e M).1 := by
    change interactingWitnessEvent (W.marked β ξ T hT) x s (e M).1.1
    rw [hW]
    exact interfaceWitnessEvent_implies_rgMarkedEvent U β hL x s M hM
  have hfinite : (∑' a, if D a then p a else 0) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∑' a, p a := ENNReal.tsum_le_tsum (fun a => by split_ifs <;> simp)
      _ ≤ 1 := p.tsum_coe.le
  change (interfaceImageMeasure U β hn E).toReal ≤
    (∑ a, if D a then p a else 0).toReal
  rw [show (∑ a, if D a then p a else 0) = ∑' a, if D a then p a else 0 from
    (tsum_fintype _).symm]
  apply ENNReal.toReal_mono hfinite
  rw [ht (fun a => if D a then p a else 0) (fun a ha => by simp [hp a, hzero a ha]),
    interfaceImageMeasure, Measure.smul_apply, Measure.sum_apply _ hE, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro M
  by_cases hM : M ∈ E
  · rw [ite_eq_left (hD M hM), hp', Measure.smul_apply, Measure.dirac_apply_of_mem hM,
      smul_eq_mul, mul_one, mul_comm]
  · rw [Measure.smul_apply, Measure.dirac_apply' _ hE]
    simp [Set.indicator_of_notMem hM]

end
end TiltedIsing.Impl.Transfer
end

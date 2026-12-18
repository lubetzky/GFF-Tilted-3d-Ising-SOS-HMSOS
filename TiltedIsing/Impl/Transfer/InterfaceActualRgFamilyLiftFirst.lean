-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstFullMarkedRecord
public import TiltedIsing.Impl.Transfer.InterfaceActualWitnessTailFromRgLiftFirst
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods

/-! # The actual lift-first coefficient family on the selected physical sector -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Set Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- A compact positive neighborhood admits every winding sequence approaching
one of the prescribed slopes, even when its ratios approach from outside (K). -/
theorem interfaceLiftFirst_positiveSlopeNeighborhood (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ K' : Set (ℝ × ℝ), CompactPositiveSlopes K' ∧ K ⊆ interior K' := by
  obtain ⟨_, C, _, _, _, hbounds⟩ := compactPositiveSlopes_bounds K hK
  obtain ⟨c, hc, _, hlo⟩ := planarHistory_compactSlopes_bothLower K hK
  let I := Set.Icc (c / 2) (C + 1)
  let O := Set.Ioo (c / 2) (C + 1)
  refine ⟨I ×ˢ I, ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩, ?_⟩
  · intro p hp
    exact ⟨(half_pos hc).trans_le hp.1.1, (half_pos hc).trans_le hp.2.1⟩
  · have hO : K ⊆ O ×ˢ O := by
      intro p hp
      have h := hbounds p hp
      have hl := hlo p hp
      exact ⟨⟨by linarith [hl.1], by linarith [h.2.1]⟩,
        ⟨by linarith [hl.2], by linarith [h.2.2]⟩⟩
    exact hO.trans (interior_maximal
      (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
      (isOpen_Ioo.prod isOpen_Ioo))

/-- A chosen compact positive neighborhood for the slope range. -/
abbrev expandedSlopes (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :=
  (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose

/-- The enlarged slope set remains compact and strictly positive. -/
theorem expandedSlopes_positive (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    CompactPositiveSlopes (expandedSlopes K hK) :=
  (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.1

/-- The actual lift-first data at a compact positive neighborhood of the
specified slope range, including the two marked interfaces. -/
def interfaceActualMarkedRgDataLiftFirst {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    InterfaceRgLiftFirstMarkedData U (expandedSlopes K hK) (expandedSlopes_positive K hK) :=
  Classical.choice (interfaceRgLiftFirstMarkedData_nonempty U _ _)

/-- The admissible family uses the coefficients on a compact
positive neighborhood of the given slopes. -/
def interfaceActualRgFamiliesLiftFirst : InterfaceWitnessRgFamilies :=
  fun U K hK => (interfaceActualMarkedRgDataLiftFirst U K hK).admissible

/-- The chosen coefficient is independent of the slope parameter. In the
selected diagonal coordinates it reads the actual revised signed group sum. -/
theorem interfaceActualRgFamiliesLiftFirst_coefficient {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {β : ℝ} (hβ : β ∈ (interfaceActualRgFamiliesLiftFirst U K hK).betaRange)
    {n a b : ℕ+} (hdiag : (n, a, b) ∈ (interfaceActualRgFamiliesLiftFirst U K hK).diagonalTori)
    (hn : 3 ≤ (n : ℕ)) (θ : ℝ × ℝ) :
    let F := interfaceActualRgFamiliesLiftFirst U K hK
    let T := coefficientRgSelectedDiagonalTorus F n a b hdiag
    let hT := coefficientRgSelectedDiagonalTorus_mem F n a b hdiag
    let hΛ := coefficientRgSelectedDiagonalTorus_lattice F n a b hdiag
    ∀ P : RGTorusPattern T, InterfaceRgPatternRepresented T hΛ P →
      F.torusCoefficient β θ T hT P = interfaceRgChosenCoefficientLiftFirst U hn β β T hΛ P := by
  intro F T hT hΛ P hP
  let D := interfaceActualMarkedRgDataLiftFirst U K hK
  let hts := D.tori_eq
  obtain ⟨hB, hL, hR, hcoef⟩ := D.coefficients β hβ
  have hp : hmsosRgShapePeriods T (hts ▸ hT) = (n, a, b) :=
    hmsosRgShapePeriods_eq_of_scale_lattice (expandedSlopes K hK) T (hts ▸ hT) n a b
      (Classical.choose_spec (F.contains_diagonal (n, a, b) hdiag)).2.1 hΛ
  refine (hcoef θ T hT P).trans ?_
  unfold interfaceRgLiftFirstFamilyTorusValue
  have changePresentation (p : ℕ+ × ℕ+ × ℕ+) (hp : p = (n, a, b)) (hn' : 1000 ≤ (p.1 : ℕ))
      (hl : rgPeriodLattice T.basis = diagonalLattice p.1 p.2.1 p.2.2) :
      interfaceRgTorusCoefficientLiftFirst U (expandedSlopes K hK)
        (expandedSlopes_positive K hK) hn' β β hB _ hL _ hR T hl P =
        interfaceRgChosenCoefficientLiftFirst U hn β β T hΛ P := by
    subst p
    exact interfaceRgTorusCoefficientLiftFirst_eq_chosen U (expandedSlopes K hK)
      (expandedSlopes_positive K hK) hn' β β hB T hΛ hL hR P hP
  exact changePresentation _ hp _ _

-- Statement (Definition 4.3 [`def:rg-admissible`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The actual revised family satisfies the lift-first base contract on every
-- compact positive slope range and for every sufficiently large temperature.
theorem interfaceActualRgFamiliesLiftFirst_base :
    InterfaceWitnessRgBaseStatementLiftFirst interfaceActualRgFamiliesLiftFirst := by
  intro C₀ U K hK
  let D := interfaceActualMarkedRgDataLiftFirst U K hK
  have hK' := D.parameterRange_eq
  have hd := D.diagonalTori_eq
  obtain ⟨β₀, hβ₀⟩ := D.temperatures
  have hbudget := D.fatSize_eq
  have hin : K ⊆ expandedSlopes K hK :=
    (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2.trans interior_subset
  refine ⟨hK'.symm ▸ hin, ⟨β₀, fun _ hβ => hβ₀ hβ⟩, fun β _ => congrFun hbudget β, ?_, ?_⟩
  · intro β hβ
    refine ⟨1000, fun n a b hn hs => ?_⟩
    exact hd.symm ▸ ⟨hn, hin hs⟩
  · intro β hβ
    refine ⟨0, fun n a b _ _ hn hdiag P hP => ?_⟩
    exact interfaceActualRgFamiliesLiftFirst_coefficient U K hK hβ hdiag hn _ P hP

/-- The actual family, used at its active temperature, satisfies the same
uniform bounds on every slice. Its planar coefficients have no slope argument
in the underlying history sum. -/
def interfaceActualTemperatureRgFamilyLiftFirst {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    TemperatureIndexedFamily (ℝ × ℝ) :=
  TemperatureIndexedFamily.constant (interfaceActualRgFamiliesLiftFirst U K hK)

/-- Every winding sequence at a prescribed slope is eventually admitted
in the actual family, including at boundary points of the prescribed set. -/
theorem interfaceActualRgFamiliesLiftFirst_eventually_diagonal {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {θ₁ θ₂ : ℝ} (hθ : (θ₁, θ₂) ∈ K) (Θ : ℕ+ → ℕ+ × ℕ+)
    (hΘ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∀ᶠ n : ℕ+ in atTop, (n, (Θ n).1, (Θ n).2) ∈
      (interfaceActualRgFamiliesLiftFirst U K hK).diagonalTori := by
  let D := interfaceActualMarkedRgDataLiftFirst U K hK
  have hd := D.diagonalTori_eq
  have hi : (θ₁, θ₂) ∈ interior (expandedSlopes K hK) :=
    (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hθ
  have hW := hΘ.1.prodMk_nhds hΘ.2
  filter_upwards [hW.eventually (isOpen_interior.mem_nhds hi),
    eventually_ge_atTop (1000 : ℕ+)] with n hN hn
  change (n, (Θ n).1, (Θ n).2) ∈ D.admissible.diagonalTori
  rw [hd]
  exact ⟨by exact_mod_cast hn, interior_subset hN⟩

-- Statement (§6.5.1 [`sec:interface-rooting`]).
-- The actual family's signed completion equals the image mass at every
-- matching in the physical sector, for each selected sufficiently large β.
theorem interfaceActualRgFamiliesLiftFirst_signedCompletion {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    let F := interfaceActualRgFamiliesLiftFirst U K hK
    ∀ᶠ β : ℝ in atTop, ∀ (_ : β ∈ F.betaRange) (θ : ℝ × ℝ)
      (n a b : ℕ+) (hn : 3 ≤ (n : ℕ)) (hdiag : (n, a, b) ∈ F.diagonalTori)
      (M : RootingVolumeTorusTiling n a b),
      let T := coefficientRgSelectedDiagonalTorus F n a b hdiag
      let hΛ := coefficientRgSelectedDiagonalTorus_lattice F n a b hdiag
      ENNReal.ofReal (rgTorusPatternCompletion
        (F.torusCoefficient β θ T (coefficientRgSelectedDiagonalTorus_mem F n a b hdiag))
        (coefficientRgPhysicalSectorEquiv n a b hΛ M).val.val) = interfaceImageMass U β hn M := by
  intro F
  filter_upwards [interfaceImageMass_eq_liftFirstChosenCompletion_on_selectedTorus U] with β hmass
  intro hβ θ n a b hn hdiag M T hΛ
  refine (congrArg ENNReal.ofReal (interfaceRgTorusCompletion_eq_of_coefficients _ _ _ ?_)).trans
    (hmass F hn hdiag M)
  intro P hP
  exact interfaceActualRgFamiliesLiftFirst_coefficient U K hK hβ hdiag hn θ P
    ⟨M, (interfaceRgMatchingEdges_eq_physicalSector hΛ M).symm ▸ hP⟩

/-- Condition (W) with the support counts and fat geometry of the
actual marked insertion, on the same family used by the base contract. -/
def interfaceActualMarkedEnvelopeBoundsLiftFirst {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedEnvelopeBounds (interfaceActualRgFamiliesLiftFirst U K hK) :=
  (interfaceActualMarkedRgDataLiftFirst U K hK).envelopes

-- Statement (§4 [`sec:model-grassmann`]).
-- The marked input belongs to the same actual coefficient family, and
-- reads the full six-class family in the selected diagonal coordinates.
theorem interfaceActualRgFamiliesLiftFirst_markedInput :
    InterfaceWitnessRgMarkedInputStatement interfaceActualRgFamiliesLiftFirst := by
  intro C₀ U K hK
  let D := interfaceActualMarkedRgDataLiftFirst U K hK
  let F := D.admissible
  refine ⟨D.witnesses, fun β hb => ⟨0, ?_⟩⟩
  intro n a b _ _ hdiag
  let T := coefficientRgSelectedDiagonalTorus F n a b hdiag
  let hT := coefficientRgSelectedDiagonalTorus_mem F n a b hdiag
  let hΛ := coefficientRgSelectedDiagonalTorus_lattice F n a b hdiag
  let hT' := D.tori_eq ▸ hT
  have hp : hmsosRgShapePeriods T hT' = (n, a, b) :=
    hmsosRgShapePeriods_eq_of_scale_lattice (expandedSlopes K hK) T hT' n a b
      (Classical.choose_spec (F.contains_diagonal (n, a, b) hdiag)).2.1 hΛ
  refine (D.witnesses_eq β _ T hT).trans ?_
  have presentation (p : ℕ+ × ℕ+ × ℕ+) (hp : p = (n, a, b))
      (hL : rgPeriodLattice T.basis = diagonalLattice p.1 p.2.1 p.2.2) :
      interfaceRgMarkedFamily U β T hL = interfaceRgMarkedFamily U β T hΛ := by
    subst p
    rfl
  exact presentation _ hp _

end
end TiltedIsing.Impl.Transfer

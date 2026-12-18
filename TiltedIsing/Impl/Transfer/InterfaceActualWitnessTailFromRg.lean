-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleMarkedInsertion
public import TiltedIsing.Impl.Transfer.InterfaceActualWitnessTail
public import TiltedIsing.Impl.Transfer.InterfaceReconstructionActual
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
import TiltedIsing.Impl.RG.InterfaceRgAdmissiblePrimitiveCompletion
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleTorusCollections
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgHeightLaw
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedTail
import TiltedIsing.Impl.Interface.InterfaceInputPrimitiveFiber
import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference

/-! # The interacting interface witness tail from coefficient RG -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open scoped BigOperators Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

local instance interfaceRgWitnessVertexDecidableEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Statement (Definition 4.3 [`def:rg-admissible`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
The admissible family covers the fixed compact slope range and all sufficiently large
diagonal tori at each sufficiently large inverse temperature. On patterns
realized by physical sector matchings its torus coefficients are the chosen
signed coefficients at the same geometry and weight temperature.
The minimum fat size is the interface budget. -/
structure InterfaceWitnessRgBaseFamily {C₀ : ℕ} (U : InterfacePerturbation C₀)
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
        interfaceRgChosenCoefficient U hn β β T hL P

/-- The admissible family selected for each perturbation and compact physical slope range. -/
abbrev InterfaceWitnessRgFamilies :=
  ∀ {C₀ : ℕ}, InterfacePerturbation C₀ → (K : Set (ℝ × ℝ)) →
    CompactPositiveSlopes K → RGAdmissible (ℝ × ℝ)

/-- The selected family satisfies the base conditions before the temperature and period cutoffs. -/
def InterfaceWitnessRgBaseStatement (families : InterfaceWitnessRgFamilies) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K), InterfaceWitnessRgBaseFamily U K (families U K hK)

/-- Statement (§4 [`sec:model-grassmann`]).
The additional marked-collection condition is on the same admissible family.
Its full marked family on sufficiently large diagonal tori is the RG encoding
of the actual six-class family, with the interface budget and all wrapping witnesses. -/
def InterfaceWitnessRgMarkedInputStatement (families : InterfaceWitnessRgFamilies) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K),
    let F := families U K hK
    ∃ W : RGMarkedWitnessBounds F,
      ∀ β ∈ F.betaRange, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ∀ (_ : ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K)
        (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori),
      let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
      W.marked β ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) T
          (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag) =
        interfaceRgMarkedFamily U β T (coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag)

private theorem interfaceRgPhysicalSector_edges
    {T : RGTorusShape} {n Θ₁ Θ₂ : ℕ+}
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    interfaceRgMatchingEdges T n Θ₁ Θ₂ hL M.1 =
      (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1 := by
  apply hmsosRgPattern_injective T n Θ₁ Θ₂ hL
  calc
    _ = canonicalMatchingTiles M.1 := interfaceRgMatchingEdges_image T n Θ₁ Θ₂ hL M.1
    _ = _ := by
      rw [coefficientRgPhysicalMatching_tiles]
      change canonicalMatchingTiles M.1 = canonicalMatchingTiles
        (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL
          ((coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL).symm M.1))
      rw [Equiv.apply_symm_apply]

/-- The six-class event embeds in the marked RG event with its root and size preserved. -/
theorem interfaceWitnessEvent_implies_rgMarkedEvent
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {T : RGTorusShape} {n Θ₁ Θ₂ : ℕ+}
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (he : interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂
      (rgQuotientVertexEquiv hL x) s (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) :
    interactingWitnessEvent (interfaceRgMarkedFamily U β T hL) x s
      (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1 := by
  obtain ⟨W, hW, hx, hs, hsub⟩ := he
  let P := (canonicalMatchingTiles M.1).filter (fun q => periodicTileEdge n Θ₁ Θ₂ q ∈ W)
  have hPsub : P ⊆ canonicalMatchingTiles M.1 := Finset.filter_subset _ _
  have hPW : periodicTilePattern n Θ₁ Θ₂ P = W := by
    ext e
    constructor
    · intro he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hq).2
    · intro he
      obtain ⟨b, hb, rfl⟩ := hsub (Finset.mem_coe.mpr he)
      let R := physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)
      have hq := referenceTiles_subset_canonicalMatching R (Set.mem_image_of_mem _ hb)
      rw [sosPhysicalImageReference_descend M] at hq
      have hedge := periodicTileEdge_project n Θ₁ Θ₂ b
        ((monotoneSurface_isPerfectMatching R.spin R.monotone R.ends).2.1 b hb)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hq, hedge.symm ▸ he⟩, hedge⟩
  have hP : P ∈ canonicalCompletionPatterns M.1 := by
    simp only [canonicalCompletionPatterns, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hPsub, ?_⟩
    rw [← periodicTilePattern_support, hPW]
    exact (interfaceSixClassFamily_properties hW).2.2
  obtain ⟨Q, hQ⟩ := interfaceRgTorusPattern_canonical_surjective T n Θ₁ Θ₂ hL M.1 P hP
  have hQW : interfaceRgWitnessEdges T hL Q = W := by
    unfold interfaceRgWitnessEdges
    rw [hQ, hPW]
  refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQW.symm ▸ hW⟩, ?_, ?_, ?_⟩
  · have hx' : rgQuotientVertexEquiv hL x ∈ TorusPatterns.lozengePatternSupport W := by
      obtain ⟨e, he, hxe⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hxe⟩
    rw [← hPW, periodicTilePattern_support, ← hQ, hmsosRgPattern_support] at hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    rwa [(rgQuotientVertexEquiv hL).injective hyx] at hy
  · rw [← hQW, interfaceRgWitnessEdges,
      periodicTilePattern_card_black (hmsosRgPattern_black T n Θ₁ Θ₂ hL Q.1),
      hmsosRgPattern_card] at hs
    exact hs
  · rw [interactingWitnessOccurs, ← interfaceRgPhysicalSector_edges hL M]
    apply (interfaceRgTorusPattern_containment_of_matching_image T n Θ₁ Θ₂ hL M.1 _
      (interfaceRgMatchingEdges_image T n Θ₁ Θ₂ hL M.1) Q).mpr
    rwa [hQ]

private theorem interfaceImageWitnessProbability_le_sectorEvent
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

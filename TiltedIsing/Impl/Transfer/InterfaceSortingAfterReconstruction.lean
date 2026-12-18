-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceLocalDecoding
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTailPlane
public import TiltedIsing.Impl.Transfer.SosPhysicalSortingCharge
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSorting
import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryReference

/-! # Sorting from the reconstructed planes

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. A complete signed change on a sorting line
is compared with a single reference/defect pair, as in the SOS sorting
step. The limiting planes give the lower-history ends.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos

/-- Physical planes of the decoded fields in the common lift (the proof of Theorem 6.3 [`thm:interface-gff-complete`]). -/
def InterfaceReconstructedPlanes
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) (a b : ℝ) : Prop :=
  ∀ j : Fin 3,
    HasUniformPhysicalPlane
      (ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
        interfaceJointHorizontalFace)
      (fun z x => (interfacePhysicalHistoryHeight j (interfaceDecode x) z : ℝ)) a b

/-- The signed changes along a whole physical sorting line have a zero-charge
certificate. Finite changes follow from the ends and the pointwise agreement. -/
def InterfaceSortingLineCertificate (i : Fin 3) (σ τ : Cube → Bool) : Prop :=
  ∀ c : Cube, ∃ a b : Cube → Bool,
    HasEnds (fiber i a c) ∧ HasEnds (fiber i b c) ∧
    charge (fiber i a c) = charge (fiber i b c) ∧
    ∀ k, sosSortingSpinCount (fiber i σ c k) - sosSortingSpinCount (fiber i τ c k) =
      sosSortingSpinCount (fiber i a c k) - sosSortingSpinCount (fiber i b c k)

/-- The full-line, shape and phase-path inputs to the sorting and no-bubble step. -/
structure InterfaceSortingLimitData (h : InterfacePhysicalHistory) : Prop where
  referenceGraph : IsGraphConfiguration h.reference
  middleGraph : IsGraphConfiguration h.middle
  sortingGraph : IsGraphConfiguration h.sorting
  referenceAntitone : AntitoneIn 0 h.reference
  middleAntitone : AntitoneIn 1 h.middle
  outerLine : InterfaceSortingLineCertificate 0 h.middle h.reference
  innerLine : InterfaceSortingLineCertificate 1 h.sorting h.middle
  verticalLine : InterfaceSortingLineCertificate 2 h.interface h.sorting
  phasePaths : InterfaceTwoPhaseInfiniteEnds h.interface

/-- The decoded reference is a monotone graph under the conditioned actual
joint limit. The two reference-shape fields of the sorting bundle follow. -/
theorem interfaceSorting_referenceShape_of_jointLimit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        ∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
          interfaceJointHorizontalFace),
          IsGraphConfiguration (interfaceDecode x).reference ∧
            IsMonotoneSurface (interfaceDecode x).reference := by
  obtain ⟨β₀, hBase⟩ := interfaceLimit_base_hypotheses U
  refine ⟨β₀, fun β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hmix => ?_⟩
  obtain ⟨hvalid, hpos⟩ := hBase β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
  have hproper := interfaceBase_proper_ae μJ hvalid hmix hpos
  apply ProbabilityTheory.cond_absolutelyContinuous
  filter_upwards [hvalid, hproper] with x hx hp
  let R := sosPalmPlanarReference (interfaceInv x.2) hp.2
  have href : (interfaceDecode x).reference = R.spin := by
    funext c
    have hb := interfaceBlackOrientationField_interfaceInv hx
    have he := interfaceDecRef_blackOrientationField (interfaceInv x.2) c
    change (fun y => (interfaceInv x.2).val (blackVertex y)) = x.2 at hb
    rw [hb] at he
    exact he
  rw [href]
  exact ⟨footprintStack_graph R.spin R.monotone (R.ends 2), planarHistory_reference_orders R⟩

private theorem fiberEnds_of_sortingLineCertificate
    (i : Fin 3) {σ τ : Cube → Bool} (ht : HasFiberEnds i τ)
    (hd : InterfaceSortingLineCertificate i σ τ) : HasFiberEnds i σ := by
  intro c
  obtain ⟨a, b, ⟨⟨la, hla⟩, ⟨ua, hua⟩⟩, ⟨⟨lb, hlb⟩, ⟨ub, hub⟩⟩, _, he⟩ := hd c
  obtain ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := ht c
  constructor
  · refine ⟨min l (min la lb), fun k hk => ?_⟩
    have hk' := lt_min_iff.mp hk
    have hk'' := lt_min_iff.mp hk'.2
    have hs := he k
    rw [hla k hk''.1, hlb k hk''.2, hl k hk'.1] at hs
    cases h : fiber i σ c k <;> simp_all [sosSortingSpinCount]
  · refine ⟨max u (max ua ub), fun k hk => ?_⟩
    have hk' := max_le_iff.mp hk
    have hk'' := max_le_iff.mp hk'.2
    have hs := he k
    rw [hua k hk''.1, hub k hk''.2, hu k hk'.1] at hs
    cases h : fiber i σ c k <;> simp_all [sosSortingSpinCount]

private theorem interfaceGraph_sortingEnds_zero
    {σ : Cube → Bool} (hg : IsGraphConfiguration σ) (a b : ℝ) (ha : 0 < a)
    (hplane : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ, physicalBaseRadius z ≤ R →
        |(TiltedIsing.columnHeight σ z : ℝ) + a * (z.1 : ℝ) + b * (z.2 : ℝ)| ≤ ε * R) :
    HasFiberEnds 0 σ := by
  have hgraph : σ = fun c => decide (c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1)) := by
    funext c
    exact hg (c.1, c.2.1) c.2.2
  rw [hgraph]
  exact hmsosPhysicalLocalLimit_sortingColumnEnds _ a b ha hplane

private theorem interfaceGraph_sortingEnds_one
    {σ : Cube → Bool} (hg : IsGraphConfiguration σ) (a b : ℝ) (hb : 0 < b)
    (hplane : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ, physicalBaseRadius z ≤ R →
        |(TiltedIsing.columnHeight σ z : ℝ) + a * (z.1 : ℝ) + b * (z.2 : ℝ)| ≤ ε * R) :
    HasFiberEnds 1 σ := by
  let H : ℤ × ℤ → ℤ := fun z => TiltedIsing.columnHeight σ (z.2, z.1)
  have hswap : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ, physicalBaseRadius z ≤ R →
        |(H z : ℝ) + b * (z.1 : ℝ) + a * (z.2 : ℝ)| ≤ ε * R := by
    intro ε hε
    obtain ⟨R₀, hR₀, hbound⟩ := hplane ε hε
    refine ⟨R₀, hR₀, fun R hR z hz => ?_⟩
    have hz' : physicalBaseRadius (z.2, z.1) ≤ R := by
      simpa only [physicalBaseRadius, max_comm] using hz
    simpa only [H, add_comm, add_left_comm, add_assoc] using hbound R hR (z.2, z.1) hz'
  intro c
  have hline : fiber 1 σ c = fun k => decide (c.2.2 < H (k, c.1)) := by
    funext k
    exact hg (c.1, k) c.2.2
  rw [hline]
  exact hmsosPhysicalLocalLimit_sortingColumnEnds H b a hb hswap (c.2.1, c.1, c.2.2)

private theorem interfaceGraph_verticalEnds_antitone {σ : Cube → Bool}
    (hg : IsGraphConfiguration σ) : HasFiberEnds 2 σ ∧ AntitoneIn 2 σ := by
  constructor
  · intro c
    let H := TiltedIsing.columnHeight σ (c.1, c.2.1)
    exact ⟨⟨H, fun k hk => (hg _ _).trans (decide_eq_true hk)⟩,
      ⟨H, fun k hk => (hg _ _).trans (decide_eq_false (not_lt.mpr hk))⟩⟩
  · intro c
    change σ (c.1, c.2.1, c.2.2 + 1) ≤ σ (c.1, c.2.1, c.2.2)
    rw [hg (c.1, c.2.1) (c.2.2 + 1), hg (c.1, c.2.1) c.2.2]
    by_cases hk : c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)
    · have hk' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := by omega
      simp [hk, hk']
    · simp [hk]

/-- A vertical charge certificate and the sorting graph give the vertical
ends and the third-stage identity of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
theorem interfaceTetrisThree_of_verticalLine {I S : Cube → Bool}
    (hGraph : IsGraphConfiguration S) (hLine : InterfaceSortingLineCertificate 2 I S) :
    HasFiberEnds 2 I ∧ tetris 2 I = S := by
  obtain ⟨hS, hAnti⟩ := interfaceGraph_verticalEnds_antitone hGraph
  have hI := fiberEnds_of_sortingLineCertificate 2 hS hLine
  exact ⟨hI, sosTetris_eq_of_history_signedChanges 2 I S hI hS hAnti hLine⟩

/-- Complete-line certificates and reconstructed planes give the three
sorting identities with their domains and the two phase paths. -/
theorem interfaceSortingAfterReconstruction_of_lineData
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hplane : InterfaceReconstructedPlanes μJ a b)
    (hdata : ∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
      interfaceJointHorizontalFace), InterfaceSortingLimitData (interfaceDecode x)) :
    ∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
      interfaceJointHorizontalFace),
      InterfacePhysicalHistorySourceValid (interfaceDecode x) ∧
        InterfaceTwoPhaseInfiniteEnds (interfaceDecode x).interface := by
  filter_upwards [hplane 2, hplane 1, hdata] with x href hmiddle hd
  let h := interfaceDecode x
  have he₀ : HasFiberEnds 0 h.reference :=
    interfaceGraph_sortingEnds_zero hd.referenceGraph a b ha href
  have he₁ : HasFiberEnds 1 h.middle :=
    interfaceGraph_sortingEnds_one hd.middleGraph a b hb hmiddle
  obtain ⟨he₂, hm₂⟩ := interfaceGraph_verticalEnds_antitone hd.sortingGraph
  have h₀ := fiberEnds_of_sortingLineCertificate 0 he₀ hd.outerLine
  have h₁ := fiberEnds_of_sortingLineCertificate 1 he₁ hd.innerLine
  have h₂ := fiberEnds_of_sortingLineCertificate 2 he₂ hd.verticalLine
  exact ⟨⟨⟨sosTetris_eq_of_history_signedChanges 2 _ _ h₂ he₂ hm₂ hd.verticalLine,
      sosTetris_eq_of_history_signedChanges 1 _ _ h₁ he₁ hd.middleAntitone hd.innerLine,
      sosTetris_eq_of_history_signedChanges 0 _ _ h₀ he₀ hd.referenceAntitone hd.outerLine⟩,
    ⟨h₂, h₁, h₀⟩⟩, hd.phasePaths⟩

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The conditional theorem
`interfaceSortingAfterReconstruction_of_lineData` takes the positive
physical slope magnitudes and the three planes of the actual decoded
history, under the horizontal-face-conditioned law. Its single bundle
`InterfaceSortingLimitData` records graph and antitonicity data, the
complete zero-charge changes along each of the three axes and the
first-exit phase-path conclusion. The theorem returns the simultaneous
sorting identities with fibre ends, and the two phase paths. The
limit-level construction of the bundle is a separate obligation.
-/

end TiltedIsing.Impl.Transfer
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalLatticeDecay
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Anchoring of the slots of the original plane children

A nonzero compensator child has all its slots at one position. A nonzero fast child has every slot
at the position of an output of its window, and its length contains the distance from that output
to the primitive site of an external slot. Hence every slot of a nonzero fast child lies within its
length of the finite anchor set of primitive sites.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The finite set of primitive sites of the planar inputs in `inputs`, in Kasteleyn mode
coordinates. -/
@[expose] noncomputable def uvPlaneAnchorSites (inputs : Finset TorusFirstTreesPlanarInput) :
    Finset Pt :=
  inputs.biUnion fun P => P.support.image fun v => torusFirstStepModeCoordinates v.1

theorem torusFirstStepModeCoordinates_mem_uvPlaneAnchorSites
    {inputs : Finset TorusFirstTreesPlanarInput} {P : TorusFirstTreesPlanarInput}
    (hP : P ∈ inputs) {v : HexVertex} (hv : v ∈ P.support) :
    torusFirstStepModeCoordinates v.1 ∈ uvPlaneAnchorSites inputs :=
  Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image_of_mem _ hv⟩

private theorem onsite_value_eq_zero_of_not_coincident {p : Fin 2 → ℝ × ℝ} (d : ℕ)
    (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1)) (hm : jetWordMomentum p b = 0) (c : ℂ)
    {m : ℕ} (α : Fin m → JetLeg) (x : Fin m → Pt) (hx : ¬ ∀ i j, x i = x j) :
    (JetKernel.onsite p d hd he b hb hm c).value m α x = 0 := by
  unfold JetKernel.onsite
  dsimp only
  by_cases hn : m = d
  · rw [dif_pos hn, if_neg hx]
  · rw [dif_neg hn]

/-- The local compensator kernel is supported on coincident positions. -/
theorem jetKernel_localize_value_eq_zero_of_not_coincident {p : Fin 2 → ℝ × ℝ} (s : ℝ)
    (l : JetLocalCoefficients) {m : ℕ} (α : Fin m → JetLeg) (x : Fin m → Pt)
    (hx : ¬ ∀ i j, x i = x j) : (JetKernel.localize p s l).value m α x = 0 := by
  have hq (ω : Fin 2) (μ : JetMultiIndex) (c : ℂ) :
      (jetLocalQuadratic p ω μ c).value m α x = 0 :=
    onsite_value_eq_zero_of_not_coincident _ _ _ _ _ _ _ α x hx
  have hqu (c : ℂ) : (jetLocalQuartic p c).value m α x = 0 :=
    onsite_value_eq_zero_of_not_coincident _ _ _ _ _ _ _ α x hx
  unfold JetKernel.localize
  simp only [JetKernel.add, JetKernel.finSum, hq, hqu, Finset.sum_const_zero, add_zero]

/-- A nonzero compensator child has all its slots at one position. -/
theorem uvPlaneFastRawAddress_inl_coincident
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt)
    (hw : (UVPlaneFastRawAddress.weight C loc emit amp sites J w m α x
      (Sum.inl () : UVPlaneFastRawAddress A O d)) ≠ 0)
    (s : ℝ) (l : JetLocalCoefficients) (hJl : J = JetKernel.localize p s l) :
    ∀ i j, x i = x j := by
  by_contra hx
  apply hw
  simp only [UVPlaneFastRawAddress.weight]
  rw [hJl, jetKernel_localize_value_eq_zero_of_not_coincident s l α x hx]
  simp

theorem firstIntegrationLatticeLength_nonneg (z : Pt) : 0 ≤ firstIntegrationLatticeLength z :=
  Real.sqrt_nonneg _

theorem firstIntegrationLatticeLength_neg (z : Pt) :
    firstIntegrationLatticeLength (-z) = firstIntegrationLatticeLength z := by
  simp [firstIntegrationLatticeLength, momentumNorm]

theorem firstIntegrationLatticeLength_add_le (x y : Pt) :
    firstIntegrationLatticeLength (x + y) ≤
      firstIntegrationLatticeLength x + firstIntegrationLatticeLength y := by
  have h := firstIntegration_momentumNorm_add_le ((x.1 : ℝ), (x.2 : ℝ)) ((y.1 : ℝ), (y.2 : ℝ))
  have he : (((x + y).1 : ℝ), ((x + y).2 : ℝ)) = ((x.1 : ℝ), (x.2 : ℝ)) + ((y.1 : ℝ), (y.2 : ℝ)) := by
    ext <;> simp
  unfold firstIntegrationLatticeLength
  rw [he]
  exact h

theorem firstIntegrationLatticeLength_sub_comm (x y : Pt) :
    firstIntegrationLatticeLength (x - y) = firstIntegrationLatticeLength (y - x) := by
  rw [← neg_sub, firstIntegrationLatticeLength_neg]

theorem uvPlaneAnchorDist_le_of_mem (Y : Finset Pt) (hY : Y.Nonempty) {y : Pt} (hy : y ∈ Y)
    (x : Pt) : uvPlaneAnchorDist Y hY x ≤ firstIntegrationLatticeLength (x - y) :=
  Finset.inf'_le (fun y => firstIntegrationLatticeLength (x - y)) hy

theorem uvPlaneAnchorDist_le_add (Y : Finset Pt) (hY : Y.Nonempty) (x z : Pt) :
    uvPlaneAnchorDist Y hY x ≤ uvPlaneAnchorDist Y hY z + firstIntegrationLatticeLength (x - z) := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_mem_eq_inf' hY (fun y => firstIntegrationLatticeLength (z - y))
  have h1 := uvPlaneAnchorDist_le_of_mem Y hY hy x
  have h2 := firstIntegrationLatticeLength_add_le (x - z) (z - y)
  have h3 : x - z + (z - y) = x - y := by abel
  rw [h3] at h2
  have h4 : uvPlaneAnchorDist Y hY z = firstIntegrationLatticeLength (z - y) := hmin
  linarith

/-- The fast history weight is a scalar multiple of its exterior coordinate. -/
theorem physicalT3PlaneFastHistoryWeight_eq_mul_coord {n d k : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (P : Fin (k + 1) → TorusFirstTreesPlanarInput)
    (I : Finset (Fin (2 * d))) (h : PhysicalFieldBarePlanarHistory P d) :
    ∃ a : ℂ, physicalT3PlaneFastHistoryWeight C loc emit amp P I h =
      a * (monomialBasis d).coord I
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (h.2.2.2 j) (1 : ℂ))) := by
  have factor (a b V₀ : ℂ) : ∃ k : ℂ, a * (b * V₀) = k * V₀ := ⟨a * b, by ring⟩
  unfold physicalT3PlaneFastHistoryWeight torusFirstStepBBFCoordinateEntry
    torusFirstStepBBFCoordinateSummand
  dsimp only
  exact factor _ _ _

/-- A nonzero fast history weight forces the queried output support to be exactly the set of
outputs assigned to the external slots. -/
theorem physicalT3PlaneFastHistoryWeight_ne_zero_imp {n d k : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (P : Fin (k + 1) → TorusFirstTreesPlanarInput)
    (I : Finset (Fin (2 * d))) (h : PhysicalFieldBarePlanarHistory P d)
    (hw : physicalT3PlaneFastHistoryWeight C loc emit amp P I h ≠ 0) :
    I = Finset.univ.image h.2.2.2 := by
  by_contra hne
  apply hw
  have hcoord : (monomialBasis d).coord I
      (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (h.2.2.2 j) (1 : ℂ))) = 0 := by
    have hf : (Pi.basisFun ℂ (Fin (2 * d))) ∘ h.2.2.2 =
        (fun j => Pi.single (h.2.2.2 j) (1 : ℂ)) := by
      funext i
      exact Pi.basisFun_apply ℂ (Fin (2 * d)) (h.2.2.2 i)
    have hn := firstTreeExternalBasisWord_coord_norm h.2.2.2 I
    rw [hf, ite_eq_right hne] at hn
    exact norm_le_zero_iff.mp hn
  obtain ⟨a, ha⟩ := physicalT3PlaneFastHistoryWeight_eq_mul_coord C loc emit amp P I h
  rw [ha, hcoord, mul_zero]

/-- Every slot label of the bare planar word of an input tuple is a vertex of the support of one
of the inputs. -/
theorem firstTreeInputSlotLabel_mem_support {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput)
    (l : Fin (Fintype.card (FirstTreeInputSlot (vacuumBarePlanarWords P)))) :
    ∃ v, firstTreeInputSlotLabel (vacuumBarePlanarWords P) l ∈ (P v).support := by
  unfold firstTreeInputSlotLabel
  set e := firstTreeInputSlotEnum (vacuumBarePlanarWords P) l
  refine ⟨e.1, ?_⟩
  have hm := List.get_mem (vacuumBarePlanarWords P e.1) e.2
  unfold vacuumBarePlanarWords at hm
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hm
  have hspec := TorusFirstTreesPlanarInput.edges_spec (P e.1) (Finset.mem_toList.mp ha)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · exact h ▸ hspec.2.2.1
  · exact h ▸ hspec.2.2.2

/-- Every slot of a nonzero fast child lies within the length of the child of the anchor set of
primitive sites. -/
theorem uvPlaneFastRawAddress_inr_slot_anchor
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt)
    (c : Σ k : O, Σ _ : Finset (Fin (2 * d)), Σ P : Fin (k.val + 1) → A,
      PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
    (hw : UVPlaneFastRawAddress.weight C loc emit amp sites J w m α x (Sum.inr c) ≠ 0)
    (Y : Finset Pt) (hY : Y.Nonempty) (hYA : uvPlaneAnchorSites A ⊆ Y) (t : Fin m) :
    uvPlaneAnchorDist Y hY (x t) ≤ UVPlaneFastRawAddress.length sites (Sum.inr c) := by
  obtain ⟨k, I, P, h⟩ := c
  simp only [UVPlaneFastRawAddress.weight] at hw
  split_ifs at hw with h1 h2
  swap
  · exact absurd rfl hw
  swap
  · exact absurd rfl hw
  have hW := right_ne_zero_of_mul (right_ne_zero_of_mul hw)
  have hI := physicalT3PlaneFastHistoryWeight_ne_zero_imp C loc emit amp _ I h hW
  have hmem : initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i) t ∈
      I.image (firstTreeWindowOutput sites d) := by
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  obtain ⟨j, hjI, hj⟩ := Finset.mem_image.mp hmem
  rw [hI] at hjI
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hjI
  have hsite : -(firstTreeWindowOutput sites d (h.2.2.2 i)).2 = x t := by
    have := congrArg Prod.snd hj
    simp only [initialEndpoint_originalTuple] at this
    rw [this, neg_neg]
  unfold UVPlaneFastRawAddress.length
  dsimp only
  set a := firstTreeInputSlotLabel (vacuumBarePlanarWords (Subtype.val ∘ P))
    (firstTreeRoleExternalSlot
      (firstTreeChoiceRole (fun j => !(firstTreeInputSlotLabel
        (vacuumBarePlanarWords (Subtype.val ∘ P)) j).2) h.1.val) h.1.property i) with ha
  have hlabel : ∀ l, torusFirstStepModeCoordinates
      (firstTreeInputSlotLabel (vacuumBarePlanarWords (Subtype.val ∘ P)) l).1 ∈ Y := by
    intro l
    obtain ⟨v, hv⟩ := firstTreeInputSlotLabel_mem_support (Subtype.val ∘ P) l
    exact hYA (torusFirstStepModeCoordinates_mem_uvPlaneAnchorSites (P v).property hv)
  have hY' : torusFirstStepModeCoordinates a.1 ∈ Y := hlabel _
  have hterm : uvPlaneAnchorDist Y hY (x t) ≤ firstIntegrationLatticeLength
      (uvPlaneFastPatchDisplacement sites a (h.2.2.2 i)) := by
    unfold uvPlaneFastPatchDisplacement
    dsimp only
    rw [hsite]
    have h0 := uvPlaneAnchorDist_le_of_mem Y hY hY' (x t)
    split_ifs
    · exact h0
    · rw [← firstIntegrationLatticeLength_sub_comm]; exact h0
  have hsum : firstIntegrationLatticeLength (uvPlaneFastPatchDisplacement sites a (h.2.2.2 i)) ≤
      ∑ i, firstIntegrationLatticeLength
        (uvPlaneFastPatchDisplacement sites
          (firstTreeInputSlotLabel (vacuumBarePlanarWords (Subtype.val ∘ P))
            (firstTreeRoleExternalSlot
              (firstTreeChoiceRole (fun j => !(firstTreeInputSlotLabel
                (vacuumBarePlanarWords (Subtype.val ∘ P)) j).2) h.1.val) h.1.property i))
          (h.2.2.2 i)) :=
    Finset.single_le_sum (f := fun i => firstIntegrationLatticeLength
        (uvPlaneFastPatchDisplacement sites
          (firstTreeInputSlotLabel (vacuumBarePlanarWords (Subtype.val ∘ P))
            (firstTreeRoleExternalSlot
              (firstTreeChoiceRole (fun j => !(firstTreeInputSlotLabel
                (vacuumBarePlanarWords (Subtype.val ∘ P)) j).2) h.1.val) h.1.property i))
          (h.2.2.2 i)))
      (fun _ _ => firstIntegrationLatticeLength_nonneg _) (Finset.mem_univ i)
  have hprim := physicalT3PlaneOuterPrimitiveLength_nonneg (Subtype.val ∘ P) h
  linarith

theorem UVPlaneFastRawAddress.length_nonneg {P : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    {d : ℕ} (sites : ℕ ≃ HexCoord) (c : UVPlaneFastRawAddress P O d) :
    0 ≤ UVPlaneFastRawAddress.length sites c := by
  rcases c with u | ⟨k, I, A, h⟩
  · exact le_rfl
  · unfold UVPlaneFastRawAddress.length
    dsimp only
    exact add_nonneg (physicalT3PlaneOuterPrimitiveLength_nonneg _ h)
      (Finset.sum_nonneg fun _ _ => firstIntegrationLatticeLength_nonneg _)

end TiltedIsing.Impl.RG.Packet3

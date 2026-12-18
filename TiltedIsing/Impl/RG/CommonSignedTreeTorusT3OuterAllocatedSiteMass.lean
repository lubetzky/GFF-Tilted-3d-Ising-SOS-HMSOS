-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSignedEmission
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Joint mass of the signed UV output at a labelled BBF history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The original allocated UV BBF factor before the outgoing fields
are applied. This retains the allocation, the two factorials, the
Wick and deletion signs, and the grouped residual integral. -/
@[expose] noncomputable def physicalT3OuterAllocatedBBFFactor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) : ℂ :=
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
  let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
  let alloc i := sourceDirectionalDerivative
    (sourceAllocatedDirections owner (fun j => Pi.single (w j) 1) i)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E X) (h.1 i)) 0
  let hist := h.2.2.2.1.val
  outerBBFProduct h.2.2.1.val f.blackVertex f.whiteVertex hist
    ((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign *
      (contractionHistorySign hist : ℂ)) alloc (C.submatrix b v)

/-- The ordered primitive labels that emit at a native UV history. -/
@[expose] noncomputable def physicalT3OuterEmittingLabel
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) (i : Fin (physicalT3OuterEmittedDegree h)) :
    Fin (Fintype.card Q[T]) × Fin 2 :=
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  label (firstTreeRoleExternalSlot role h.2.1.property i)

/-- After collecting Fourier assignments, the fixed native history is
the same signed BBF factor times the wedge of its ordered outgoing
generators. This keeps the history's primitive endpoints and allocation. -/
theorem physicalT3_outerAllocated_sum_fourier_eq_word
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (L : GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace n)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) :
    let history (u : Fin (physicalT3OuterEmittedDegree h) → Fin (2*n)) :
        PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, u⟩
    (∑ u, physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L (history u) owner •
      physicalT3OuterEmittedWord (history u)) =
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C w h owner •
        ExteriorAlgebra.ιMulti ℂ (physicalT3OuterEmittedDegree h)
          (fun i => L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h i))) := by
  intro history
  let ext i := L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h i))
  let W := (ExteriorAlgebra.ιMulti ℂ (physicalT3OuterEmittedDegree h)
    (M := GeneratorSpace n)).toMultilinearMap
  have hwrite (i : Fin (physicalT3OuterEmittedDegree h)) :
      ext i = ∑ j : Fin (2*n), ext i j • Pi.single j 1 := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      ((Pi.basisFun ℂ (Fin (2*n))).sum_repr (ext i)).symm
  change _ = _ • W ext
  rw [show ext = (fun i => ∑ j : Fin (2*n), ext i j • Pi.single j 1) from funext hwrite,
    W.map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [W.map_smul_univ, smul_smul]
  have he : physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L (history u) owner =
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C w h owner * ∏ i, ext i (u i) := by
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    let P := h.2.2.1.val
    let sign := (m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign *
      (contractionHistorySign hist : ℂ)
    let emission := ∏ i, ext i (u i)
    let alloc i := sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun j => Pi.single (w j) 1) i)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
        (torusFirstStepProjectSources T E X) (h.1 i)) 0
    change outerBBFProduct P f.blackVertex f.whiteVertex hist (sign * emission) alloc (C.submatrix b v) =
      outerBBFProduct P f.blackVertex f.whiteVertex hist sign alloc (C.submatrix b v) * emission
    unfold outerBBFProduct
    ac_rfl
  rw [he]
  rfl

/-- An outgoing assignment has the signed image coefficient of each
ordered slot and the original contracted UV multiplier. -/
@[expose] noncomputable def physicalT3OuterAllocatedSiteAmplitude
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
    (o : Q[T] → HexCoord) (b : ℂ) (u : Fin (physicalT3OuterEmittedDegree h) → Q[T] × Γ[T]) : ℂ :=
  b * ∏ i, let p := physicalT3OuterEmittingLabel h i
    physicalT3OuterSiteLine cut y r p.2 (o (rgBerezinCoordinateIndex T p.1)) (o (u i).1) (u i).2

/-- The spatial weight uses the same signed displacement convention
as the image coefficient. All outgoing slots retain their own images. -/
@[expose] noncomputable def physicalT3OuterAllocatedSiteWeight
    {T : RGTorusShape} (a : ℝ)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
    (o : Q[T] → HexCoord) (u : Fin (physicalT3OuterEmittedDegree h) → Q[T] × Γ[T]) : ℝ :=
  ∏ i, let p := physicalT3OuterEmittingLabel h i
    let x := o (rgBerezinCoordinateIndex T p.1)
    let z := o (u i).1
    firstIntegrationSpatialWeight a
      (torusFirstStepModeCoordinates (if p.2 = 0 then z - x else x - z) + (u i).2.val)

/-- The signed UV outgoing coefficient has a joint absolute envelope
over all native emitted positions and images. A fixed profile pays
the degree with a torus-independent constant, multiplying the
absolute BBF factor of the original allocated history exactly once. -/
theorem physicalT3_outerAllocatedSiteAmplitude_mass_of_profile (profile : FirstParametersProfile) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (cut : TorusFirstStepCutoff), cut.profile = profile →
      ∀ a : ℝ, a ≤ c * Real.sqrt (2 * cut.cutoff.d.val) / 2 →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (r : ℝ), r ≠ 0 →
      ∀ {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
        (o : Q[T] → HexCoord), (∀ q, (o q : Q[T]) = q) → ∀ b : ℂ,
      let row u := ‖physicalT3OuterAllocatedSiteAmplitude cut y r h o b u‖ *
        physicalT3OuterAllocatedSiteWeight a h o u
      Summable row ∧ (∑' u, row u) ≤ ‖b‖ * C ^ physicalT3OuterEmittedDegree h := by
  obtain ⟨C, c, hC, hc, hmass⟩ := physicalT3_outerOutgoingNativeWord_mass_of_profile profile
  refine ⟨C, c, hC, hc, ?_⟩
  intro cut hprofile a ha T y r hr J k n h o ho b row
  obtain ⟨hs, hb⟩ := hmass cut hprofile a ha T y r hr h o ho
  have hrow : row = fun u => ‖b‖ * physicalT3OuterOutgoingNativeWordMass cut a y r h o u := by
    funext u
    simp only [row, physicalT3OuterAllocatedSiteAmplitude, physicalT3OuterAllocatedSiteWeight,
      physicalT3OuterOutgoingNativeWordMass, physicalT3OuterEmittingLabel, physicalT3OuterSiteLine,
      norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hc : (physicalT3OuterEmittingLabel h i).2 = 0
    · simp only [physicalT3OuterEmittingLabel] at hc
      simp only [hc, ite_true, decide_true]
      ring
    · simp only [physicalT3OuterEmittingLabel] at hc
      simp only [hc, ite_false, decide_false]
      ring
  rw [hrow, tsum_mul_left]
  exact ⟨hs.mul_left _, mul_le_mul_of_nonneg_left hb (norm_nonneg _)⟩

end TiltedIsing.Impl.RG.Packet3

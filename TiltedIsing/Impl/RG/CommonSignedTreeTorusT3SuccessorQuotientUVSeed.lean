-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientUVOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumProjection

/-! # The primitive torus seed fibre at a finite UV cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- At a single connected UV order, keep the primitive endpoint tuple,
BBF history, source allocation and ordered site assignment. The
scalar sector is dropped at the incoming boundary. -/
@[expose] def UVPreparedAtomAtOrder
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (k m : ℕ) (v : QuotientWord T) :=
  let H := {h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes // ∀ a, h.1 a ∈ inputs}
  let B := Σ h : H, (Fin m → Fin (k + 1)) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])
  {b : B // v.1 ≠ 0 ∧ physicalT3OuterSiteWord G b.1.val b.2.2 = v}

noncomputable instance uvPreparedAtomAtOrderFintype
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (k m : ℕ) (v : QuotientWord T) :
    Fintype (UVPreparedAtomAtOrder G inputs k m v) := by
  unfold UVPreparedAtomAtOrder
  dsimp only
  letI : Fintype {h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes // ∀ a, h.1 a ∈ inputs} := by
    unfold PhysicalTorusOuterHistory
    infer_instance
  infer_instance

/-- The native primitive weight in raw kernel units. The same degree
factorial is removed by exterior evaluation of the assembled word. -/
@[expose] noncomputable def uvPreparedAtomWeightAtOrder
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (G : CoefficientRgSampledPhysicalGrid T)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) (v : QuotientWord T) (b : UVPreparedAtomAtOrder G inputs k m v) : ℂ :=
  (v.1.factorial : ℂ) *
    (physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L b.val.1.val b.val.2.1 *
      ∏ j, physicalT3AssignedSlotSiteCoefficient G (b.val.1.val.2.2.2.2 j) (b.val.2.2 j))

/-- The exact word fibre of the native primitive truncation inherits
all endpoint and allocation labels, including the empty source word.
Centering deletes the scalar word only. -/
theorem uvQuotientChild_eq_occurrenceSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (G : CoefficientRgSampledPhysicalGrid T)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) (v : QuotientWord T) :
    (if v.1 = 0 then 0 else (v.1.factorial : ℂ) *
      physicalT3OuterQuotientChild D β ξ hT cut y G w inputs C L k v) =
      ∑ b : UVPreparedAtomAtOrder G inputs k m v,
        uvPreparedAtomWeightAtOrder D β ξ hT cut y G w inputs C L k v b := by
  classical
  by_cases hv : v.1 = 0
  · letI : IsEmpty (UVPreparedAtomAtOrder G inputs k m v) :=
      ⟨fun b => b.property.1 hv⟩
    rw [if_pos hv, Fintype.sum_empty]
  · rw [if_neg hv, physicalT3OuterQuotientChild, Finset.mul_sum]
    let H := {h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes // ∀ a, h.1 a ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    let B := Σ h : H, (Fin m → Fin (k + 1)) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])
    let e : {b : B // physicalT3OuterSiteWord G b.1.val b.2.2 = v} ≃
        UVPreparedAtomAtOrder G inputs k m v :=
      Equiv.subtypeEquivRight (fun _ => ⟨fun h => ⟨hv, h⟩, And.right⟩)
    exact e.sum_comp (uvPreparedAtomWeightAtOrder D β ξ hT cut y G w inputs C L k v)

/-- The degree factorial cancels in the exterior readout of a
primitive coefficient. Centering the independent finite logarithm
deletes its degree-zero word, including at source order zero. -/
theorem uvQuotientChild_centeredReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) (I : Finset (Fin (2 * G.modes))) :
    let H := {h : PhysicalTorusOuterHistory J[T,E] (k + 1) G.modes // ∀ a, h.1 a ∈ inputs}
    let B := Σ h : H, (Fin m → Fin (k + 1)) × (Fin (physicalT3OuterEmittedDegree h.val) → Q[T])
    let emit (b : B) := physicalT3OuterSiteWord G b.1.val b.2.2
    letI : Fintype (Set.range emit) := (Set.finite_range emit).fintype
    let U X := physicalT3OuterLogOrderAtInputs D β ξ hT cut y X inputs C L (k + 1)
    physicalT3PreparedInteractionReadout
        (fun X => U X - grassmannScalarPart G.modes (U X) • 1) w I =
      ∑ v : Set.range emit,
        ((v.val.1.factorial : ℂ)⁻¹ *
          (if v.val.1 = 0 then 0 else (v.val.1.factorial : ℂ) *
            physicalT3OuterQuotientChild D β ξ hT cut y G w inputs C L k v.val)) *
          (monomialBasis G.modes).coord I (ExteriorAlgebra.ιMulti ℂ v.val.1
            (physicalT3SiteGenerator G A ∘ v.val.2)) := by
  classical
  intro H B emit U
  by_cases hI : I = ∅
  · subst I
    have h0 : (fun X => (monomialBasis G.modes).coord ∅
        (U X - grassmannScalarPart G.modes (U X) • 1)) = fun _ => 0 := by
      funext X
      simp [grassmannScalarPart, map_smul, ← monomialBasis_empty G.modes, Module.Basis.coord_apply]
    unfold physicalT3PreparedInteractionReadout
    rw [h0]
    have ht : coefficientRgSourceTaylorReadout
        (fun _ : CoefficientRgFiniteSource E => (0 : ℂ)) w = 0 := by
      simp [coefficientRgSourceTaylorReadout]
    rw [ht]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases hzero : v.val.1 = 0
    · simp [hzero]
    · have hAug := vacuumPlanarSpatial_scalarPart_wedge_eq_zero (Nat.pos_of_ne_zero hzero)
        (physicalT3SiteGenerator G A ∘ v.val.2)
      simp only [grassmannScalarPart] at hAug
      rw [hAug, mul_zero]
  · have hOne : (monomialBasis G.modes).coord I (1 : Algebra G.modes) = 0 := by
      rw [← monomialBasis_empty G.modes, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hI]
    have hread : physicalT3PreparedInteractionReadout
        (fun X => U X - grassmannScalarPart G.modes (U X) • 1) w I =
        physicalT3PreparedInteractionReadout U w I := by
      simp only [physicalT3PreparedInteractionReadout, map_sub, map_smul, hOne, smul_zero, sub_zero]
    rw [hread, physicalT3OuterLogOrderAtInputs_eq_quotientChildSum D β ξ hT cut y G A w inputs C L k I]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only
    by_cases hzero : v.val.1 = 0
    · have hW : ExteriorAlgebra.ιMulti ℂ v.val.1 (physicalT3SiteGenerator G A ∘ v.val.2) = 1 := by
        rcases v with ⟨⟨n, u⟩, hv⟩
        change n = 0 at hzero
        subst n
        exact ExteriorAlgebra.ιMulti_zero_apply _
      simp only [hW, hOne, mul_zero]
    · rw [if_neg hzero, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

/-- The finite primitive and connected-order windows of the UV seed. -/
structure UVQuotientCutoff (T : RGTorusShape) (E : Finset CoefficientRgEdge) where
  inputs : Finset (TorusFirstTreesInput T J[T,E])
  orders : Finset ℕ

/-- A primitive history, or a source-independent local term actually
inserted into the UV input. The primitive history has an original
allocation of the ordered source word to its endpoint slots. -/
@[expose] def UVQuotientCutoff.Atom {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (G : CoefficientRgSampledPhysicalGrid T) (w : SourceWord)
    (v : QuotientWord T) :=
  ((Σ k : ↥F.orders, UVPreparedAtomAtOrder G F.inputs k.val w.length v) ×
    {_u : Unit // ∀ i : Fin w.length, w.get i ∈ E}) ⊕ PreparedDiagonalOccurrence G w v

noncomputable instance UVQuotientCutoff.atomFintype {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (G : CoefficientRgSampledPhysicalGrid T) (w : SourceWord)
    (v : QuotientWord T) : Fintype (F.Atom G w v) := by
  unfold UVQuotientCutoff.Atom
  infer_instance

section UVSeed

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
variable {T : RGTorusShape} (hT : T ∈ D.tori)
variable (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (G : CoefficientRgSampledPhysicalGrid T)
variable {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
variable (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
  (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
variable (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
variable (localDiagonal : Fin G.modes → ℂ)

/-- The cutoff UV input in quotient words. The local diagonal is the
one in the primitive input convention, and is independent of the
ordered source word. -/
@[expose] noncomputable def UVQuotientCutoff.coefficient (w : SourceWord) (v : QuotientWord T) : ℂ :=
  (if hw : ∀ i : Fin w.length, w.get i ∈ E then
    ∑ k ∈ F.orders, if v.1 = 0 then 0 else (v.1.factorial : ℂ) *
      physicalT3OuterQuotientChild D β ξ hT cut y G (fun i => ⟨w.get i, hw i⟩) F.inputs C L k v
  else 0) + preparedDiagonalSiteCoefficient G localDiagonal w v

/-- The UV multipliers retain the endpoint and site factors of the
primitive coefficient or the native mode weight of the local insertion. -/
@[expose] noncomputable def UVQuotientCutoff.atomWeight (w : SourceWord) (v : QuotientWord T) :
    F.Atom G w v → ℂ
  | .inl ⟨⟨k, b⟩, h⟩ => uvPreparedAtomWeightAtOrder D β ξ hT cut y G
      (fun i => ⟨w.get i, h.property i⟩) F.inputs C L k.val v b
  | .inr a => preparedDiagonalSiteWeight G localDiagonal a.val.1 a.val.2

/-- The original finite torus primitive fibres give the raw quotient
seed on every ordered source and site word. -/
theorem UVQuotientCutoff.coefficient_eq_atomSum (w : SourceWord) (v : QuotientWord T) :
    F.coefficient D β ξ hT cut y G C L localDiagonal w v =
      ∑ a : F.Atom G w v, F.atomWeight D β ξ hT cut y G C L localDiagonal w v a := by
  classical
  let U := Σ k : ↥F.orders, UVPreparedAtomAtOrder G F.inputs k.val w.length v
  let Guard := {_u : Unit // ∀ i : Fin w.length, w.get i ∈ E}
  letI : Fintype U := by unfold U; infer_instance
  letI : Fintype Guard := by unfold Guard; exact Subtype.fintype _
  let inherited (a : U × Guard) := uvPreparedAtomWeightAtOrder D β ξ hT cut y G
    (fun i => ⟨w.get i, a.2.property i⟩) F.inputs C L a.1.1.val v a.1.2
  let localWeight (a : PreparedDiagonalOccurrence G w v) :=
    preparedDiagonalSiteWeight G localDiagonal a.val.1 a.val.2
  have hShape :
      (∑ a : F.Atom G w v, F.atomWeight D β ξ hT cut y G C L localDiagonal w v a) =
        ∑ a : (U × Guard) ⊕ PreparedDiagonalOccurrence G w v, Sum.elim inherited localWeight a := by
    change (∑ a ∈ @Finset.univ ((U × Guard) ⊕ PreparedDiagonalOccurrence G w v)
      (F.atomFintype G w v), F.atomWeight D β ξ hT cut y G C L localDiagonal w v a) = _
    refine Finset.sum_congr
      (congrArg (@Finset.univ ((U × Guard) ⊕ PreparedDiagonalOccurrence G w v))
        (Subsingleton.elim _ _)) ?_
    intro a _
    cases a <;> rfl
  rw [hShape, UVQuotientCutoff.coefficient, Fintype.sum_sum_type]
  have hLocal : preparedDiagonalSiteCoefficient G localDiagonal w v = ∑ a, localWeight a :=
    preparedDiagonalSiteCoefficient_eq_occurrenceSum G localDiagonal w v
  refine congrArg₂ (· + ·) ?_ hLocal
  change _ = ∑ a : U × Guard, inherited a
  rw [Fintype.sum_prod_type]
  by_cases hw : ∀ i : Fin w.length, w.get i ∈ E
  · let h₀ : Guard := ⟨(), hw⟩
    have hGuard (a : U) : (∑ h : Guard, inherited (a, h)) = inherited (a, h₀) := by
      apply Finset.sum_eq_single h₀
      · intro h _ hne
        exact (hne (Subtype.ext (Subsingleton.elim _ _))).elim
      · simp
    rw [dif_pos hw, ← Finset.sum_coe_sort F.orders]
    simp_rw [hGuard]
    change _ = ∑ a : Σ k : ↥F.orders, UVPreparedAtomAtOrder G F.inputs k.val w.length v,
      inherited (a, h₀)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    exact uvQuotientChild_eq_occurrenceSum D β ξ hT cut y G (fun i => ⟨w.get i, hw i⟩)
      F.inputs C L k.val v
  · rw [dif_neg hw]
    symm
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun h _ => (hw h.property).elim

/-- The exact finite quotient binding, from the independently truncated
primitive and native vertex data to the nested prepared atoms. At an
upper vertex use its allocated subword and full absolute child word. -/
theorem preparedQuotientCoefficient_eq_uvAtomSum
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (S : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    preparedQuotientCoefficient G A V S (F.coefficient D β ξ hT cut y G C L localDiagonal) k w v =
      ∑ a : PreparedQuotientAtom G S (F.Atom G) k w v,
        preparedQuotientAtomWeight G A V S
          (F.atomWeight D β ξ hT cut y G C L localDiagonal) k w v a :=
  preparedQuotientCoefficient_eq_atomSum_of_seed G A V S _ _ _
    (F.coefficient_eq_atomSum D β ξ hT cut y G C L localDiagonal) k w v

end UVSeed

/-- Finite prepared quotient coefficient on the compensated member.
At the primitive boundary use the independent absorbed moment's
effective covariance, retained map and deterministic residual
quadratic. At positive depth use the actual history of that
member and the given finite vertex windows. -/
@[expose] noncomputable def physicalPreparedQuotientCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) : ℂ :=
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
  let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
  preparedQuotientCoefficient G (movingNativeChart O) V R
    (F.coefficient D β ξ hT cut G.twist G C L (preparedUVResidualDiagonal G S O 0)) k w v

/-- At each finite cutoff, every absolute quotient child coefficient
of the compensated member in raw kernel units expands into its
primitive, contracted, carry and local occurrences. No recovery
of signed amplitudes from an exterior coordinate is involved. -/
theorem physicalPreparedQuotientCoefficient_eq_atomSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    physicalPreparedQuotientCoefficient D β ξ hT G S O cut r out F V R k w v =
      ∑ a : PreparedQuotientAtom G R (F.Atom G) k w v,
        preparedQuotientAtomWeight G (movingNativeChart O) V R
          (F.atomWeight D β ξ hT cut G.twist G C L (preparedUVResidualDiagonal G S O 0)) k w v a :=
  preparedQuotientCoefficient_eq_uvAtomSum D β ξ hT cut G.twist G F _ _ _
    (movingNativeChart O) V R k w v

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor


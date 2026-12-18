-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterChildWords
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalWordReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PreparedSiteSlots
import TiltedIsing.Impl.Grassmann.Relabel

/-! # Forward quotient-site expansion of the assigned UV slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The quotient label of an assigned Fourier slot, including its colour.
The primitive input occurrence stays on the UV history. -/
@[expose] noncomputable def physicalT3AssignedSlotLabel {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (a : Fin (2 * G.modes)) : Fin 4 :=
  match (colorSumEquiv G.modes).symm a with
  | .inl j => jetBlackLabel (G.grid j).1
  | .inr j => jetWhiteLabel (G.grid j).1

/-- Inverse Fourier coefficient at a receiving quotient site. The black
site field already has an inverse-volume factor, so the black inverse
coefficient has no such factor. -/
@[expose] noncomputable def physicalT3AssignedSlotSiteCoefficient {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (a : Fin (2 * G.modes)) (x : Q[T]) : ℂ :=
  match (colorSumEquiv G.modes).symm a with
  | .inl j => finiteVolumeBBFCharge (jetBlackLabel (G.grid j).1) (G.grid j).2 (-x)
  | .inr j => (Fintype.card Q[T] : ℂ)⁻¹ *
      finiteVolumeBBFCharge (jetWhiteLabel (G.grid j).1) (G.grid j).2 (-x)

private theorem physicalT3GridField_eq_inverseSiteSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (α : Fin 4) (χ : AddChar Q[T] ℂ) :
    (∑ x : Q[T], finiteVolumeBBFCharge α χ (-x) •
      physicalT3SiteGenerator G A ((α, JetMultiIndex.zero), x)) =
    (Fintype.card Q[T] : ℂ) • finiteVolumeBBFGridField Γ[T] G.grid α χ := by
  simp only [physicalT3SiteGenerator, finiteVolumeBBFSiteField, jetLegMultiplier_zero,
    one_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, chargedCharacter_orthogonality]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- An assigned Fourier generator equals the forward sum over its receiving
site slots. This is a linear identity on one slot, before taking a wedge. -/
theorem physicalT3AssignedSlot_eq_siteSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (a : Fin (2 * G.modes)) :
    Pi.single a (1 : ℂ) =
      ∑ x : Q[T], physicalT3AssignedSlotSiteCoefficient G a x •
        physicalT3SiteGenerator G A ((physicalT3AssignedSlotLabel G a, JetMultiIndex.zero), x) := by
  let N : ℂ := Fintype.card Q[T]
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← (colorSumEquiv G.modes).apply_symm_apply a]
  generalize (colorSumEquiv G.modes).symm a = b
  have hblack (ω : Fin 2) : (jetBlackLabel ω).val % 2 = 0 := by simp [jetBlackLabel]
  have hwhite (ω : Fin 2) : ¬ (jetWhiteLabel ω).val % 2 = 0 := by simp [jetWhiteLabel]
  have hflavourB (ω : Fin 2) : infraredLabelFlavor (jetBlackLabel ω) = ω := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetBlackLabel]
  have hflavourW (ω : Fin 2) : infraredLabelFlavor (jetWhiteLabel ω) = ω := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetWhiteLabel]
    omega
  cases b with
  | inl j =>
    simp only [physicalT3AssignedSlotSiteCoefficient, physicalT3AssignedSlotLabel,
      Equiv.symm_apply_apply]
    rw [physicalT3GridField_eq_inverseSiteSum,
      show finiteVolumeBBFGridField Γ[T] G.grid (jetBlackLabel (G.grid j).1) (G.grid j).2 =
        N⁻¹ • blackVector j by
          simp only [N, finiteVolumeBBFGridField, hblack, hflavourB, ite_true, Prod.mk.eta,
            Equiv.symm_apply_apply]]
    rw [smul_smul, mul_inv_cancel₀ hN, one_smul]
    simp only [colorSumEquiv_inl, blackVector]
  | inr j =>
    simp only [physicalT3AssignedSlotSiteCoefficient, physicalT3AssignedSlotLabel,
      Equiv.symm_apply_apply, mul_smul, ← Finset.smul_sum]
    rw [physicalT3GridField_eq_inverseSiteSum,
      show finiteVolumeBBFGridField Γ[T] G.grid (jetWhiteLabel (G.grid j).1) (G.grid j).2 =
        whiteVector j by
          simp only [finiteVolumeBBFGridField, hwhite, hflavourW, ite_false, Prod.mk.eta,
            Equiv.symm_apply_apply]]
    rw [smul_smul, inv_mul_cancel₀ hN, one_smul]
    simp only [colorSumEquiv_inr, whiteVector]

/-- The independent assignment of receiving sites is slotwise. Each term
uses the original ordering, including repeated sites or labels. -/
theorem physicalT3AssignedWord_eq_siteSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {d : ℕ} (v : Fin d → Fin (2 * G.modes)) :
    ExteriorAlgebra.ιMulti ℂ d (fun i => Pi.single (v i) 1) =
      ∑ x : Fin d → Q[T], (∏ i, physicalT3AssignedSlotSiteCoefficient G (v i) (x i)) •
        ExteriorAlgebra.ιMulti ℂ d
          (fun i => physicalT3SiteGenerator G A
            ((physicalT3AssignedSlotLabel G (v i), JetMultiIndex.zero), x i)) := by
  let W := (ExteriorAlgebra.ιMulti ℂ d (M := GeneratorSpace G.modes)).toMultilinearMap
  simp only [physicalT3AssignedSlot_eq_siteSum G A]
  change W (fun i => ∑ x : Q[T], physicalT3AssignedSlotSiteCoefficient G (v i) x •
    physicalT3SiteGenerator G A ((physicalT3AssignedSlotLabel G (v i), JetMultiIndex.zero), x)) = _
  rw [W.map_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact W.map_smul_univ _ _

/-- The number of sites in the original balanced choice's emitted word. -/
@[expose] noncomputable def physicalT3OuterEmittedDegree
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) : ℕ :=
  let word := physicalTorusOuterWords h.1
  let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel word j).2 != 0) h.2.1.val
  firstTreeRoleCount role .external

/-- The site expansion of one UV history, with a scalar already assigned
to its native channel. No quotient coordinates are identified in the
receiving assignments. -/
@[expose] noncomputable def physicalT3OuterSiteEmission
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (h : PhysicalTorusOuterHistory J k G.modes) (c : ℂ) : Algebra G.modes :=
  let d := physicalT3OuterEmittedDegree h
  let v : Fin d → Fin (2 * G.modes) := h.2.2.2.2
  ∑ x : Fin d → Q[T], (c * ∏ i, physicalT3AssignedSlotSiteCoefficient G (v i) (x i)) •
    ExteriorAlgebra.ιMulti ℂ d (fun i => physicalT3SiteGenerator G A
      ((physicalT3AssignedSlotLabel G (v i), JetMultiIndex.zero), x i))

/-- The site expansion uses exactly the assigned native multiplier. -/
theorem physicalT3OuterSiteEmission_eq_emittedWord
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (h : PhysicalTorusOuterHistory J k G.modes) (c : ℂ) :
    physicalT3OuterSiteEmission G A h c = c • physicalT3OuterEmittedWord h := by
  let d := physicalT3OuterEmittedDegree h
  let v : Fin d → Fin (2 * G.modes) := h.2.2.2.2
  have hv : physicalT3OuterEmittedWord h =
      ExteriorAlgebra.ιMulti ℂ d (fun i => Pi.single (v i) 1) := rfl
  rw [hv, physicalT3AssignedWord_eq_siteSum G A, Finset.smul_sum]
  simp only [physicalT3OuterSiteEmission, smul_smul, d, v]

/-- At each positive formal UV order, expand the independent cutoff
logarithm into ordered quotient fields. A receiving assignment is
attached to every original emitted slot, and the native lower multiplier
is still evaluated at its original history and source allocation. -/
theorem physicalT3OuterLogOrderAtInputs_eq_siteEmissionSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) (I : Finset (Fin (2 * G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k + 1) G.modes // ∀ v, h.1 v ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    physicalT3PreparedInteractionReadout
        (fun X => physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1)) w I =
      (monomialBasis G.modes).coord I (∑ h : H, ∑ owner : Fin m → Fin (k + 1),
        physicalT3OuterSiteEmission G A h.val
          (physicalT3OuterAllocatedAmplitude F β ξ hT cut y C w L h.val owner)) := by
  intro J H
  let _ : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  simp only [physicalT3OuterSiteEmission_eq_emittedWord]
  exact physicalT3OuterLogOrderAtInputs_eq_emittedWordSum F β ξ hT cut y w inputs C L k I

end TiltedIsing.Impl.RG.Packet3


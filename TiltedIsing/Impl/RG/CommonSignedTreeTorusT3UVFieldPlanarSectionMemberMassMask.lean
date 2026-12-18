-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCompensatedWindowMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarWindowMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOrdinaryCorrectionProfile

/-! # The physical envelope used for finite planar section readbacks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical ENNReal

local instance uvFieldPlanarSectionMemberOccurrenceOrderMask : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The same compensated member envelope controls the entire positive
root series, every finite box of primitive orders in the original planar
fits, and each retained history sum. The finite-section readback and
its section omission can therefore use a single set of reserves. -/
theorem physicalT3_masked_uvPlanarSection_historyMass_of_memberEnvelope
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (E : JetKernel (P.O i y).shell.p)
    (hEnv : ∀ n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      ‖E.value n γ z‖ =
        ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y)
          (P.O i y).shell.p) n γ z‖)
    {κ ρ Ci Cg Cp : ℝ} (hρ : 0 < ρ) :
    let O := P.O i y
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let A := vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
    let K := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
    JetKernelTreeShellControl g κ r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    A.FiniteAt κ ρ r →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * (A.normAt κ ρ r).toReal / 2 < 1 →
    Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => A.value) Fin.elim0 κ ρ (r/2) u.1 u.2) ∧
    (∀ (k : ℕ) (fits : FirstTreeCanonicalInput → Prop) m γ z,
      ∑ j : Fin (k+1), ‖K fits j.val m γ z‖ ≤ ‖A.value m γ z‖) ∧
    (∀ (l : ℕ) (d : JetKernelOneStepColorDatum (l+1))
      (γ : Fin d.external → JetLeg) (z : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun j =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => A.value)) (γ ∘ σ) (z ∘ σ) j‖)) := by
  intro O r g A K control hpoint hSpatial hScale hFin hUnary hReserve hSmall
  let w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ := fun _ _ => 0
  have hz : firstBulkSourceMarkedNorm w a c 1 ≤ 0 := by simp [w, firstBulkSourceMarkedNorm]
  let U : SourceWord → Raw := fun e => match e with
    | [] => A.value
    | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
  have hBudget : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g U Fin.elim0 κ ρ (r/2) u.1 u.2) :=
    (vacuumPlanar_ordinaryCorrectionSectorRoots_total_le_of_outerBudgets O A w
      (fun _ _ _ => rfl) a c 1 (by norm_num) 0 (by simp) hz hρ control hpoint
      hSpatial hScale hFin hUnary hReserve hSmall).1
  have hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => A.value) Fin.elim0 κ ρ (r/2) u.1 u.2) := by
    refine hBudget.congr ?_
    rintro ⟨z,i⟩
    have hEmpty {m : ℕ} (owner : Fin ([] : SourceWord).length → Fin m) (j : Fin m) :
        subword [] owner j = [] := by simp [subword, List.ofFn_zero]
    simp only [vacuumPlanarCorrectionSectorRoot, List.ofFn_zero]
    rcases i with _ | (d | ⟨m,d⟩) <;>
      simp only [vacuumPlanarCorrectionRootEnvelope, vacuumPlanarAllocatedCorrectionEnvelope, hEmpty, U]
  have hChild (k : ℕ) (fits) m γ z : ∑ j : Fin (k+1), ‖K fits j.val m γ z‖ ≤ ‖A.value m γ z‖ := by
    have hJoint := physicalT3_nativeUVPlanarCompensatedWindowMask_jointMass_le_of_outerEnvelope
      Q P i y sites a c B hB hbound E hEnv fits m γ z
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm]
    refine le_trans ?_ hJoint
    let e : Fin (k+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    change (∑ j : Fin (k+1), ‖K fits (e j) m γ z‖ₑ) ≤
      ∑' j : ℕ, ‖K fits j m γ z‖ₑ
    rw [← Finset.sum_map Finset.univ e (fun j : ℕ => ‖K fits j m γ z‖ₑ)]
    exact ENNReal.sum_le_tsum _
  refine ⟨hMass, hChild, ?_⟩
  intro u d γ z σ
  exact vacuumPlanar_correctionHistory_summable_of_outerBudgets O A w
    (fun _ _ _ => rfl) a c 1 (by norm_num) 0 (by simp) hz hρ control hpoint hSpatial hScale hFin
    [] d (fun j => j.elim0) (γ ∘ σ) (z ∘ σ)

end TiltedIsing.Impl.RG.Packet3

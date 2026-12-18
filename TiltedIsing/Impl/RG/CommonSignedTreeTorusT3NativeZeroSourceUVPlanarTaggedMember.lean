-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarWindowMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOrdinaryCorrectionProfile

/-! # Original-member planar patch limit on tagged receiving coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped Classical ENNReal Topology

local instance nativeUVPlanarTaggedMemberOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The original compensated outer patch windows converge on each
cutoff-zero receiving coordinate at the specified total primitive
order. The common positive correction budget is used before the
lattice images or signed colour roots are summed. -/
theorem physicalT3_nativeUVPlanarTaggedRootImages_tendsto_of_memberEnvelope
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
    {κ ρ Ci Cg Cp : ℝ} (hρ : 0 < ρ)
    (Γ : AddSubgroup Pt) (n : ℕ) (α : Fin (n+2) → JetLeg)
    (τ : Fin (n+1) → AddChar Γ ℂ) (hτ : ∀ j γ, ‖τ j γ‖ = 1)
    (q : Fin (n+1) → Pt ⧸ Γ) (k : ℕ) :
    let O := P.O i y
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let A := vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    let V (j : ℕ) := (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound j).value
    let row (U : ℕ → Raw) :=
      ∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ j, τ j (u.1 j)) * physicalT3NativeUVPlanarTaggedRoot g U k u.2 (n+2) α
          (@Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))
    JetKernelTreeShellControl g κ r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    A.FiniteAt κ ρ r →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * (A.normAt κ ρ r).toReal / 2 < 1 →
    Tendsto (fun window => row (K window)) atTop (𝓝 (row V)) := by
  intro O r g A K V row control hpoint hSpatial hScale hFin hUnary hReserve hSmall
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
  have hChild (window) m γ z : ∑ j : Fin (k+1), ‖K window j.val m γ z‖ ≤ ‖A.value m γ z‖ := by
    have hJoint := physicalT3_nativeUVPlanarCompensatedWindow_jointMass_le_of_outerEnvelope
      Q P i y sites a c B hB hbound E hEnv window m γ z
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm]
    refine le_trans ?_ hJoint
    let e : Fin (k+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    change (∑ j : Fin (k+1), ‖K window (e j) m γ z‖ₑ) ≤
      ∑' j : ℕ, ‖K window j m γ z‖ₑ
    rw [← Finset.sum_map Finset.univ e (fun j : ℕ => ‖K window j m γ z‖ₑ)]
    exact ENNReal.sum_le_tsum _
  apply physicalT3_nativeUVPlanarTaggedRootImages_tendsto_of_childMass g A.value
    control.kappa_nonneg hρ (half_pos control.scale_pos) hMass Γ n α τ hτ q k K V
    (fun j m γ z => physicalT3_nativeUVPlanarCompensatedWindow_tendsto_of_outputBounds
      Q P i y sites a c B hB hbound j m γ z) hChild
  intro u d γ z σ
  exact vacuumPlanar_correctionHistory_summable_of_outerBudgets O A w
    (fun _ _ _ => rfl) a c 1 (by norm_num) 0 (by simp) hz hρ control hpoint hSpatial hScale hFin
    [] d (fun j => j.elim0) (γ ∘ σ) (z ∘ σ)

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCompensatedEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumLimit

/-! # Planar patch exhaustion through a fixed cutoff-zero contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped Classical ENNReal Topology

local instance nativeUVPlanarCorrectionWindowOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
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

private theorem nativeUVPlanarOuterWindowRaw_tendsto
    (k n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    Tendsto (fun window => physicalT3NativeUVPlanarOuterWindowRaw Q P i y sites window k n α x)
      atTop (𝓝 ((physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound
        (k+1)).value n α x)) := by
  simp only [physicalT3NativeUVPlanarOuterWindowRaw, physicalT3NativeUVPlanarOuterKernelOrder,
    Nat.add_one_ne_zero, ite_false, coefficientRgZeroJetRaw]
  split_ifs
  · simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport]
    exact (tendsto_const_nhds.mul
      (physicalT3_nativeUVPlanarOuterWindow_tendsto_of_outputBounds Q (P.K i)
        P.packingSize (P.packing i) sites y a c B hB hbound _ (k+1))).mul tendsto_const_nhds
  · exact tendsto_const_nhds

/-- The finite window of a primitive outer child. The compensating jet is
fixed at primitive order zero, and a positive order uses the literal original
patch mask. -/
@[expose] noncomputable def physicalT3NativeUVPlanarCompensatedWindowRaw
    (window : Finset HexVertex) (k : ℕ) : Raw :=
  match k with
  | 0 => (JetKernel.localize (P.O i y).shell.p (P.O i y).shell.dStar.val
      (coefficientRgCompensatingJet y.val)).value
  | k+1 => physicalT3NativeUVPlanarOuterWindowRaw Q P i y sites window k

include B hB hbound in
/-- The original member's rooted ordinary output bound supplies a finite jet
envelope at the working spatial and degree weights. -/
theorem physicalT3_nativeUVPlanarOuterEnvelope_of_outputBounds
    (ε : ConditionalRGDegreeParameter) (κ : {x : ℝ // 0 < x}) {ρ η : ℝ}
    (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹) (hc : 4 / ε.val ≤ c.val)
    (hη : 0 < η) (hspace : 2 * κ.val * Real.sqrt s.val + η ≤ a.val) (hs : s.val ≤ 1) :
    let O := P.O i y
    ∃ E : JetKernel O.shell.p, E.FiniteAt κ.val ρ s.val ∧
      ∀ n (γ : Fin n → JetLeg) (z : Fin n → Pt),
        ‖E.value n γ z‖ =
          ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
            (vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y)
            O.shell.p) n γ z‖ := by
  intro O
  obtain ⟨hE, _, hFin⟩ := vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_anchored Q (P.K i)
    P.packingSize (P.packing i) sites y a c (movingNativeScale O.shell.dStar) O.shell.p
    (physicalT2_nativeSeparated O) ε s κ η ρ hs hη hspace hc hρ.le hρε B hB hbound
  exact ⟨_, hFin, vacuumPlanarOuterOrdinaryInteraction_value_norm Q (P.K i)
    P.packingSize (P.packing i) sites y a c (movingNativeScale O.shell.dStar) O.shell.p
    (physicalT2_nativeSeparated O) hE⟩

/-- A common finite envelope on the primitive children permits the planar
patch limit in the canonical colour contraction. The bound is used before
summing the internal words, compatible histories and exterior permutations. -/
theorem physicalT3_nativeUVPlanarColorContraction_tendsto_of_childEnvelope
    (O : AdaptedInfraredCutoffData) (a c : {x : ℝ // 0 < x})
    {κ ρ Ci Cg Cp : ℝ} (hρ : 0 < ρ)
    (control : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) Ci Cg)
    (hpoint : ∀ u v : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value u v‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (u.2 - v.2) ≤
        Cp * infraredScale O.shell 0 ^ (1 + (u.1.2.order + v.1.2.order)))
    (hSpatial : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hScale : infraredScale O.shell 0 ≤ 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (K : Finset HexVertex → Fin (r+1) → Raw) (V : Fin (r+1) → JetKernel O.shell.p)
    (A : JetKernel O.shell.p) (hFinA : A.FiniteAt κ ρ (infraredScale O.shell 0))
    (hRaw : ∀ window j n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      ‖K window j n γ z‖ ≤ ‖A.value n γ z‖)
    (hRawLimit : ∀ j n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      Tendsto (fun window => K window j n γ z) atTop (𝓝 ((V j).value n γ z)))
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    Tendsto (fun window => sourceRGRawColorContraction g (r+1) d (K window) d.external α x)
      atTop (𝓝 ((JetKernel.oneStepColorContraction g (r+1) d V).value d.external α x)) := by
  intro g
  let mask := sourceRGRawMaskedInput d.family d.mask
  let envelope := mask (fun _ => A.value)
  let limit := mask (fun j => (V j).value)
  have hlim j γ z : Tendsto (fun window => mask (K window) j γ z) atTop (𝓝 (limit j γ z)) := by
    by_cases hm : d.mask j γ
    · simpa only [limit, mask, sourceRGRawMaskedInput, ite_eq_left hm] using hRawLimit j _ γ z
    · simpa only [limit, mask, sourceRGRawMaskedInput, ite_eq_right hm] using
        (tendsto_const_nhds : Tendsto (fun _ : Finset HexVertex => (0 : ℂ)) atTop (𝓝 0))
  have hK window j γ z : ‖mask (K window) j γ z‖ ≤ ‖envelope j γ z‖ := by
    simp only [mask, envelope, sourceRGRawMaskedInput]
    split_ifs
    · exact hRaw window j _ γ z
    · exact le_rfl
  have hV j γ z := le_of_tendsto (hlim j γ z).norm
    (Eventually.of_forall (fun window => hK window j γ z))
  have hHist (σ : Equiv.Perm (Fin d.external)) :
      Summable (fun u => ‖correctionRetainedHistoryRow d.family g.value envelope
        (α ∘ σ) (x ∘ σ) u‖) := by
    have hz : firstBulkSourceMarkedNorm (fun _ _ => 0) a c 1 ≤ 0 := by
      simp [firstBulkSourceMarkedNorm]
    exact vacuumPlanar_correctionHistory_summable_of_outerBudgets O A (fun _ _ => 0)
      (fun _ _ _ => rfl) a c 1 (by norm_num) 0 (by simp) hz hρ control hpoint hSpatial hScale hFinA
      [] d (fun j => j.elim0) (α ∘ σ) (x ∘ σ)
  have h := (correctionAlternatingContraction_windowLimit_of_childEnvelope
    d.family (fun j => (d.length j).symm ▸ d.even j) g.value (fun window => mask (K window))
    limit envelope hlim hK hV α x hHist).2
  have hd : d.external =
      firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := rfl
  have hMask : limit = jetKernelOneStepMaskedInput d.family d.mask V := by
    funext j γ z
    simp only [limit, mask, sourceRGRawMaskedInput, jetKernelOneStepMaskedInput]
  rw [JetKernel.oneStepColorContraction_value, ← hMask]
  simpa only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_left hd, mask] using h

include a c B hB hbound in
/-- The compensated patch windows share an absolute envelope at every
primitive order. The deterministic jet and the ordinary coefficients
contribute separately to its norm. -/
theorem physicalT3_nativeUVPlanarCompensatedWindow_norm_le_of_outerEnvelope
    (E : JetKernel (P.O i y).shell.p)
    (hEnv : ∀ n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      ‖E.value n γ z‖ =
        ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y)
          (P.O i y).shell.p) n γ z‖)
    (window : Finset HexVertex) (k n : ℕ) (γ : Fin n → JetLeg) (z : Fin n → Pt) :
    let J := JetKernel.localize (P.O i y).shell.p (P.O i y).shell.dStar.val
      (coefficientRgCompensatingJet y.val)
    ‖physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window k n γ z‖ ≤
      ‖(vacuumPlanarCompensatedEnvelope E J).value n γ z‖ := by
  intro J
  rw [vacuumPlanarCompensatedEnvelope_norm]
  cases k with
  | zero =>
    simp only [physicalT3NativeUVPlanarCompensatedWindowRaw]
    exact le_add_of_nonneg_left (norm_nonneg (E.value n γ z))
  | succ k' =>
    refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg (J.value n γ z)))
    rw [hEnv n γ z]
    simp only [physicalT3NativeUVPlanarCompensatedWindowRaw,
      physicalT3NativeUVPlanarOuterWindowRaw, coefficientRgZeroJetRaw]
    split_ifs
    · simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (nativeUVPlanarOuterWindow_norm_le Q P i y sites a c B hB hbound _ window k')
        (norm_nonneg _)) (norm_nonneg _)
    · simp

/-- Each compensated primitive child converges coefficientwise to the
member's corresponding outer kernel order. -/
theorem physicalT3_nativeUVPlanarCompensatedWindow_tendsto_of_outputBounds
    (k n : ℕ) (γ : Fin n → JetLeg) (z : Fin n → Pt) :
    Tendsto (fun window => physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window k n γ z)
      atTop (𝓝 ((physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound k).value
        n γ z)) := by
  cases k with
  | zero =>
    simp only [physicalT3NativeUVPlanarCompensatedWindowRaw,
      physicalT3NativeUVPlanarOuterKernelOrder, ite_true]
    exact tendsto_const_nhds
  | succ k' =>
    simpa only [physicalT3NativeUVPlanarCompensatedWindowRaw] using
      nativeUVPlanarOuterWindowRaw_tendsto Q P i y sites a c B hB hbound k' n γ z

end TiltedIsing.Impl.RG.Packet3

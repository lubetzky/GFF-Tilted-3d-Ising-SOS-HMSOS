-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarKernelOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm

/-! # Exhaust the planar outer patches on the pinned shifted-grid image rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

local instance nativeUVPlanarOuterImagesOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
  {s : {x : ℝ // 0 < x}} {b : ℝ}
  (P : VacuumPacketOneMember W support s b) (i : W.weights)
  (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)

/-- At positive primitive order, lift the literal finite patch mask to the
ordered row. The first leg is pinned when this row is periodized. -/
@[expose] noncomputable def physicalT3NativeUVPlanarOuterWindowRaw
    (window : Finset HexVertex) (k : ℕ) : Raw :=
  coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
    (fun S => physicalT3NativeUVPlanarOuterWindow Q (P.K i) P.packingSize (P.packing i)
      sites y S window (k+1)) (P.O i y).shell.p)

private theorem nativeUVPlanarOuterWindow_norm_le
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (S : Finset FieldOccurrence) (window : Finset HexVertex) (k : ℕ) :
    ‖physicalT3NativeUVPlanarOuterWindow Q (P.K i) P.packingSize (P.packing i)
        sites y S window (k+1)‖ ≤
      ‖vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y S‖ := by
  by_cases hS : S.Nonempty
  swap
  · simp [physicalT3NativeUVPlanarOuterWindow, hS]
  let f (t : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    ‖firstStepFamilySourceGlobalCoefficient Q P.packingSize (P.packing i) (P.K i) y
      (fun _ => 1) 1 sites t S‖
  have hF : Summable f :=
    ((firstStepFamilySourceEffectiveKernel_bound_of_marked Q P.packingSize
      (P.packing i) (P.K i) y (fun _ => 1) sites a c B hB hbound).2.2 S hS).1
  let v (t : Fin (k+1) → FirstTreeCanonicalInput) :=
    if ∀ j, firstTreePatchSupport (firstTreeCanonicalInputData P.packingSize (P.packing i) (t j)).2.2
        ⊆ window then
      movingFirstStepSignedGlobalCoefficient Q P.packingSize (P.packing i) (P.K i) y 1 sites ⟨k,t⟩ S
    else 0
  have hSign : ‖initialEndpoint_supportSign sites S‖ = 1 := by
    have hinj : Function.Injective (initialEndpoint_windowTuple sites
        (firstTreeSupportWindowSize sites S)
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
      (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
    obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
    unfold initialEndpoint_supportSign
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hV t : ‖v t‖ ≤ f ⟨k,t⟩ := by
    dsimp only [v]
    split_ifs
    · rw [nativeUV_outerSignedTerm_eq, norm_mul, hSign, one_mul]
    · exact norm_zero.trans_le (norm_nonneg _)
  have hFiber := hF.sigma_factor k
  have hAbs : Summable (fun t => ‖v t‖) :=
    hFiber.of_nonneg_of_le (fun _ => norm_nonneg _) hV
  change ‖if S.Nonempty then ∑' t, v t else 0‖ ≤ _
  rw [ite_eq_left hS]
  calc
    _ ≤ ∑' t, ‖v t‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' t, f ⟨k,t⟩ := hAbs.tsum_le_tsum hV hFiber
    _ ≤ ∑' t, f t :=
      hFiber.tsum_le_tsum_of_inj (fun t => (⟨k,t⟩ : FirstTreeInputTupleIndex FirstTreeCanonicalInput))
        (fun _ _ h => by simpa using h) (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hF
    _ = _ := by simp [vacuumPlanarOuterOrdinaryEnvelope, hS, f,
      Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

/-- At each positive primitive order the full patch window exhausts the
nonroot images of an ordered row with the original boundary characters.
The single planar envelope controls the image sum uniformly in the window. -/
theorem physicalT3_nativeUVPlanarOuterWindow_periodized_tendsto
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (Γ : AddSubgroup Pt) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (E : JetKernel (P.O i y).shell.p)
    (hEnv : ∀ n α x, ‖E.value n α x‖ =
      ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
        (vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y)
        (P.O i y).shell.p) n α x‖)
    (hFin : E.FiniteAt κ ρ (infraredScale (P.O i y).shell 0))
    (k n : ℕ) (α : Fin (n+2) → JetLeg) (τ : Fin (n+1) → AddChar Γ ℂ)
    (hτ : ∀ j γ, ‖τ j γ‖ = 1) (q : Fin (n+1) → Pt ⧸ Γ) :
    Tendsto (fun window => finiteVolumeRelativePeriodization Γ τ
      (fun x => physicalT3NativeUVPlanarOuterWindowRaw Q P i y sites window k (n+2) α (Fin.cons 0 x))
      q) atTop (𝓝 ((physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound
        (k+1)).periodizedRelativeRow Γ (n+1) α τ q)) := by
  let p := (P.O i y).shell.p
  let e := finiteVolumeRelativeImageEquiv Γ (Fin (n+1))
  let x (γ : Fin (n+1) → Γ) : Fin (n+2) → Pt := Fin.cons 0 (e (q,γ))
  let phase (γ : Fin (n+1) → Γ) := ∏ j, τ j (γ j)
  let K := physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound (k+1)
  have hs : 0 < infraredScale (P.O i y).shell 0 :=
    div_pos (P.O i y).shell.dStar.property (by positivity)
  have hMass := E.periodizedRelativeRow_summable Γ n α τ hτ q hκ hρ hs hFin
  change Tendsto (fun window => ∑' γ, phase γ *
    physicalT3NativeUVPlanarOuterWindowRaw Q P i y sites window k (n+2) α (x γ))
    atTop (𝓝 (∑' γ, phase γ * K.value (n+2) α (x γ)))
  apply tendsto_tsum_of_dominated_convergence hMass
  · intro γ
    apply tendsto_const_nhds.mul
    simp only [physicalT3NativeUVPlanarOuterWindowRaw, K, physicalT3NativeUVPlanarOuterKernelOrder,
      Nat.add_one_ne_zero, ite_false, coefficientRgZeroJetRaw]
    split_ifs
    · simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport]
      exact (tendsto_const_nhds.mul
        (physicalT3_nativeUVPlanarOuterWindow_tendsto_of_outputBounds Q (P.K i)
          P.packingSize (P.packing i) sites y a c B hB hbound _ (k+1))).mul tendsto_const_nhds
    · exact tendsto_const_nhds
  · refine Eventually.of_forall (fun window γ => ?_)
    rw [norm_mul, norm_mul, hEnv]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [physicalT3NativeUVPlanarOuterWindowRaw, coefficientRgZeroJetRaw]
    split_ifs
    · simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (nativeUVPlanarOuterWindow_norm_le Q P i y sites a c B hB hbound _ window k)
          (norm_nonneg _)) (norm_nonneg _)
    · simp

/-- The same member's absolute outer budget takes the patch limit through
the native shifted-grid readout and its retained-mode projection.
The positive primitive order and the original exterior normalization
are unchanged by passage to the quotient. -/
theorem physicalT3_nativeUVPlanarOuterWindow_projected_tendsto_of_outputBounds
    (a c : {x : ℝ // 0 < x}) (ε : ConditionalRGDegreeParameter)
    (κ : {x : ℝ // 0 < x}) (η ρ : ℝ)
    (hs : s.val ≤ 1) (hη : 0 < η) (hspace : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ) :
    let D := physicalNativeShellChart (movingNativeChart (P.O i y))
    let Γ := torusFirstStepModePeriodLattice T
    let τ (a : JetLeg) := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) a.1
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let row (window : Finset HexVertex) (z : FiniteVolumeJetIndex Γ) :=
      finiteVolumeRelativePeriodization Γ (fun j => τ (z.2.1 j.succ))
        (fun x => physicalT3NativeUVPlanarOuterWindowRaw Q P i y sites window k
          (z.1+2) z.2.1 (Fin.cons 0 x)) z.2.2
    let limit (z : FiniteVolumeJetIndex Γ) :=
      (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound
        (k+1)).periodizedRelativeRow Γ (z.1+1) z.2.1 (fun j => τ (z.2.1 j.succ)) z.2.2
    Tendsto (fun window => proj (physicalT3NativeUVReceivingRowPolynomial G D (row window)))
      atTop (𝓝 (proj (physicalT3NativeUVReceivingRowPolynomial G D limit))) := by
  intro D Γ τ proj row limit
  let O := P.O i y
  have hsO : infraredScale O.shell 0 = s.val := by
    have hdO : O.shell.dStar = s := (P.chart i y).1
    simp [infraredScale, hdO]
  obtain ⟨hE, _, hFin⟩ := vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_anchored Q (P.K i)
    P.packingSize (P.packing i) sites y a c (movingNativeScale O.shell.dStar) O.shell.p
    (physicalT2_nativeSeparated O) ε s κ η ρ hs hη hspace hc hρ.le hρε B hB hbound
  let E := (vacuumPlanarOuterOrdinaryInteraction Q (P.K i) P.packingSize (P.packing i) sites y a c
    (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) hE).toJetKernel
  have hFin' : E.FiniteAt κ.val ρ (infraredScale O.shell 0) := hsO.symm ▸ hFin
  have hPhase (a : JetLeg) (γ : Γ) : ‖τ a γ‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun x => by simp [torusFirstStepOrientationCharacter_norm]) a.1 γ
  have hRow (z : FiniteVolumeJetIndex Γ) : Tendsto (fun window => row window z) atTop (𝓝 (limit z)) :=
    physicalT3_nativeUVPlanarOuterWindow_periodized_tendsto Q P i y sites a c B hB hbound
      Γ κ.property.le hρ E
      (vacuumPlanarOuterOrdinaryInteraction_value_norm Q (P.K i) P.packingSize (P.packing i)
        sites y a c (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) hE)
      hFin' k z.1 z.2.1 _ (fun j => hPhase (z.2.1 j.succ)) z.2.2
  exact proj.toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (nativeUVReceivingRowPolynomial_tendsto G D hRow)

end TiltedIsing.Impl.RG.Packet3

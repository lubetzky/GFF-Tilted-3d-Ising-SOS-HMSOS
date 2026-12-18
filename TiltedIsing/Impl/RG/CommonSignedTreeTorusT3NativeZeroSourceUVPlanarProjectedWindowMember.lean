-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarWindowReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedCanonicalMember

/-! # Retained planar receiving polynomials on the original member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

local instance nativeUVPlanarProjectedWindowOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- On the supplied member, the signed periodized primitive-order patch
windows converge in the retained exterior algebra. The deterministic
residual is handled at its own order using the same projector. -/
theorem physicalT3_nativeUVPlanarProjectedWindow_tendsto_of_memberEnvelope
    [JetSamplingKernel]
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
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ)
    (jet : Algebra G.modes) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let A := vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    let I := jetKernelCanonicalIntegration (fun _ => g)
    let term := untrimmedRootTerms I 0
      (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound) 1
    let Γ := torusFirstStepModePeriodLattice T
    let phase := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D)
    let window (t : Finset HexVertex) (j : FiniteVolumeJetIndex Γ) :=
      let n := j.1
      let α := j.2.1
      let q := j.2.2
      ∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ h, phase (α h.succ).1 (u.1 h)) *
          physicalT3NativeUVPlanarTaggedRoot g (K t) k u.2 (n+2) α
            (@Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))
    let proj := ExteriorAlgebra.map (G.projection D 0)
    ∀ control : JetKernelTreeShellControl g κ r Ci Cg,
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    A.FiniteAt κ ρ r →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * (A.normAt κ ρ r).toReal / 2 < 1 →
    ∀ hMass : (∑' j, (term j).normAt κ ρ (infraredScale D.shell 0)) < ⊤,
    Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window t) - jet)) atTop
      (𝓝 (proj ((∑' j : {j // physicalT3NativeUVPrimitiveOrder I id j = k},
        G.read D κ ρ 0 (G.periodize D control.kappa_nonneg hρ 0 (term j.val)
          ((ENNReal.le_tsum j.val).trans_lt hMass))) - jet))) := by
  intro O D r g A K I term Γ phase window proj control hpoint hSpatial hScale hFin hUnary
    hReserve hSmall hMass
  let J := {j // physicalT3NativeUVPrimitiveOrder I id j = k}
  have hFibre : (∑' j : J, (term j.val).normAt κ ρ (infraredScale D.shell 0)) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt hMass
  have hRadius : infraredScale D.shell 0 = r/2 := by
    dsimp only [r]
    simp only [infraredScale, pow_zero, div_one]
    rfl
  have hRootMass : (∑' j, (term j).normAt κ ρ (r/2)) < ⊤ := by
    simpa only [hRadius] using hMass
  have hκ := control.kappa_nonneg
  apply physicalT3_nativeUVPlanarReceivingPolynomial_tendsto_of_kernelSeries G D hκ hρ
    (fun j : J => term j.val) window jet hFibre
  intro n α q
  exact physicalT3_nativeUVPlanarTaggedRootImages_tendsto_canonicalFiber_of_memberEnvelope
    Q P i y sites a c B hB hbound E hEnv hρ Γ n α (fun h => phase (α h.succ).1)
    (fun h => finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) (α h.succ).1)
    q k control hpoint hSpatial hScale hFin hUnary hReserve hSmall hRootMass

end TiltedIsing.Impl.RG.Packet3

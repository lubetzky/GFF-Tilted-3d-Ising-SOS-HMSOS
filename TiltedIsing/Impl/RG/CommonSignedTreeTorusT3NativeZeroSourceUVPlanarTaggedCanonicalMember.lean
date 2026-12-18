-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedCanonical

/-! # Canonical planar receiving limits on the original packet member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped Classical ENNReal Topology

local instance nativeUVPlanarCanonicalMemberOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The original compensated patch limit at a fixed primitive order is
the signed periodization of that fibre of the canonical corrected
planar input. The homogeneous canonical shell budget justifies
exchanging the two signed sums at the same spatial and degree weights. -/
theorem physicalT3_nativeUVPlanarTaggedRootImages_tendsto_canonicalFiber_of_memberEnvelope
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
    let I := jetKernelCanonicalIntegration (fun _ => g)
    let term := untrimmedRootTerms I 0
      (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound) 1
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
    (∑' j, (term j).normAt κ ρ (r/2)) < ⊤ →
    Tendsto (fun window => row (K window)) atTop
      (𝓝 (∑' j : {j // physicalT3NativeUVPrimitiveOrder I id j = k},
        (term j.val).periodizedRelativeRow Γ (n+1) α τ q)) := by
  intro O r g A K V I term row control hpoint hSpatial hScale hFin hUnary hReserve hSmall hMass
  have hLimit := physicalT3_nativeUVPlanarTaggedRootImages_tendsto_of_memberEnvelope
    Q P i y sites a c B hB hbound E hEnv hρ Γ n α τ hτ q k
    control hpoint hSpatial hScale hFin hUnary hReserve hSmall
  change Tendsto (fun window => row (K window)) atTop (𝓝 (row V)) at hLimit
  rw [← physicalT3_nativeUVPlanarTaggedImages_eq_canonicalFiber_of_rootNorm
    g (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound)
    control.kappa_nonneg hρ (half_pos control.scale_pos) k n Γ α τ hτ q hMass]
  exact hLimit

end TiltedIsing.Impl.RG.Packet3

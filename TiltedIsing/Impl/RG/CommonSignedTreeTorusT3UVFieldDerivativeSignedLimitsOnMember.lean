-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldDerivativeSignedLimits
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetUniform
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses

/-! # Signed UV field limits with the inverse cap chosen before the member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

local instance uvFieldDerivativeUniformLimitsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Cutoff-zero field limits for the comparison, on the same
member that carries the outer field bounds. Choose the inverse cap
and the grid divisor cap before the member, then exhaust both windows
on a filter independent of the torus and the twist.
On the selected native grid the deterministic quadratic enters only
at primitive order zero.

The finite-sector bound is a separate clause of
`PhysicalT3NativeUVReceivingWindows`. The field represented here is
the positively graded part of the shell-zero signed Gaussian log.
See the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] for the signed representation
and the comparison of the two underlying tree expansions. -/
theorem physicalT3_uvFieldWindow_derivativeSignedLimits_on_member
    [JetSamplingKernel] (ε : ConditionalRGDegreeParameter)
    (support pressure H : ℝ) (hsupport : 0 < support) (hpressure : 0 < pressure) (hH : 0 < H) :
    ∃ cap > (0 : ℝ), ∀ {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (hsCap : s.val ≤ cap) (hb : b ≤ 1) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x})
    (hw : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤)
    (κ : {x : ℝ // 0 < x}) {ρ η Ci Cg Cp d : ℝ}
    (hs : s.val ≤ 1) (hη : 0 < η) (hSpace : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hd : 0 ≤ d)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ ENNReal.ofReal d)
    {T : RGTorusShape} (hT : T ∈ F.tori) (hShape : rgTorusShapeNorm T ≤ H)
    (hSize : 2 * H < (T.scale : ℝ)) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    (hf : frame.family = P.fast i)
    (hy : (hf ▸ frame.member : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) = y),
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let r := infraredScale O.shell 0
    let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
    let input := PhysicalT2BulkHistory.input (movingNativeChart O) V 0
    let radius := infraredScale D.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    let Γ := torusFirstStepModePeriodLattice T
    let phase := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D)
    let window (k : ℕ) (t : Finset HexVertex) (j : FiniteVolumeJetIndex Γ) :=
      let n := j.1
      let α := j.2.1
      let q := j.2.2
      ∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ h, phase (α h.succ).1 (u.1 h)) *
          physicalT3NativeUVPlanarTaggedRoot g (K t) k u.2 (n+2) α
            (@Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let jet (k : ℕ) := if k = 0 then
      bilinearForm G.modes (Matrix.diagonal
        (physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y))) else 0
    JetKernelTreeShellControl g κ.val r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ.val r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    ∀ x : ℝ, 0 ≤ x →
    16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹ * d +
      (6 * ρ ^ 2 + ρ ^ 4) * ‖y.val‖ ≤ x →
    (Ci / Cg) * x ≤ 1 →
    (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    ∀ h₀ : input.FiniteAt κ.val ρ radius,
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let Qsite := (ℤ × ℤ) ⧸ Γ
    let ix : Fin (Fintype.card (JetLeg × Qsite)) ≃ JetLeg × Qsite := (Fintype.equivFin _).symm
    let l : Filter (ℕ × Finset HexVertex) := atTop ×ˢ atTop
    ∃ (rNative : ℝ) (plane : ℕ → Algebra G.modes)
      (row : ℕ → FiniteVolumeJetIndex Γ → ℂ),
      let sw (t : ℕ × Finset HexVertex) k j :=
        physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) rNative
          (uvNativeFieldEndpointWindow T t.1) k j - (window k t.2 j - (if k = 0 then window 0 ∅ else 0) j)
      rNative ≠ 0 ∧
      HasSum (fun k => proj (plane k))
        (proj (G.read D κ.val ρ 0 (G.periodize D κ.property.le hρ 0 input h₀) - jet 0)) ∧
      (∀ k j, Tendsto (fun t => sw t k j) l (𝓝 (row k j))) ∧
      (∀ k n (α : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun h => (α h).1) →
        ∀ q, row k ⟨n,α,q⟩ = 0) ∧
      (∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (sw t k))) l
        (𝓝 (proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O (P.cut i) rNative G.sites X 0 k -
          physicalTorusUVSiteLogOrder F β ξ hT G frame O (P.cut i) rNative G.sites X 0 k • 1 - plane k)))) := by
  obtain ⟨capInv, hcapInv, hInv⟩ :=
    vacuumPlanar_memberInverseReserves_of_supportBound support pressure hsupport hpressure
  obtain ⟨cap, κInv, ρInv, δInv, CiInv, CgInv, CpInv, Cn, Gn, Cp', hcap, hcapLe,
    hκInv, _, _, _, _, hCpInv, _, _, hCp', hCaps, hShell⟩ :=
    vacuumPlanar_memberScaleCaps_of_supportBound ε support hsupport capInv hcapInv
  obtain ⟨capJet, hcapJet, hJet⟩ :=
    physicalT3_nativeUVJetGridError_uniform_on_member support H hsupport hH
  refine ⟨min cap capJet, lt_min hcap hcapJet, ?_⟩
  intro Ξ _ F β hβ ξ hξ Q W s b P hsCap hb i y sites a c hw κ ρ η Ci Cg Cp d
    hs hη hSpace hc hρ hρε hd hbound T hT hShape hSize G frame hf hy
  have hsInv : s.val ≤ cap := hsCap.trans (min_le_left _ _)
  obtain ⟨_, _, hJetOn⟩ := hJet W s b P (hsCap.trans (min_le_right _ _))
  have hSetup : sourceFastSetup frame.family frame.member = sourceFastSetup (P.fast i) y := by
    cases frame with
    | mk family member n order J q scale hScale =>
      change family = P.fast i at hf
      subst family
      change member = y at hy
      subst member
      rfl
  have hFactor := (hJetOn i y hShape hSize G frame hSetup).1
  have hden (j : Fin G.modes) : physicalTorusUVJetFactor G frame (P.O i y) 0 j ≠ 0 := by
    intro hz
    have h := hFactor j
    rw [hz] at h
    norm_num at h
  let O := P.O i y
  have hChart : (P.fast i).source.chart = kasteleynFamilyChart i.val := rfl
  have hSup : firstStepFamilyMovingSupportConstant (P.fast i).source = support := P.support_eq i
  have hScale : (P.fast i).s₀ = s := rfl
  have hSize : firstStepFamilyMovingSupportConstant (P.fast i).source *
      (P.fast i).s₀.val ≤ P.d := by
    rw [hSup, hScale, P.d_eq]
  have hShellAt := hShell i.val (P.fast i) hChart hSup.le
    (by rwa [hScale]) y O (P.chart i y)
  have hInverse := hInv P.C s (hsInv.trans hcapLe) i.val (P.fast i) y O (P.K i) P.d
    hChart hSup.le hSize (P.inside i) hScale (P.chart i y) (P.covariance_eq i y)
    ε κInv ρInv δInv CiInv CgInv CpInv Cn Gn Cp' hκInv.le hCpInv.le hCp'.le
    (hCaps s.val b s.property hsInv hb) hShellAt
  intro O D r V input radius g K Γ phase window proj jet control hLine x hx hBudget hSmall hReserve h₀
  exact physicalT3_uvFieldWindow_derivativeSignedLimits_of_memberBounds_and_inverseReserves
    Q P i y sites a c ε hw κ hs hη hSpace hc hρ hρε hd hbound hT G frame hf hy hden
    control hLine x hx hBudget hSmall hReserve hInverse h₀

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetSignedWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualProjectionReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualRootReserves

/-! # Signed cutoff-zero field windows on the supplied native member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

local instance uvFieldDerivativeInverseLimitsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The signed cutoff-zero windows on the supplied member have their
coordinatewise and projected limits under the selected shell and finite
section inverse reserves. The pure compensator is derived from its
original tagged rows and subtracted only at connected order zero. -/
theorem physicalT3_uvFieldWindow_derivativeSignedLimits_of_memberBounds_and_inverseReserves
    [JetSamplingKernel]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (ε : ConditionalRGDegreeParameter)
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
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    (hf : frame.family = P.fast i)
    (hy : (hf ▸ frame.member : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) = y)
    (hden : ∀ j, physicalTorusUVJetFactor G frame (P.O i y) 0 j ≠ 0) :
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
    ∀ {M : ℝ}, VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) O M →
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

  intro O D r V input radius g K Γ phase window proj jet control hLine x hx
    hBudget hSmall hReserve M hM h₀ X Qsite ix l
  have hSetup : sourceFastSetup frame.family frame.member = sourceFastSetup (P.fast i) y := by
    cases frame with
    | mk family member n order J q scale hScale =>
      change family = P.fast i at hf
      subst family
      change member = y at hy
      subst member
      rfl
  have hO : S2PhysicalChart frame.family frame.member O := by
    cases frame with
    | mk family member n order J q scale hScale =>
      change family = P.fast i at hf
      subst family
      change member = y at hy
      subst member
      exact P.chart i y
  have hdO : O.shell.dStar = s := (P.chart i y).1
  have hScale : r = s.val := by
    simp only [r, infraredScale, pow_zero, div_one, hdO]
  have hSpatial : κ.val * Real.sqrt r ≤ a.val := by
    rw [hScale]
    linarith only [hSpace, hη, mul_nonneg κ.property.le (Real.sqrt_nonneg s.val)]
  have hReserve' : 1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 := by
    rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, ← one_div] at hReserve
  have hRootLower : (15 / 11 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hRootInv : 1 / Real.sqrt 2 ≤ (11 / 15 : ℝ) :=
    (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by linarith)
  have hUnary : 1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 := by
    linarith only [hReserve', hRootInv]
  have hCost : 0 ≤ 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹ * d := by
    positivity
  have hJbudget : (6 * ρ ^ 2 + ρ ^ 4) * ‖y.val‖ ≤ x := by
    linarith only [hCost, hBudget]
  obtain ⟨hMass,hHist⟩ := physicalT3_uvPlanarResidual_rootReserves_of_shellControl
    O y.val a c hρ hx hJbudget hSmall control hLine hSpatial (hScale.trans_le hs)
    hUnary hReserve'
  obtain ⟨plane, row, hSum, hProject, hPoint, hBal, hAtZero⟩ :=
    physicalT3_uvPlanarFieldCoordinateLimits_of_memberBounds
      Q P i y sites a c ε hw κ hs hη hSpace hc hρ hρε hd hbound G
      control hLine x hx hBudget hSmall hReserve h₀
  let Jlocal := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
  have hNorm : ∀ n α x, ‖K ∅ 0 n α x‖ ≤ ‖Jlocal.value n α x‖ := fun _ _ _ => le_rfl
  let m (L : Finset Pt) := Fintype.card (JetLeg × L)
  let ixLocal (L : Finset Pt) : Fin (m L) ≃ JetLeg × L := (Fintype.equivFin _).symm
  have hRead : proj (physicalT3NativeUVReceivingRowPolynomial G D (window 0 ∅)) = proj (jet 0) := by
    have h := physicalT3_uvPlanarResidual_projectedReadout_of_memberReserves
      Q P i y sites ∅ G frame hO hSetup hM m ixLocal Jlocal.value κ.property.le hρ
      (half_pos control.scale_pos) hNorm hMass
      (fun n d α z π => hHist n d (α ∘ π) (z ∘ π))
      (fun α ha q => (hAtZero ∅ ⟨0,α,q⟩).trans (hBal 0 0 α ha q))
    simpa only [jet, ite_true] using h
  have hRadius : radius ≠ 0 :=
    (div_pos D.shell.dStar.property (by positivity : 0 < (2 : ℝ)^0)).ne'
  have hZero : window 0 ∅ = row 0 := funext (hAtZero ∅)
  have hResidual : proj (physicalT3NativeUVReceivingRowPolynomial G D (row 0)) = proj (jet 0) := by
    rw [← hZero]
    exact hRead
  have hPlane (k : ℕ) : Tendsto (fun t => proj
      (physicalT3NativeUVReceivingRowPolynomial G D (window k t) - if k = 0 then jet 0 else 0))
      atTop (𝓝 (proj (plane k))) := by
    cases k with
    | zero => simpa only [jet, ite_true] using hProject 0
    | succ k => simpa only [jet, Nat.succ_ne_zero, ite_false] using hProject (k+1)
  have hJoined := physicalT3_uvFieldWindow_signedLimits_of_derivativeNative_and_planarWindows
    P i y atTop F β hβ ξ hξ hT G frame hf hy ix hden radius hRadius plane
    (G.read D κ.val ρ 0 (G.periodize D κ.property.le hρ 0 input h₀) - jet 0) (jet 0)
    (fun t k => window k t) row hSum hPoint hBal hPlane hResidual
  obtain ⟨hSum', hPoint', hBal', hRead'⟩ := hJoined
  let signed (k : ℕ) (j : FiniteVolumeJetIndex Γ) :=
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) radius Finset.univ k j -
      (row k j - (if k = 0 then row 0 else 0) j)
  refine ⟨radius, plane, signed, hRadius, hSum', ?_, hBal', ?_⟩
  · intro k j
    rw [hZero]
    exact hPoint' k j
  · intro k
    rw [hZero]
    exact hRead' k

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import TiltedIsing.Impl.RG.CriticalFlowPeriodizedSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import Mathlib.Tactic

/-! # Read the signed planar cutoff correction by primitive connected order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

local instance nativeUVPlanarReadoutFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local instance nativeUVPlanarReadoutUniform (n : ℕ) : IsUniformAddGroup (Algebra n) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

/-- On the original member, the primitive orders sum coefficientwise to
the exact compensated outer input. The fixed local compensation occurs
at order zero, and the reflected positions and Fermi phase are those of
the original zero-jet lift. -/
theorem physicalT3_nativeUVCompensatedOuter_hasSum_of_outputBounds
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hMarked : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B) :
    let O := P.O i y
    let bare (k : ℕ) := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => physicalT3NativeUVPlanarOuterCoefficient Q (P.K i) P.packingSize (P.packing i)
        sites y S k) O.shell.p)
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
    let V := physicalT2OuterInput Q P i y sites a c hMarked
    ∀ n α x, HasSum (fun k => bare k n α x + if k = 0 then J.value n α x else 0)
      (V.value n α x) := by
  intro O bare J V n α x
  let base := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
    (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y) O.shell.p)
  have hBare : HasSum (fun k => bare k n α x) (base n α x) := by
    let labels := fun j => (α j).1
    let v := initialEndpoint_originalTuple labels (fun j => -x j)
    by_cases h : 2 ≤ n ∧ ∀ j, (α j).2 = JetMultiIndex.zero
    · have hSum := physicalT3_nativeUVPlanarOuterCoefficient_hasSum_of_outputBounds Q (P.K i)
        P.packingSize (P.packing i) sites y a c B hB hbound (Finset.univ.image v)
      simpa only [bare, base, coefficientRgZeroJetRaw, ite_eq_left h,
        coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, v, labels]
        using (hSum.mul_left (initialEndpoint_orderingSign v)).mul_right
          (infraredFermiPhase O.shell.p labels x)
    · simp [bare, base, coefficientRgZeroJetRaw, h]
  change HasSum _ (base n α x + J.value n α x)
  exact hBare.add (hasSum_ite_eq 0 (J.value n α x))

/-- Sum the planar kernels by their supplied order on the original retained
grid. The linear readout preserves the sign, leg characters and ordered
factorial of every term. -/
theorem physicalT3_nativeUVPlanarProjected_hasSum_of_kernelSeries
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {I : Type*} (K : I → JetKernel D.shell.p)
    (mask : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hK : (∑' i, (K i).normAt κ ρ (infraredScale D.shell 0)) < ⊤) :
    let s := infraredScale D.shell 0
    let proj := ExteriorAlgebra.map mask
    let read := G.read D κ ρ 0
    let hfin (i : I) : (K i).FiniteAt κ ρ s := (ENNReal.le_tsum i).trans_lt hK
    let hsum : (JetKernel.tsum K).FiniteAt κ ρ s :=
      (JetKernel.tsum_normAt_le K κ ρ s).trans_lt hK
    HasSum (fun i => proj (read (G.periodize D hκ hρ 0 (K i) (hfin i))))
      (proj (read (G.periodize D hκ hρ 0 (JetKernel.tsum K) hsum))) := by
  intro s proj read hfin hsum
  let Γ := torusFirstStepModePeriodLattice T
  let τ := G.flavorTwist D
  let phase := finiteVolumeBBFGridRowPhase Γ τ
  have hphase a x : ‖phase a x‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun x => by simp [torusFirstStepOrientationCharacter_norm]) a x
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let P (i : I) := G.periodize D hκ hρ 0 (K i) (hfin i)
  have hPeriod : HasSum P (G.periodize D hκ hρ 0 (JetKernel.tsum K) hsum) := by
    obtain ⟨hP, hsumP⟩ := JetKernel.periodizedChart_tsum K Γ
      (fun _ a j => phase (a j.succ).1) (fun _ a j x => hphase (a j.succ).1 x)
      κ ρ s hκ hρ hs hK
    rw [show G.periodize D hκ hρ 0 (JetKernel.tsum K) hsum = ∑' i, P i from hsumP]
    exact hP.hasSum
  let obs (U : Finset (Fin (2 * G.modes))) :=
    finiteVolumeJetChartCoefficientCLM Γ κ ρ s D.shell.p
      (M := Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
      (fun a => finiteVolumeBBFGridField Γ G.grid a.1 a.2)
      (fun n => (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ) / ((n + 2).factorial : ℂ))
      mask U
  have hobs U (u : FiniteVolumeJetChart Γ) :
      obs U u = (monomialBasis G.modes).coord U (proj (read u)) :=
    finiteVolumeJetChartCoefficientCLM_apply ..
  have hCoord U : HasSum (fun i => (monomialBasis G.modes).coord U (proj (read (P i))))
      ((monomialBasis G.modes).coord U (proj (read (G.periodize D hκ hρ 0 (JetKernel.tsum K) hsum)))) := by
    simp only [← hobs]
    exact hPeriod.map (obs U) (obs U).continuous
  have hAbs := firstSourceExternal_norm_summable_of_coordinates _
    (fun U => (hCoord U).summable.norm)
  have hSum : (∑' i, proj (read (P i))) =
      proj (read (G.periodize D hκ hρ 0 (JetKernel.tsum K) hsum)) := by
    apply (monomialBasis G.modes).ext_elem
    intro U
    exact (((monomialBasis G.modes).coord U).toContinuousLinearMap.map_tsum
      hAbs.of_norm).trans (hCoord U).tsum_eq
  rw [← hSum]
  exact hAbs.of_norm.hasSum

private theorem nativeUVPlanarReadout_periodize_congr
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {K K' : JetKernel D.shell.p} (h : K = K')
    (hK : K.FiniteAt κ ρ (infraredScale D.shell 0))
    (hK' : K'.FiniteAt κ ρ (infraredScale D.shell 0)) :
    G.periodize D hκ hρ 0 K hK = G.periodize D hκ hρ 0 K' hK' := by
  subst K'
  rfl

/-- A cutoff correction preserves the sum of the primitive orders of
its children. A carry or a self-contraction retains its child's order.
Every branching root adds the orders of its original labelled children. -/
@[expose] def physicalT3NativeUVPrimitiveOrder {p : Fin 2 → ℝ × ℝ} {I : Type*}
    (G : JetKernelIntegration p) (order : I → ℕ) :
    I ⊕ JetKernelTreeContractedRootIndex G 0 I → ℕ
  | .inl i => order i
  | .inr (.inl (_, i)) => order i
  | .inr (.inr t) => ∑ j, order (t.2.2 j)

/-- Independently supplied outer planar kernels can be contracted before
regrouping by primitive connected order. The projected series sums to the
actual corrected input. The explicit projected residual series is subtracted
in the original order convention, including any deterministic contribution. -/
theorem physicalT3_nativeUVPlanarProjected_hasSum_of_outerOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {I : Type*} (K : I → JetKernel O.shell.p)
    (order : I → ℕ) (setup : PhysicalDispersionSetup)
    {κ ρ c₁ cΓ x : ℝ}
    (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) c₁ cΓ)
    (hρ : 0 < ρ) (hreserve : (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hx : 0 ≤ x) (hK : (∑' i, (K i).normAt κ ρ (infraredScale O.shell 0)) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let g := jetKernelCanonicalIntegration (fun _ => sourceRGShellPairing O (movingNativeCorrectionSymbol O))
    let term := untrimmedRootTerms g 0 K 1
    let tag := physicalT3NativeUVPrimitiveOrder g order
    let V := physicalNativeUVBulkKernel O (JetKernel.tsum K)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let read := G.read D κ ρ 0
    let planeJet := bilinearForm G.modes (Matrix.diagonal
      (physicalT3NativePlanarUVResidualDiagonal G O setup))
    ∃ hMass : (∑' i, (term i).normAt κ ρ s) < ⊤,
    ∀ (h₀ : (PhysicalT2BulkHistory.input A V 0).FiniteAt κ ρ s)
      (jetOrder : ℕ → Algebra G.modes), HasSum (fun k => proj (jetOrder k)) (proj planeJet) →
    let plane (k : ℕ) :=
      (∑' i : {i // tag i = k}, read (G.periodize D P.kappa_nonneg hρ 0 (term i.val)
        ((ENNReal.le_tsum i.val).trans_lt hMass))) - jetOrder k
    HasSum (fun k => proj (plane k)) (proj (read (G.periodize D P.kappa_nonneg hρ 0
      (PhysicalT2BulkHistory.input A V 0) h₀) - planeJet)) := by
  intro A D s g term tag V proj read planeJet
  obtain ⟨hMass, hSum⟩ := untrimmedRootTerms_of_shellControl
    (fun _ => sourceRGShellPairing O (movingNativeCorrectionSymbol O)) 0 P hρ 1 (by norm_num)
    (by simpa using hreserve) K x hx hK hsmall
  have hs : s = infraredScale O.shell 0 / 2 := by
    simp only [s, infraredScale, pow_zero, div_one]
    rfl
  have hMass' : (∑' i, (term i).normAt κ ρ s) < ⊤ := hs ▸ hMass.trans_lt ENNReal.ofReal_lt_top
  have hInput : PhysicalT2BulkHistory.input A V 0 = JetKernel.tsum term := by
    calc
      _ = V := physicalT2_firstInput A V (jetFlowLocalEncode (V.localReadout s))
      _ = JetKernel.tsum term := by
        change physicalNativeUVBulkKernel O (JetKernel.tsum K) = JetKernel.tsum term
        rw [hSum, physicalNativeUVBulkKernel]
        apply JetKernel.ext_value
        funext n a y
        simp [JetKernel.normalize]
  refine ⟨hMass', ?_⟩
  intro h₀ jetOrder hJet plane
  have hRead := physicalT3_nativeUVPlanarProjected_hasSum_of_kernelSeries G D term
    LinearMap.id P.kappa_nonneg hρ hMass'
  simp only [ExteriorAlgebra.map_id, AlgHom.id_apply] at hRead
  have hGrouped := hRead.tsum_fiberwise tag
  let evaluate := proj.toLinearMap.toContinuousLinearMap
  have h₁ : (JetKernel.tsum term).FiniteAt κ ρ s :=
    (JetKernel.tsum_normAt_le term κ ρ s).trans_lt hMass'
  have hChart := nativeUVPlanarReadout_periodize_congr G D P.kappa_nonneg hρ hInput h₀ h₁
  rw [hChart, map_sub]
  exact ((hGrouped.map evaluate evaluate.continuous).sub hJet).congr_fun
    (fun k => map_sub proj _ _)

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetPinnedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPinnedExhaustion
import all TiltedIsing.Impl.RG.CoefficientRgReferenceProjectedPolynomial

/-! # Native derivative receiving windows on finite endpoint sets -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix FirstSourceGaussianBanach Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
/-- Original labelled UV endpoint with the source set empty. -/
abbrev UVNativeFieldEndpoint (T : RGTorusShape) :=
  TorusFirstTreesInput T (Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    (∅ : Finset CoefficientRgEdge))

/-- Restrict the original labelled native tuple to the finite endpoint
window. Preserve the signed contraction and derivative-labelled receivers
of each retained history. -/
@[expose] noncomputable def physicalT3UVNativeJetHistoryVertexWindow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (cut : TorusFirstStepCutoff) (r : ℝ) (k d : ℕ)
    (U : Finset (TorusFirstTreesInput T
      ((∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) : ℂ :=
    let τ := G.flavorTwist O
    let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
    let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let B := B₀ * M
    let W := W₀ * M
    let C := B * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * W.transpose
    let J := uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix
    let lift := physicalTorusUVSiteLift cut G.twist r G.sites
    let rB := r / Real.sqrt cut.cutoff.d.val
    let rW := r * Real.sqrt cut.cutoff.d.val
    let edges := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let history := {h : PhysicalTorusOuterHistory edges (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
    letI : Fintype history := by unfold history PhysicalTorusOuterHistory; infer_instance
    let covariance := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    ∑ h : history, if ∀ v, h.val.1 v ∈ U then
      if e : d = physicalT3OuterEmittedDegree h.val then
        let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
        let p := physicalT3OuterEmittingLabel h.val
        b * ∏ i, uvFieldNativeSection_outerReceive G ix C J rB rW G.sites
          (lift (physicalTorusOuterWordVector (p i))) (α (Fin.cast e.symm i), x (Fin.cast e.symm i))
      else 0
    else 0

/-- On the complete endpoint set the restricted history fibre agrees
with the original signed fibre before the exterior readout. -/
theorem physicalT3_uvNativeJetHistoryVertexWindow_univ
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (cut : TorusFirstStepCutoff) (r : ℝ) (k d : ℕ)
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d Finset.univ α x =
      physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix cut r k d α x := by
  simp only [physicalT3UVNativeJetHistoryVertexWindow, physicalT3UVNativeJetHistoryFibre,
    Finset.mem_univ, implies_true, ite_true]

/-- Apply the signed permutation average and chart gauge at exterior root
zero. The native connected log starts at positive order. -/
@[expose] noncomputable def physicalT3UVPinnedNativeJetVertexWindow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (U : Finset (UVNativeFieldEndpoint T)) :
    ℕ → FiniteVolumeJetIndex Γ[T] → ℂ
  | 0 => 0
  | k+1 =>
    let D := physicalNativeShellChart (movingNativeChart O)
    physicalT3UVPinSiteCoefficient G D fun j =>
      let x : Fin (j.1+2) → Q[T] := Fin.cons 0 j.2.2
      physicalT3UVFieldAlternatingImageFibre
        (fun z => physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k (j.1+2) U
          (fun i => (z i).1) (fun i => (z i).2))
        (fun i => (j.2.1 i, x i))

/-- The finite native endpoint exhaustion is eventually exact, so it
can be combined with a planar exhaustion without a uniform cutoff in
exterior degree. -/
theorem physicalT3_uvPinnedNativeJetVertexWindow_eventuallyEq
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ) :
    (fun U => physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U)
      =ᶠ[(atTop : Filter (Finset (UVNativeFieldEndpoint T)))]
    fun _ => physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r Finset.univ := by
  filter_upwards [eventually_ge_atTop (Finset.univ : Finset (UVNativeFieldEndpoint T))] with U hU
  rw [Finset.univ_subset_iff.mp hU]

/-- The native endpoint exhaustion reproduces the scalar-subtracted
field order on the supplied frame after the native projection. -/
theorem physicalT3_uvPinnedNativeJetVertexWindow_projectedLimit_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ j, physicalTorusUVJetFactor G frame (P.O i y) 0 j ≠ 0) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    Tendsto (fun U => proj (physicalT3NativeUVReceivingRowPolynomial G D
      (physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) r U k))) atTop
      (𝓝 (proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 k -
        physicalTorusUVSiteLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 k • 1))) := by
  intro O D proj X
  let native := physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) r
  let eval (a : ℕ → FiniteVolumeJetIndex Γ[T] → ℂ) :=
    proj (physicalT3NativeUVReceivingRowPolynomial G D (a k))
  have he := (physicalT3_uvPinnedNativeJetVertexWindow_eventuallyEq F β ξ hT G frame O ix
    (P.cut i) r).fun_comp eval
  change Tendsto (fun U => eval (native U)) atTop _
  apply Tendsto.congr' he.symm
  have hRead : eval (native Finset.univ) =
    proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 k -
      physicalTorusUVSiteLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 k • 1) := by
    cases k with
    | zero =>
      obtain ⟨hField, hVac⟩ := physicalT3_uvNativeFieldOrder_zero F β ξ hT G frame O (P.cut i) r
      simp only [eval, X, hField, hVac, zero_smul, sub_zero]
      congr 1
      simp [native, physicalT3UVPinnedNativeJetVertexWindow,
        physicalT3NativeUVReceivingRowPolynomial, finiteVolumeJetRowPolynomial, finiteVolumeJetRowSymbol]
    | succ k =>
      let P₀ := G.projection D 0
      have hPP : P₀.comp P₀ = P₀ :=
        finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)
      have hId (V : Algebra G.modes) : proj (proj V) = proj V := by
        change ExteriorAlgebra.map P₀ (ExteriorAlgebra.map P₀ V) = _
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hPP]
      have h := physicalT3_uvNativeFieldOrder_eq_pinnedDerivativeHistoryFibres_on_member
        P i y F β hβ ξ hξ hT G frame hf hy ix hden r hr k
      simp only at h
      have hExact : eval (native Finset.univ) =
          physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 (k+1) -
            physicalTorusUVSiteLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 (k+1) • 1 := by
        simp only [eval, native, physicalT3UVPinnedNativeJetVertexWindow,
          physicalT3_uvNativeJetHistoryVertexWindow_univ]
        exact h
      exact (hId (physicalT3NativeUVReceivingRowPolynomial G D
        (native Finset.univ (k+1)))).symm.trans (congrArg (fun v => proj v) hExact)
  rw [← hRead]
  exact tendsto_const_nhds

/-- Balance of the complete native derivative window holds before projection
by charge conservation inside each of its original histories. -/
theorem physicalT3_uvPinnedNativeJetVertexWindow_univ_eq_zero_of_unbalanced
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ j, physicalTorusUVJetFactor G frame (P.O i y) 0 j ≠ 0) (r : ℝ) (k n : ℕ)
    (α : Fin (n+2) → JetLeg) (ha : ¬ InfraredBalancedLabels (fun j => (α j).1))
    (x : Fin (n+1) → Q[T]) :
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame (P.O i y) ix (P.cut i) r
      Finset.univ k ⟨n,α,x⟩ = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    let O := P.O i y
    have hSetup : sourceFastSetup frame.family frame.member = sourceFastSetup (P.fast i) y := by
      cases frame with
      | mk family member n order J q scale hScale =>
        change family = P.fast i at hf
        subst family
        change member = y at hy
        subst member
        rfl
    have hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member) := by
      rw [hSetup]
      exact (P.chart i y).2.1
    have hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
        (sourceFastSetup frame.family frame.member) := by
      rw [hSetup]
      exact physicalTorusUVOuterCutoff_eq_of_physicalChart (P.fast i) y O (P.chart i y)
    simp only [physicalT3UVPinnedNativeJetVertexWindow, physicalT3UVPinSiteCoefficient,
      physicalT3UVFieldAlternatingImageFibre, physicalT3_uvNativeJetHistoryVertexWindow_univ]
    have hsum : (∑ σ : Equiv.Perm (Fin (n+2)), (Equiv.Perm.sign σ : ℂ) *
        physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix (P.cut i) r k (n+2)
          (fun i => α (σ i)) (fun i => (Fin.cons 0 x : Fin (n+2) → Q[T]) (σ i))) = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      have hα : ¬ InfraredBalancedLabels ((fun j => (α j).1) ∘ σ) :=
        fun h => ha ((referenceBalancedLabels_comp_perm _ σ).mp h)
      have hTerm : physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix (P.cut i) r k (n+2)
          (fun i => α (σ i)) (fun i => (Fin.cons 0 x : Fin (n+2) → Q[T]) (σ i)) = 0 :=
        physicalT3_uvNativeJetHistoryFibre_eq_zero_of_unbalanced F β ξ hT G frame O
          hp hχ ix hden (P.cut i) r k (n+2) (α ∘ σ) _ hα
      rw [hTerm, mul_zero]
    simp only [O, Function.comp_apply] at hsum ⊢
    rw [hsum, mul_zero, mul_zero, zero_div]

end TiltedIsing.Impl.RG.Packet3

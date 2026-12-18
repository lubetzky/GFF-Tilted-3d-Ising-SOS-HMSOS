-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPinnedFieldReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetFibreCharge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingAlternation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingAlternation
import all TiltedIsing.Impl.RG.CoefficientRgReferenceProjectedPolynomial

/-! # Projection and first-leg pinning of derivative-labelled native rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The shell-zero native retained modes lie on the outer plateau.
The native field projection absorbs the outer projection on the actual
shifted grid. -/
theorem physicalT3_uvNativeProjection_comp_outer
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart (movingNativeChart O)
    (G.projection D 0).comp (G.projection O 0) = G.projection D 0 := by
  intro D
  apply finiteVolumeActiveModeProjection_comp
  intro i hi
  let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (G.grid i)
  have hD : adaptedInfraredCutoff D 0 q ≠ 0 := by
    change i ∈ Finset.univ.filter (fun j : Fin G.modes =>
      adaptedInfraredCutoff D 0 (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) (G.grid j)) ≠ 0) at hi
    exact (Finset.mem_filter.mp hi).2
  have hO : adaptedInfraredCutoff O 0 q = 1 :=
    movingNativeChart_outer_plateau O 0 q hD
  simp only [coefficientRgRetainedCutoffModes, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  change adaptedInfraredCutoff O 0 q ≠ 0
  rw [hO]
  exact one_ne_zero

/-- After common translation has been established for the signed derivative
history fibre, pin its first leg and apply the native
polynomial readout. This uses the full chart, with the chart factorial
and lift gauge accounted for by the pinned coefficient conversion. -/
theorem physicalT3_uvNativeFieldOrder_eq_pinnedDerivativeHistoryFibres_of_translation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let c (n : ℕ) (α : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[T]) :=
      physicalT3UVFieldAlternatingImageFibre
        (fun v => physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix cut r k (n+2)
          (fun i => (v i).1) (fun i => (v i).2)) (fun i => (α i, x i))
    let pin (j : FiniteVolumeJetIndex Γ[T]) := c j.1 j.2.1 (Fin.cons 0 j.2.2)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    (∀ n α x (t : Q[T]), c n α (fun j => x j + t) = c n α x) →
    proj (physicalT3NativeUVReceivingRowPolynomial G D (physicalT3UVPinSiteCoefficient G D pin)) =
      physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) • 1 := by
  intro D c pin proj X hShift
  have hBal (n : ℕ) (α : Fin (n+2) → JetLeg) (ha : ¬ InfraredBalancedLabels (fun i => (α i).1))
      (x : Fin (n+2) → Q[T]) : c n α x = 0 := by
    unfold c physicalT3UVFieldAlternatingImageFibre
    rw [Finset.sum_eq_zero, mul_zero]
    intro σ _
    have hα : ¬ InfraredBalancedLabels ((fun i => (α i).1) ∘ σ) := fun h =>
      ha ((referenceBalancedLabels_comp_perm _ σ).mp h)
    exact mul_eq_zero.mpr (Or.inr
      (physicalT3_uvNativeJetHistoryFibre_eq_zero_of_unbalanced
        F β ξ hT G frame O hp hχ ix hden cut r k (n+2) (α ∘ σ) (x ∘ σ) hα))
  rw [physicalT3_uvReceivingRowPolynomial_eq_absoluteSites_of_translation G D c hBal hShift,
    physicalT3_uvNativeFieldOrder_eq_derivativeHistoryFibres F β ξ hT G frame O hp hχ ix hden cut r k]
  simp only [proj, map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti]
  refine Finset.sum_congr rfl fun n _ => ?_
  let v (z : JetLeg × Q[T]) := G.projection D 0 (physicalT3SiteGenerator G (movingNativeChart O) z)
  let raw (z : Fin (n+2) → JetLeg × Q[T]) :=
    physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix cut r k (n+2)
      (fun i => (z i).1) (fun i => (z i).2)
  let W := ExteriorAlgebra.ιMulti ℂ (n+2) (M := GeneratorSpace G.modes)
  have h := uvFieldAlternation_word_sum W v raw
  let e := Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => JetLeg) (fun _ => Q[T])
  rw [← e.symm.sum_comp (fun z => physicalT3UVFieldAlternatingImageFibre raw z • W (v ∘ z)),
    ← e.symm.sum_comp (fun z => raw z • W (v ∘ z)), Fintype.sum_prod_type,
    Fintype.sum_prod_type] at h
  refine h.trans ?_
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  apply congrArg (ExteriorAlgebra.ιMulti ℂ (n+2))
  funext i
  exact (LinearMap.congr_fun (physicalT3_uvNativeProjection_comp_outer G O)
    (physicalT3SiteGenerator G (movingNativeChart O) (α i, x i))).symm

end TiltedIsing.Impl.RG.Packet3

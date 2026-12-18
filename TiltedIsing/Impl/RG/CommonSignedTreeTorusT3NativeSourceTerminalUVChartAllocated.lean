-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSmoothColour
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass

/-! # The signed chart of an allocated shell-zero history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem uvChartWedge_cast {M : Type*} [AddCommGroup M] [Module ℂ M]
    {d f : ℕ} (hd : d = f) (v : Fin f → M) :
    ExteriorAlgebra.ιMulti ℂ d (v ∘ Fin.cast hd) = ExteriorAlgebra.ιMulti ℂ f v := by
  subst f
  rfl

/-- The signed allocated UV history, summed over its Fourier assignments
on the active test, has the explicit smooth chart of its emitted word. -/
theorem physicalT3_uvAllocatedHistory_projected_chart
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {E : Finset CoefficientRgEdge} {k m n cap l q : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory J[T,E] k G.modes) (owner : Fin m → Fin k)
    (hn : n+2 = physicalT3OuterEmittedDegree h) (hcap : n < cap)
    (e : Fin l → HexCoord ⧸ Γ[T]) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (I : Fin q ↪ Fin G.modes)
    (hSupport : ∀ i, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) (I i)) ≠ 0) :
    let D := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let p := physicalT3OuterEmittingLabel h ∘ Fin.cast hn
    let label i := physicalT3UVSlotLabels (p i).2
    let u i := physicalT3UVSmoothOutgoingVector G S O cut r o (p i)
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C w h owner
    let f (v : Fin (n+2) → Fin 2) (x : Fin (n+2) → HexCoord ⧸ Γ[T]) :=
      b * ∏ i, physicalT3AssignedSiteReadout G (u i) (label i (v i)) (x i)
    let slot (v : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (v i), JetMultiIndex.zero)
    let R a x := ((n+2).factorial : ℂ) * Function.extend slot (fun v => f v x) (fun _ => 0) a
    let chart := sourcedJetChartOfDegree Γ[T] e 2 κ ρ s hρ hs n R
    let ψ (a : JetLeg) (x : HexCoord ⧸ Γ[T]) := physicalT3SiteGenerator G D (a,x)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    let history (u : Fin (physicalT3OuterEmittedDegree h) → Fin (2*G.modes)) :
        PhysicalTorusOuterHistory J[T,E] k G.modes :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, u⟩
    project (sourcedJetChartPolynomial Γ[T] e κ ρ s cap ψ chart) =
      project (∑ u, physicalT3OuterAllocatedAmplitude F β ξ hT cut G.twist C w L (history u) owner •
        physicalT3OuterEmittedWord (history u)) ∧
    ‖chart‖ = (∑ v, ∑ x, (ρ * Real.sqrt s)^(n+2) / s^2 *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e x))) * ‖f v x‖)) := by
  intro D C L p label u b f slot R chart ψ project history
  let active := finiteVolumeActiveModeProjection (Finset.univ.image I)
  let v i := L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h i))
  have hActive (i : Fin (n+2)) : active (v (Fin.cast hn i)) = active (u i) :=
    physicalT3_uvSmoothOutgoingVector_eq_on_active G S O cut r o ho (p i) I hSupport
  obtain ⟨hRead,hMass⟩ := physicalT3_uvSmoothWord_projected_chart G S O cut r o e κ ρ s hρ hs hcap
    p b active (v ∘ Fin.cast hn) hActive
  refine ⟨?_,hMass⟩
  rw [hRead, uvChartWedge_cast hn v]
  exact congrArg project
    (physicalT3_outerAllocated_sum_fourier_eq_word F β ξ hT cut G.twist C w L h owner).symm

end TiltedIsing.Impl.RG.Packet3

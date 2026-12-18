-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAllocated
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSourceSupport
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights

/-! # Signed UV rows encoded on a common source support -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The coefficient of one ordered, allocated UV history, in the chart
units determined by the supplied list of source positions. -/
@[expose] noncomputable def physicalT3_uvAllocatedSmoothChart
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {k m n l g : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory J[T,E] k g) (owner : Fin m → Fin k)
    (hn : n+2 = physicalT3OuterEmittedDegree h)
    (e : Fin l → HexCoord ⧸ Γ[T]) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    SourcedJetChart Γ[T] :=
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let p := physicalT3OuterEmittingLabel h ∘ Fin.cast hn
  let label i := physicalT3UVSlotLabels (p i).2
  let u i := physicalT3UVSmoothOutgoingVector G S O cut r o (p i)
  let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C w h owner
  let f (v : Fin (n+2) → Fin 2) (x : Fin (n+2) → HexCoord ⧸ Γ[T]) :=
    b * ∏ i, physicalT3AssignedSiteReadout G (u i) (label i (v i)) (x i)
  let slot (v : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
    fun i => (label i (v i), JetMultiIndex.zero)
  let R a x := ((n+2).factorial : ℂ) * Function.extend slot (fun v => f v x) (fun _ => 0) a
  sourcedJetChartOfDegree Γ[T] e 2 κ ρ s hρ hs n R

/-- Reading a row on the entire source support costs at most one
diameter weight of that support, even when a word repeats an edge. -/
theorem quotientTupleDiameter_fullSource_exp_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m d : ℕ} {E : Type*} [Fintype E]
    (src : E → (ℤ × ℤ) ⧸ Γ) (e : Fin (m+1) → E) (x : Fin d → (ℤ × ℤ) ⧸ Γ)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim src x))) ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ src)) *
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim (src ∘ e) x))) := by
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (quotientTupleDiameter_fullSource_le Γ src e x) hs)).trans ?_
  rw [mul_add]
  apply real_sqrt_add_le_add_sqrt
  all_goals
    letI := finiteVolumeJetPseudoMetric Γ
    apply mul_nonneg hs
    rw [quotientTupleDiameter_eq_diam]
    exact Metric.diam_nonneg

end TiltedIsing.Impl.RG.Packet3

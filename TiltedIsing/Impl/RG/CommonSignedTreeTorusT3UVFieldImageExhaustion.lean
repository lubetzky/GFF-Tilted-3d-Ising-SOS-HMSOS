-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageOrder
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Cofinal signed exhaustion of native UV outgoing images -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Grassmann Transfer Weak51
open scoped Classical Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvImagePiFinset_tendsto {A I : Type*} [Fintype I] [DecidableEq I] :
    Tendsto (fun U : Finset A => Fintype.piFinset (fun _ : I => U)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let U := B.biUnion fun x => Finset.univ.image x
  filter_upwards [eventually_ge_atTop U] with V hV
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  exact hV (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)

/-- On the native side a single finite set of lifted images exhausts
the joint outgoing image arrays in every degree. The coefficient limit
is taken before any exterior polynomial or chart projection. -/
theorem physicalT3_uvFieldHistoryImageCoefficient_tendsto
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {d : ℕ} (b : ℂ) (p : Fin d → Fin (Fintype.card X[T]) × Fin 2)
    (α : Fin d → Fin 4) (x : Fin d → Q[T]) :
    Tendsto (fun U : Finset Γ[T] =>
      ∑ q : Fin d → X[T], ∑ γ ∈ Fintype.piFinset (fun _ : Fin d => U), b *
        ∏ i, physicalT3UVReceivingImage G S O cut r o (p i) (α i) (x i) (q i) (γ i))
      atTop (𝓝 (physicalT3UVFieldHistoryImageCoefficient G S O cut r o b p α x)) := by
  unfold physicalT3UVFieldHistoryImageCoefficient
  apply tendsto_finsetSum
  intro q _
  have h := (physicalT3_uvFieldImageProduct G S O cut r G.sites p o ho α x b).1 q
  exact h.of_norm.hasSum.comp uvImagePiFinset_tendsto

/-- The original ordered native fibre with all outgoing image slots
restricted to a common finite set. All primitives at this connected
order and all finite quotient-site tuples stay in the sum. -/
@[expose] noncomputable def physicalT3UVFieldImageFibreWindow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) (o : X[T] → HexCoord)
    (U : Finset Γ[T]) (d : ℕ) (α : Fin d → Fin 4) (x : Fin d → Q[T]) : ℂ :=
  let E : Finset CoefficientRgEdge := ∅
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let H := {h : PhysicalTorusOuterHistory J (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  ∑ h : H, if e : d = physicalT3OuterEmittedDegree h.val then
    let m := physicalT3OuterEmittedDegree h.val
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C
      (Fin.elim0 : Fin 0 → E) h.val Fin.elim0
    let p := physicalT3OuterEmittingLabel h.val
    ∑ q : Fin m → X[T], ∑ γ ∈ Fintype.piFinset (fun _ : Fin m => U), b *
      ∏ i, physicalT3UVReceivingImage G S O cut r o (p i)
        (α (Fin.cast e.symm i)) (x (Fin.cast e.symm i)) (q i) (γ i)
  else 0

/-- The signed native image windows converge at every ordered receiving
coordinate on the same filter of finite image sets. -/
theorem physicalT3_uvFieldImageFibreWindow_tendsto
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q) (d : ℕ) (α : Fin d → Fin 4) (x : Fin d → Q[T]) :
    Tendsto (fun U => physicalT3UVFieldImageFibreWindow F β ξ hT G S O cut r k o U d α x)
      atTop (𝓝 (physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o d α x)) := by
  unfold physicalT3UVFieldImageFibreWindow physicalT3UVFieldImageFibre
  dsimp only
  apply tendsto_finsetSum
  intro h _
  by_cases e : d = physicalT3OuterEmittedDegree h.val
  · simp only [dite_eq_left e]
    exact physicalT3_uvFieldHistoryImageCoefficient_tendsto G S O cut r o ho _
      (physicalT3OuterEmittingLabel h.val) (fun i => α (Fin.cast e.symm i))
      (fun i => x (Fin.cast e.symm i))
  · simp only [dite_eq_right e]
    exact tendsto_const_nhds

end TiltedIsing.Impl.RG.Packet3

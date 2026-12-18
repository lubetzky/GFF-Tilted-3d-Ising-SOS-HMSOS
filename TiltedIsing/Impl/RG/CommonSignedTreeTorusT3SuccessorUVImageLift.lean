-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterOutgoingImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterOutgoingImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
import Mathlib.Tactic

/-! # The native UV outgoing map at a finite image window -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

local notation "Q[" T "]" => (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Restrict the native outgoing convolution at each output site, before
the reflected Fourier map, signed dual and projection. The chosen lifts
determine the origin of each retained image window. -/
@[expose] noncomputable def uvOutgoingImageLift
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord) (F : Fin (2 * d) → Finset Γ[T]) :
    GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace d :=
  let n := Fintype.card Q[T]
  let column (p : Fin n × Fin 2) (j : Fin (2 * d)) :=
    ∑ γ ∈ F j, physicalTorusOuterOutgoingImage cut y r p.2
      (o (rgBerezinCoordinateIndex T p.1)) (o (out j).1, (out j).2) γ
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ fun j =>
    if hj : j.val < n then column (⟨j.val, hj⟩, 1)
    else column (⟨j.val - n, by omega⟩, 0)

/-- At a native input label, the finite lift has exactly the original
signed image entries for the requested output site. -/
theorem uvOutgoingImageLift_wordVector
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord) (F : Fin (2 * d) → Finset Γ[T])
    (p : Fin (Fintype.card Q[T]) × Fin 2) (j : Fin (2 * d)) :
    uvOutgoingImageLift cut y r out o F (physicalTorusOuterWordVector p) j =
      ∑ γ ∈ F j, physicalTorusOuterOutgoingImage cut y r p.2
        (o (rgBerezinCoordinateIndex T p.1)) (o (out j).1, (out j).2) γ := by
  let n := Fintype.card Q[T]
  rcases p with ⟨i, c⟩
  by_cases hc : c = 0
  · subst c
    have h : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
      rw [Pi.basisFun_apply]
      rfl
    rw [show physicalTorusOuterWordVector (i, 0) = whiteVector i by
      simp [physicalTorusOuterWordVector], h, uvOutgoingImageLift, Module.Basis.constr_basis]
    simp [n]
  · have hc' : c = 1 := by
      apply Fin.ext
      have hp : c.val ≠ 0 := fun hzero => hc (Fin.ext hzero)
      have hb := c.isLt
      change c.val = 1
      omega
    subst c
    have h : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
      rw [Pi.basisFun_apply]
      rfl
    rw [show physicalTorusOuterWordVector (i, 1) = blackVector i by
      simp [physicalTorusOuterWordVector], h, uvOutgoingImageLift, Module.Basis.constr_basis]
    simp [n]

/-- Exhausting the outgoing image windows recovers the actual UV column.
The native signed image convergence is absolute at each original site. -/
theorem uvOutgoingImageLift_tendsto_wordVector
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord) (ho : ∀ q, (o q : Q[T]) = q)
    (p : Fin (Fintype.card Q[T]) × Fin 2) :
    Tendsto (fun F : Finset Γ[T] =>
      uvOutgoingImageLift cut y r out o (fun _ => F) (physicalTorusOuterWordVector p))
      atTop (𝓝 (physicalTorusUVSiteLift cut y r out (physicalTorusOuterWordVector p))) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [uvOutgoingImageLift_wordVector]
  rw [outerSiteLift_wordVector cut y r out p]
  exact ((physicalTorusOuterOutgoingImage_hasSum cut y r out p j
    (o (rgBerezinCoordinateIndex T p.1)) (o (out j).1, (out j).2) (ho _)
    (Prod.ext (ho _) rfl)).2)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor


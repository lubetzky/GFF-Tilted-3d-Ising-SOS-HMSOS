-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickWord

/-! # The signed exterior permutation of a planar receiving word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- An emitted permutation acts on the full planar receiving wave and
its label embedding. The scalar in the transported order includes the
exterior sign, so both orders give the same alternating chart. -/
theorem physicalFieldBarePlanarSmoothChart_alternating_eq_of_emitterPermutation
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin l → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (π : Equiv.Perm (Fin (n+2))) :
    let Γ := torusFirstStepModePeriodLattice T
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let b := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
    let p i := (h.emitter (Fin.cast hn (π.symm i))).2
    let v i := physicalFieldBarePlanarSmoothWave G S O (p i)
    let label i := physicalT3UVSlotLabels (if (p i).2 then 0 else 1)
    alt (physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs) =
      alt (sourcedJetChartOfDegree Γ src 2 κ ρ s hρ hs n
        (fun a x => ((n+2).factorial : ℂ) *
          Function.extend (fun (τ : Fin (n+2) → Fin 2) i => (label i (τ i), JetMultiIndex.zero))
            (fun τ => ((π.sign : ℂ) * b) *
              ∏ i, physicalT3AssignedSiteReadout G (v i) (label i (τ i)) (x i))
            (fun _ => 0) a)) := by
  classical
  intro Γ alt b p v label
  let emit i := (h.emitter (Fin.cast hn i)).2
  let L i := physicalT3UVSlotLabels (if (emit i).2 then 0 else 1)
  let R i := physicalFieldBarePlanarSmoothWave G S O (emit i)
  let F (τ : Fin (n+2) → Fin 2) (x : Fin (n+2) → HexCoord ⧸ Γ) :=
    b * ∏ i, physicalT3AssignedSiteReadout G (R i) (L i (τ i)) (x i)
  have hPack := sourcedJetChartAlternating_slottedWord_reindex Γ src κ ρ s hρ hs L F π
  have hRow (τ : Fin (n+2) → Fin 2) (x : Fin (n+2) → HexCoord ⧸ Γ) :
      (π.sign : ℂ) * F (τ ∘ π) (x ∘ π) =
        ((π.sign : ℂ) * b) *
          ∏ i, physicalT3AssignedSiteReadout G (v i) (label i (τ i)) (x i) := by
    dsimp only [F]
    rw [← mul_assoc]
    have hEmit (i : Fin (n+2)) : p (π i) = emit i := by
      simp only [p, emit, Equiv.symm_apply_apply]
    have hProduct :
        (∏ i, physicalT3AssignedSiteReadout G (R i) (L i (τ (π i))) (x (π i))) =
          ∏ i, physicalT3AssignedSiteReadout G (v i) (label i (τ i)) (x i) := by
      calc
        _ = ∏ i, physicalT3AssignedSiteReadout G (v (π i)) (label (π i) (τ (π i))) (x (π i)) := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [R, v, L, label, hEmit]
        _ = _ := Equiv.prod_comp π
          (fun i => physicalT3AssignedSiteReadout G (v i) (label i (τ i)) (x i))
    exact congrArg (fun c : ℂ => ((π.sign : ℂ) * b) * c) hProduct
  rw [physicalFieldBarePlanarSmoothChart_eq_slottedWord]
  dsimp only at hPack
  rw [show L ∘ π.symm = label from rfl] at hPack
  simp only [hRow] at hPack
  exact hPack.symm

end TiltedIsing.Impl.RG.Packet3

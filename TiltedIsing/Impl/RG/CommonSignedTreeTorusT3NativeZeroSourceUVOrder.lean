-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVSlowReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded
import Mathlib.Tactic

/-! # Reindexing the moving UV carrier by the native selected pairs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

noncomputable section

/-- Order the active outer grid with the two native selected indices in
the last two positions. Its character order is the one used by the
moving first integration. Its field scale is one, for the UV readout
before any running or terminal field change. -/
theorem physicalT3_nativeOuterOrder_of_geometry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member)) :
    let q i := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) (G.grid i)
    let active := {i : Fin G.modes // adaptedInfraredCutoff O 0 (q i) ≠ 0}
    ∃ (m : ℕ) (order : Fin (m+2) ≃
        FirstStepConvolutionSlow (witnessMovingModeCutoff T G.twist (sourceFastSetup S.family S.member)))
      (E : Fin (m+2) ≃ active),
      let S' : LastModeMovingCoordinates T G.twist :=
        { S with discarded := m, order := order, scale := 1, scale_ne := one_ne_zero }
      let ω (i : Fin m) := (G.grid (E (Fin.castAdd 2 i)).val).1
      (∀ w, (E (Fin.natAdd m w)).val = selected w) ∧
      (∀ i, (order i).val = torusFirstStepCharacterModeIndex T (G.grid (E i).val).2⁻¹) ∧
      (∀ i, (G.grid.symm (S'.terminalGridEmbedding ω (Function.Embedding.refl _) i)) = (E i).val) := by
  classical
  intro q active
  obtain ⟨M, hM⟩ := physicalT3_nativeOuterActive_equiv_moving G S O hp hχ
  let qn := physicalT3NativeMomentum G (movingNativeChart O)
  have ho (w : Fin 2) : adaptedInfraredCutoff O 0 (q (selected w)) = 1 := by
    have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) J (qn (selected w)) = 1 :=
      hGeo.2.2.2.2.1 w
    exact movingNativeChart_outer_plateau O J _ (hn.trans_ne one_ne_zero)
  let sel (w : Fin 2) : active := ⟨selected w, (ho w).trans_ne one_ne_zero⟩
  have hsel : Function.Injective sel := by
    intro v w he
    have hv := hGeo.2.2.2.1.1 v
    have hw := hGeo.2.2.2.1.1 w
    rw [show selected v = selected w from congrArg Subtype.val he, hw] at hv
    exact hv.symm
  obtain ⟨m, order, horder⟩ := exists_lastModeMovingOrder (M ∘ sel) (M.injective.comp hsel)
  let E := order.trans M.symm
  have hE w : (E (Fin.natAdd m w)).val = selected w := by
    change (M.symm (order (Fin.natAdd m w))).val = _
    rw [horder]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, sel]
  have hindex i : (order i).val = torusFirstStepCharacterModeIndex T (G.grid (E i).val).2⁻¹ := by
    simpa only [E, Equiv.trans_apply, Equiv.apply_symm_apply] using hM (E i)
  let S' : LastModeMovingCoordinates T G.twist :=
    { S with discarded := m, order := order, scale := 1, scale_ne := one_ne_zero }
  let ω (i : Fin m) := (G.grid (E (Fin.castAdd 2 i)).val).1
  refine ⟨m, order, E, hE, hindex, ?_⟩
  intro i
  change G.grid.symm (S'.terminalGridEmbedding ω (Function.Embedding.refl _) i) = (E i).val
  apply G.grid.injective
  rw [Equiv.apply_symm_apply]
  refine Fin.addCases (m := m) (n := 2) (motive := fun i =>
    S'.terminalGridEmbedding ω (Function.Embedding.refl _) i = G.grid (E i).val) ?_ ?_ i
  · intro j
    rw [S'.terminalGridEmbedding_castAdd]
    apply Prod.ext
    · rfl
    · change ((torusFirstStepCharacterModeIndex T).symm (order (Fin.castAdd 2 j)).val)⁻¹ =
        (G.grid (E (Fin.castAdd 2 j)).val).2
      rw [hindex, Equiv.symm_apply_apply, inv_inv]
  · intro w
    rw [S'.terminalGridEmbedding_natAdd]
    apply Prod.ext
    · change w = (G.grid (E (Fin.natAdd m w)).val).1
      rw [hE w, hGeo.2.2.2.1.1 w]
    · change ((torusFirstStepCharacterModeIndex T).symm (order (Fin.natAdd m w)).val)⁻¹ =
        (G.grid (E (Fin.natAdd m w)).val).2
      rw [hindex, Equiv.symm_apply_apply, inv_inv]

end

end TiltedIsing.Impl.RG.Packet3

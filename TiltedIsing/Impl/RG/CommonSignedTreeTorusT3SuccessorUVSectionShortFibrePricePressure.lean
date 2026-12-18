-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTransfer
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPatch

/-! # Projected pressure determinants on the kept section chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Matrix ENNReal

/-- The actual projected pressure patch on a kept lift has the planar determinant modulus.
The quarter-systole ball embeds the whole neighbour chart of the selected slots. -/
theorem uvSectionS8Short_projectedPatch_det_norm_eq_of_keep
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {root : HexCoord} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (A : RGPlanarPattern) (tag : Bool)
    (keep : UVSectionKeep D T root (.inl A))
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (TorusFirstTreesPlanarInput.support (.inl A) : Set HexVertex))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L M tag (.inl A) hi)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ =
      ‖(selectedPatchMatrix (vacuumPlanarInputPatch L M tag (.inl A)).2.2 w).det‖ := by
  let p : FirstTreeCanonicalInput := (A, tag)
  let S := (firstTreeCanonicalInputData L M p).2.2
  let V := (rgPlanarPatternSupportFinset A).image Prod.fst
  have hChart (k : Fin (firstTreeCanonicalInputData L M p).2.1) :
      ∃ V : Finset HexCoord,
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
            (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
        ∀ i, S.patch i = some k → S.black i ∈ V ∧ S.white i ∈ V := by
    refine ⟨V, uvSection_injOn_of_inBall T root _ ?_, ?_⟩
    · intro z hz
      rcases hz with hz | hz
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact keep.support_inBall a ha
      · obtain ⟨x, hx, hz⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have hnear : momentumNorm (rgIntegerDisplacement
            (honeycombNeighborCoord a.1 r - a.1)) ≤ 1 := by
          simpa [lozengeNeighbor, blackVertex, whiteVertex] using
            uvSection_lozengeNeighbor_norm_le (blackVertex a.1) r
        have ha' := mem_uvSectionBall.mp (keep.support_subset ha)
        have hadd : rgIntegerDisplacement (honeycombNeighborCoord a.1 r - root) =
            rgIntegerDisplacement (honeycombNeighborCoord a.1 r - a.1) +
              rgIntegerDisplacement (a.1 - root) := by
          simp only [rgIntegerDisplacement_sub']
          abel
        rw [hadd]
        exact (uvMomentumNorm_add_le _ _).trans_lt (by linarith)
    · intro i _
      have hs := vacuumPlanarInputPatch_mem_support L M tag (.inl A) i
      exact ⟨Finset.mem_image.mpr ⟨_, hs.2, rfl⟩, Finset.mem_image.mpr ⟨_, hs.1, rfl⟩⟩
  have hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex) := hi
  have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge T L M p hi' w y hy₀ hy₁ hy₂ hChart
  change ‖(rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M p hi')
    (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ =
    ‖(selectedPatchMatrix S w).det‖
  have hg (z : HexCoord) := rgTorusLocalTwistGauge_norm_eq_one y z hy₁ hy₂
  have hm : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    norm_mul, norm_mul, norm_prod, norm_prod]
  have hb (i : Fin (firstTreeCanonicalInputData L M p).1) :
      ‖(if (firstTreeCanonicalInputData L M p).2.2.patch i = none then 1 else
        (torusFirstStepModeGauge y)⁻¹ * (rgTorusLocalTwistGauge y
          (torusFirstStepModeCoordinates ((firstTreeCanonicalInputData L M p).2.2.black i)))⁻¹)‖ =
          1 := by
    split <;> simp only [norm_one, norm_mul, norm_inv, hm, hg, inv_one, one_mul]
  have hv (i : Fin (firstTreeCanonicalInputData L M p).1) :
      ‖(if (firstTreeCanonicalInputData L M p).2.2.patch i = none then 1 else
        rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates
          ((firstTreeCanonicalInputData L M p).2.2.white i - honeycombOffset 2)))‖ = 1 := by
    split <;> simp only [norm_one, hg]
  simp only [hb, hv, Finset.prod_const_one, one_mul, mul_one, S]

/-- A planar pressure estimate on the same lifts and packing supplies the
projected price for the physical comparison. The coefficient in both prices
is the split coefficient of the actual torus endpoint. -/
theorem uvSectionS8Short_projectedActivityCap_of_planarPressure
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) {η M : ℝ}
    (A : UVNativeFieldEndpoint d.T → ℝ≥0∞)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    (hPrice : ∀ (p : UVNativeFieldEndpoint d.T) (R : RGPlanarPattern)
      (hi : Set.InjOn (quotientHex (rgPeriodLattice d.T.basis))
        (TorusFirstTreesPlanarInput.support (.inl R) : Set HexVertex)),
      p.map id Subtype.val = TorusFirstTreesPlanarInput.project d.T (.inl R) hi →
      UVSectionKeep F d.T 0 (.inl R) →
      let patch tag := vacuumPlanarInputPatch P.packingSize (P.packing d.i) tag (.inl R)
      let det tag := ‖(selectedPatchMatrix (patch tag).2.2 d.i.val).det‖
      let coeff tag := vacuumTorusEndpointSplitMass d.Q d.hT d.i.val d.G.twist tag p
      (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧
        (∑ tag, ENNReal.ofReal (coeff tag / det tag * (Real.exp (5 * η * (patch tag).1) *
          (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
            Fintype.card (patch tag).2.2.Residual))) ≤ A p) :
    UVSectionS8ShortProjectedActivityCap d η M A := by
  intro p lift hi hp hk patch det coeff
  obtain ⟨R, rfl, _, _⟩ := hk.exists
  have hdet (tag : Bool) : det tag = ‖(selectedPatchMatrix (patch tag).2.2 d.i.val).det‖ :=
    uvSectionS8Short_projectedPatch_det_norm_eq_of_keep P.packingSize (P.packing d.i)
      R tag hk hi d.i.val d.G.twist hy₀ hy₁ hy₂
  rw [show det = fun tag => ‖(selectedPatchMatrix (patch tag).2.2 d.i.val).det‖ from funext hdet]
  exact hPrice p R hi hp hk

end TiltedIsing.Impl.RG.Packet3

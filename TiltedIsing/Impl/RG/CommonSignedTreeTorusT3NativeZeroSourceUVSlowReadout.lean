-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePrefixBerezin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterEndpoint
public import TiltedIsing.Impl.Transfer.LastModeMovingDeletedFactor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceShellReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticDeletion
import all TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import all TiltedIsing.Impl.Transfer.LastModeShellAbsorption
import Mathlib.Tactic

/-! # Exact half-scale transfer of the native slow readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

noncomputable section

/-- The half-scale correction splits the compensated UV covariance
without changing the signed quadratic readout. This identity uses
the actual outer polynomial and compensating jet, with the same
two spectator modes at the native stop and at the moving cutoff. -/
theorem physicalT3_nativeSlowBerezin_zero_eq_outer_of_geometry
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi) :
    let A := movingNativeChart O
    let q := physicalT3NativeMomentum G A
    let a i := localDispersion O.shell (G.grid i).1 (q i)
    let g i := if i ∈ Finset.univ.image selected then 0 else
      (adaptedInfraredCutoff O 0 (q i) : ℂ) / a i
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out
      (∅ : Finset CoefficientRgEdge) 0
    let outer := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r out
      (∅ : Finset CoefficientRgEdge) 0 * IsNilpotent.exp (physicalTorusOuterUVCompensatingForm G S O)
    physicalT3NativeSlowBerezin G A u selected UV 0 =
      berezin 2 (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
        (lastModeGridRestriction selected) outer *
        bilinearExp 2 (Matrix.diagonal (a ∘ selected))) := by
  classical
  intro A q a g UV outer
  let ψ := lastModeGridRestriction selected
  let D := physicalNativeShellChart A
  let I := coefficientRgRetainedCutoffModes D 0 (q : Fin G.modes → ℝ × ℝ)
  let C := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
    (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
  let z k := KernelChart.z (u k).1
  let gn := physicalT3NativeSlowDiagonal G A z selected 0
  let B := ExteriorAlgebra.map (G.projection O 0)
  let K := Matrix.diagonal fun i =>
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  have hUV : UV = finiteVolumeShellMoment C LinearMap.id
      (finiteVolumeActiveModeProjection I) outer := by
    have hmap : IsNilpotent.exp (physicalTorusOuterUVCompensatingForm G S O) =
        B (bilinearExp G.modes K) := by
      rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
        IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero _⟩]
      rfl
    dsimp only [outer]
    rw [hmap]
    rfl
  have hA i : localDispersion A.shell (G.grid i).1 (q i) = a i := rfl
  have hgn i : gn i = if i ∈ Finset.univ.image selected then 0 else
      (nativeAdaptedInfraredCutoff A 0 (q i) : ℂ) / a i := by
    unfold gn physicalT3NativeSlowDiagonal
    have hZ : criticalComplexCumulativeNormalization z (0-1) = 1 := rfl
    simp only [hZ, div_one]
    rw [add_comm (linearDispersion A.shell (G.grid i).1 (q i)), sub_add_cancel, hA]
  have hnative (w : Fin 2) : nativeAdaptedInfraredCutoff A 0 (q (selected w)) = 1 := by
    apply adaptedCutoff_prev_eq_one_of_succ_ne_zero D 0
    have hJ : 0 < J := lt_of_lt_of_le (by decide : 0 < 2) hGeo.1
    rw [show adaptedInfraredCutoff D (0+1) (q (selected w)) = 1 from hGeo.outgoing_plateau hJ w]
    exact one_ne_zero
  have hsel : Function.Injective selected := by
    intro v w he
    have hv := hGeo.2.2.2.1.1 v
    have hw := hGeo.2.2.2.1.1 w
    rw [he, hw] at hv
    exact hv.symm
  have hproj : ψ.comp (finiteVolumeActiveModeProjection I) = ψ := by
    dsimp only [ψ]
    rw [← nativeKeep_eq_restriction selected hsel, LinearMap.comp_assoc,
      finiteVolumeActiveModeProjection_comp]
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnative w).trans_ne one_ne_zero⟩
  have hgs i (hi : i ∉ I) : gn i = 0 := by
    have hz : nativeAdaptedInfraredCutoff A 0 (q i) = 0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    rw [hgn, hz, Complex.ofReal_zero, zero_div]
    split <;> rfl
  have hsplit : C + Matrix.diagonal gn = Matrix.diagonal g := by
    change Matrix.diagonal (fun i => movingNativeCorrectionSymbol O (G.grid i).1 (q i)) +
      Matrix.diagonal gn = _
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rw [hgn]
    by_cases hi : i ∈ Finset.univ.image selected
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
      have hp := movingNativeChart_outer_plateau O 0 (q (selected w))
        ((hnative w).trans_ne one_ne_zero)
      simp only [ite_eq_left hi, g, add_zero]
      unfold movingNativeCorrectionSymbol movingNativeCorrectionNumerator
      rw [hp, hnative w, sub_self, Complex.ofReal_zero, zero_div]
    · rw [show g i = _ from ite_eq_right hi, ite_eq_right hi]
      exact movingNativeCorrection_add_native O (G.grid i).1 (q i)
  have hMoment := lastMode_selectedMoment_add_covariance C (Matrix.diagonal gn) ψ outer
  have hPmap : finiteVolumeShellMoment C LinearMap.id (finiteVolumeActiveModeProjection I) outer =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
        (finiteVolumeShellMoment C LinearMap.id LinearMap.id outer) := by
    simpa only [LinearMap.comp_id] using
      (lastMode_selectedMoment_map_retained C LinearMap.id (finiteVolumeActiveModeProjection I) outer).symm
  have hShift : finiteVolumeShellMoment (Matrix.diagonal gn) LinearMap.id ψ UV =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ outer := by
    rw [hUV, hPmap, nativeShellMoment_after_projection I gn hgs ψ hproj, ← hMoment, hsplit]
  have hBare (w : Fin 2) :
      let i := selected w
      let L := linearDispersion A.shell (G.grid i).1 (q i)
      L + (localDispersion A.shell (G.grid i).1 (q i) - L) /
        criticalComplexCumulativeNormalization z (0-1) = a i := by
    have hZ : criticalComplexCumulativeNormalization z (0-1) = 1 := rfl
    dsimp only
    rw [hZ, div_one, add_comm (linearDispersion A.shell (G.grid (selected w)).1 (q (selected w))),
      sub_add_cancel, hA]
  let b w :=
    let i := selected w
    let L := linearDispersion A.shell (G.grid i).1 (q i)
    L + (localDispersion A.shell (G.grid i).1 (q i) - L) / criticalComplexCumulativeNormalization z (0-1)
  have hb : b = a ∘ selected := funext hBare
  change berezin 2 (finiteVolumeShellMoment (Matrix.diagonal gn) LinearMap.id ψ UV *
    bilinearExp 2 (Matrix.diagonal b)) = _
  rw [hShift, hb]

/-- The free scalar at the moving UV cutoff is the deleted determinant
for the same two native selected momenta. The normalizing product uses
only the discarded slow indices and the outer fast normalization. -/
theorem physicalT3_nativeOuterFreeFactor_eq_deleted_of_geometry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member)) :
    let A := movingNativeChart O
    let P := sourceFastSetup S.family S.member
    let p i := torusFirstStepActualModeMomentum G.twist ((torusFirstStepCharacterModeIndex T).symm i)
    let e w := torusFirstStepCharacterModeIndex T (G.grid (selected w)).2⁻¹
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let χ := witnessMovingModeCutoff T G.twist P
    firstStepConvolutionNormalization (P.mu ∘ p) χ *
      (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i) \ {e 0, e 1},
        physicalDressedDispersion P (p i) / (χ i : ℂ)) =
      deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
        (rgDressedFourierDispersion P) (mode 0) (mode 1) := by
  classical
  intro A P p e mode χ
  have hmode w : mode w = rgFourierProjection (p (e w)) := by
    have hw := hGeo.2.2.2.1.1 w
    have he := (physicalT3_nativeGrid_projection_and_distance G (physicalNativeShellChart A)
      (selected w)).1
    have hCenter : (physicalNativeShellChart A).shell.p = A.shell.p := rfl
    simpa only [p, e, Equiv.symm_apply_apply, mode, physicalT3NativeMomentum, hw, hCenter] using he
  have hplateau w : χ (e w) = 1 := by
    let q := physicalT3NativeMomentum G A (selected w)
    have hn : nativeAdaptedInfraredCutoff A J q = 1 := hGeo.2.2.2.2.1 w
    have ho : adaptedInfraredCutoff O 0 q = 1 :=
      movingNativeChart_outer_plateau O J q (hn.trans_ne one_ne_zero)
    have he := physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hp hχ (selected w)
    have ho' : adaptedInfraredCutoff O 0 (finiteVolumeBBFGridMomentum
        (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid (selected w))) = 1 := ho
    have hh := he (ho'.trans_ne one_ne_zero)
    change physicalDispersionCutoff P (p (e w)) = 1
    simpa only [p, e, Equiv.symm_apply_apply, ho'] using hh
  rw [hmode 0, hmode 1]
  exact lastMode_movingFreeFactor_eq_deletedDeterminant_of_plateau T G.twist
    S.family S.member (e 0) (e 1) (hplateau 0) (hplateau 1)

/-- Each original positive-cutoff character has exactly one active
flavour in the physical enumeration. The equivalence preserves the
original character index, including when the active eigenvalue is zero. -/
theorem physicalT3_nativeOuterActive_equiv_moving
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member)) :
    let P := sourceFastSetup S.family S.member
    let χ := witnessMovingModeCutoff T G.twist P
    let q i := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) (G.grid i)
    let active := {i : Fin G.modes // adaptedInfraredCutoff O 0 (q i) ≠ 0}
    ∃ E : active ≃ FirstStepConvolutionSlow χ,
      ∀ i : active, (E i).val = torusFirstStepCharacterModeIndex T (G.grid i.val).2⁻¹ := by
  classical
  intro P χ q active
  let index (i : Fin G.modes) := torusFirstStepCharacterModeIndex T (G.grid i).2⁻¹
  let p i := torusFirstStepActualModeMomentum G.twist ((torusFirstStepCharacterModeIndex T).symm i)
  let cutoff (i : Fin G.modes) := adaptedInfraredCutoff O 0 (q i)
  have hcut i : cutoff i = physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference (p (index i)) (physicalDispersionPointCoordinates P (G.grid i).1)) := by
    dsimp only [cutoff, q, index, p]
    rw [physicalTorusUVGridMomentum_eq_chartDifference, Equiv.symm_apply_apply, hp, hχ]
  have hχpos (i : active) : 0 < χ (index i) := by
    have he := physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hp hχ i.val i.property
    have heq : χ (index i) = cutoff i := by
      simpa only [χ, witnessMovingModeCutoff, index, Equiv.symm_apply_apply] using he
    exact lt_of_le_of_ne (witnessMovingCutoff_mem_Icc S.family S.member (p (index i))).1
      (fun hz => i.property (heq.symm.trans hz.symm))
  let E : active → FirstStepConvolutionSlow χ := fun i => ⟨index i, hχpos i⟩
  have hinj : Function.Injective E := by
    intro i i' he
    have he' : index i = index i' := congrArg Subtype.val he
    have hchar : (G.grid i.val).2 = (G.grid i'.val).2 := by
      simpa only [inv_inv] using congrArg Inv.inv ((torusFirstStepCharacterModeIndex T).injective he')
    have hf : (G.grid i.val).1 = (G.grid i'.val).1 := by
      have hi : cutoff i.val ≠ 0 := i.property
      have hi' : cutoff i'.val ≠ 0 := i'.property
      rw [hcut i.val] at hi
      rw [hcut i'.val, ← he'] at hi'
      obtain hd | hd := witnessMovingCutoff_chartDisjoint S.family S.member (p (index i))
      · have ho (w : Fin 2) (hw : w ≠ 0) : w = 1 := by fin_cases w <;> simp_all
        exact (ho _ (fun he => hi (by simpa only [he] using hd))).trans (ho _ (fun he => hi' (by simpa only [he] using hd))).symm
      · have hz (w : Fin 2) (hw : w ≠ 1) : w = 0 := by fin_cases w <;> simp_all
        exact (hz _ (fun he => hi (by simpa only [he] using hd))).trans (hz _ (fun he => hi' (by simpa only [he] using hd))).symm
    exact Subtype.ext (G.grid.injective (Prod.ext hf hchar))
  have hsurj : Function.Surjective E := by
    intro i
    let c w := physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference (p i.val) (physicalDispersionPointCoordinates P w))
    have hc : 0 < c 0 + c 1 := i.property
    have hex : ∃ w : Fin 2, c w ≠ 0 := by
      by_cases h0 : c 0 = 0
      · refine ⟨1, fun h1 => ?_⟩
        rw [h0, h1, add_zero] at hc
        exact (lt_irrefl _ hc)
      · exact ⟨0, h0⟩
    obtain ⟨w, hw⟩ := hex
    let j := G.grid.symm (w, ((torusFirstStepCharacterModeIndex T).symm i.val)⁻¹)
    have hj : G.grid j = (w, ((torusFirstStepCharacterModeIndex T).symm i.val)⁻¹) :=
      G.grid.apply_symm_apply _
    have hindex : index j = i.val := by simp only [index, hj, inv_inv, Equiv.apply_symm_apply]
    have hactive : cutoff j ≠ 0 := by
      rw [hcut, hindex, hj]
      exact hw
    exact ⟨⟨j, hactive⟩, Subtype.ext hindex⟩
  exact ⟨Equiv.ofBijective E ⟨hinj, hsurj⟩, fun _ => rfl⟩

end

end TiltedIsing.Impl.RG.Packet3

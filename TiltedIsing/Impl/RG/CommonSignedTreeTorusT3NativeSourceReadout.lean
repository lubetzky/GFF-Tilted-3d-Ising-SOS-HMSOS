-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSignedRaw
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRaw
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceShellReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticDeletion
import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial
import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalPolynomial
import all TiltedIsing.Impl.Transfer.LastModeMovingFullMoment
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalDualReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import all TiltedIsing.Impl.Transfer.LastModeShellAbsorption
import Mathlib.Tactic

/-! # Exact sourced transfer to the native terminal array -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeSourceOuterJointTopRing (n d : ℕ) : IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

/-- The half-scale correction splits the compensated UV covariance
without changing the signed quadratic readout. This identity uses
the actual outer polynomial and compensating jet, with the same
two spectator modes at the native stop and at the moving cutoff. -/
theorem physicalT3_nativeSlowBerezin_source_eq_outer_of_geometry
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    {u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi) :
    let A := movingNativeChart O
    let q := physicalT3NativeMomentum G A
    let a i := localDispersion O.shell (G.grid i).1 (q i)
    let g i := if i ∈ Finset.univ.image selected then 0 else
      (adaptedInfraredCutoff O 0 (q i) : ℂ) / a i
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X
    let outer := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r out E X * IsNilpotent.exp (physicalTorusOuterUVCompensatingForm G S O)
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

/-- The first native slow readout has the exact physical inverse Fourier
Jacobian times the deleted determinant. The sourced UV polynomial is the
compensated one from the matched member, and the deleted indices are
the same two selected indices used at the native stop. -/
theorem physicalT3_rgBerezin_source_eq_nativeSlowReadout_of_geometry
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (Esrc : Finset CoefficientRgEdge) (Asrc : CoefficientRgFiniteSource Esrc)
    {u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member))
    (hD : O.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k = 1) :
    let A := movingNativeChart O
    let P := sourceFastSetup S.family S.member
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      (rgDressedFourierDispersion P) (mode 0) (mode 1)
    ΔD ≠ 0 →
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites Esrc Asrc
    rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1 (torusFirstStepProjectSources T Esrc Asrc) =
      (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ * ΔD *
        physicalT3NativeSlowBerezin G A u selected UV 0 := by
  classical
  intro A P mode ΔD hΔ UV
  obtain ⟨m, order, E, hE, hindex, hembed⟩ := physicalT3_nativeOuterOrder_of_geometry G S O hGeo hp hχ
  let S' : LastModeMovingCoordinates T G.twist :=
    { S with discarded := m, order := order, scale := 1, scale_ne := one_ne_zero }
  let e (i : Fin (m+2)) := (E i).val
  let ω (i : Fin m) := (G.grid (e (Fin.castAdd 2 i))).1
  let J₀ := (S'.terminalGridEmbedding ω (Function.Embedding.refl _)).trans G.grid.symm.toEmbedding
  let p i := torusFirstStepActualModeMomentum G.twist ((torusFirstStepCharacterModeIndex T).symm i)
  let χ := witnessMovingModeCutoff T G.twist P
  let q := physicalT3NativeMomentum G A
  let a i := localDispersion O.shell (G.grid i).1 (q i)
  let cutO i := adaptedInfraredCutoff O 0 (q i)
  let g i := if i ∈ Finset.univ.image selected then 0 else (cutO i : ℂ) / a i
  let I := coefficientRgRetainedCutoffModes O 0 (q : Fin G.modes → ℝ × ℝ)
  let K := fun i => witnessMovingCompensatingJet P
    (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid O.shell.p
  let H := externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member G.twist)
    (NormedSpace.exp (lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r G.sites
      (Esrc.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
      (torusFirstStepProjectSources T Esrc Asrc)))
  let X := ExteriorAlgebra.map φ H * bilinearExp G.modes (Matrix.diagonal K)
  let U := S'.firstPolynomial F β ξ hT cut.cutoff.weights Esrc Asrc
  have hJ₀ (i : Fin (m+2)) : J₀ i = e i := hembed i
  have hepos (i : Fin (m+2)) : 0 < cutO (e i) := by
    have hm : cutO (e i) ≠ 0 := (E i).property
    exact lt_of_le_of_ne (lastMode_adaptedCutoff_bounds O 0 (q (e i))).1 hm.symm
  have hMomentum i : p (order i).val =
      torusFirstStepActualModeMomentum G.twist (G.grid (e i)).2⁻¹ := by
    simp only [p, hindex, e, Equiv.symm_apply_apply]
  have hactive (i : Fin m) : 0 < adaptedInfraredCutoff O 0
      (physicalTorusChartDifference (S'.discardedMomentum i) (O.shell.p (ω i))) := by
    have hq := physicalTorusUVGridMomentum_eq_chartDifference G O (e (Fin.castAdd 2 i))
    rw [← hMomentum] at hq
    exact hq ▸ hepos (Fin.castAdd 2 i)
  have hmode (w : Fin 2) : S'.mode w = mode w := by
    have hw := hGeo.2.2.2.1.1 w
    have he := (physicalT3_nativeGrid_projection_and_distance G (physicalNativeShellChart A)
      (selected w)).1
    have hCenter : (physicalNativeShellChart A).shell.p = A.shell.p := rfl
    unfold LastModeMovingCoordinates.mode LastModeMovingCoordinates.momentum
    rw [Equiv.symm_apply_apply]
    change rgFourierProjection (p (order (Fin.natAdd m w)).val) = mode w
    rw [hMomentum, show e (Fin.natAdd m w) = selected w from hE w]
    simpa only [mode, physicalT3NativeMomentum, hCenter, hw] using he.symm
  have hP (w : Fin 2) : χ (order (Fin.natAdd m w)).val = 1 := by
    have hn : nativeAdaptedInfraredCutoff A J (q (selected w)) = 1 := hGeo.2.2.2.2.1 w
    have ho : cutO (selected w) = 1 :=
      movingNativeChart_outer_plateau O J _ (hn.trans_ne one_ne_zero)
    have he := physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hp hχ (selected w)
    have hcut := he (ho.trans_ne one_ne_zero)
    change physicalDispersionCutoff P (p (order (Fin.natAdd m w)).val) = _
    rw [hMomentum, show e (Fin.natAdd m w) = selected w from hE w]
    exact hcut.trans ho
  let hcard := (Fintype.card_congr order.symm).trans (Fintype.card_fin (m+2))
  let perm := (finCongr hcard.symm).trans ((Fintype.equivFin _).symm.trans order.symm)
  let transform := lastModeMovingFieldChange T perm S'.scale S'.scale_ne
  let jet i := witnessMovingCompensatingJet P (S'.momentum i)
  have hjet : ExteriorAlgebra.map transform.toLinearMap
      (lastModeCarrierCast hcard (bilinearExp _ (movingSlowJetKernel jet))) =
      ExteriorAlgebra.map (lastModeGridRestriction J₀) (bilinearExp G.modes (Matrix.diagonal K)) := by
    let b := lastModeFourierNormalization T
    have hb : b ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hs : (b * S'.scale) * (S'.scale / b) = 1 := by
      change (b * 1) * (1 / b) = 1
      field_simp
    change ExteriorAlgebra.map transform.toLinearMap
        (lastModeCarrierCast hcard (bilinearExp _ (Matrix.diagonal jet))) = _
    rw [lastMode_cast_diagonalExp, lastMode_map_diagonalExp transform perm _ _
      (lastModeMovingFieldChange_spec T perm S'.scale S'.scale_ne), hs]
    rw [bipartiteBilinearExp_eq_nilpotent_exp, bipartiteBilinearExp_eq_nilpotent_exp,
      IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero _⟩,
      lastModeGridRestriction_diagonal J₀ J₀.injective]
    congr 3
    funext i
    have hi : (Fintype.equivFin _).symm ((finCongr hcard).symm (perm.symm i)) = order i := by
      simp [perm]
    change 1 * witnessMovingCompensatingJet P
      (p ((Fintype.equivFin _).symm ((finCongr hcard).symm (perm.symm i))).val) = K (J₀ i)
    rw [one_mul, hi, hMomentum, hJ₀]
  have hU : U = ExteriorAlgebra.map (witnessSpatialOutputToEmbedding G.twist
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
      (witnessMovingRetainedEmbedding T G.twist P) G.sites) H :=
    S'.firstPolynomial_eq_sourceSpatial_of_plateau (β := β) (ξ := ξ) (hT := hT)
      Esrc Asrc cut r hr G.sites hplateau
  have hY : ExteriorAlgebra.map transform.toLinearMap
      (lastModeCarrierCast hcard (U * bilinearExp _ (movingSlowJetKernel jet))) =
      Complex.exp 0 • ExteriorAlgebra.map (S'.scale • lastModeGridRestriction J₀) X := by
    have hrw := S'.orderedSpatialOutput_eq_grid
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid O.shell.p ω H
    rw [map_mul, map_mul, hU, hrw, hjet, Complex.exp_zero, one_smul, map_mul]
    simp only [one_smul, J₀, φ]
  have hN : (T.scale : ℂ) ≠ 0 := by exact_mod_cast T.scale.ne_zero
  have hscale : S'.scale ^ 2 = (T.scale : ℂ) / ((T.scale : ℝ) : ℂ) := by
    rw [Complex.ofReal_natCast, div_self hN]
    norm_num [S']
  have hΔ' : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      (rgDressedFourierDispersion P) (S'.mode 0) (S'.mode 1) ≠ 0 := by
    rw [hmode 0, hmode 1]
    exact hΔ
  have hOuter := LastModeMovingCoordinates.sampledStoppedPolynomial_eq_outerGridMoment_of_inputReadout
    O (T.scale : ℝ) S' G.grid ω (congrFun hp) hχ hD hactive hP hscale U X 0 hΔ' hY
  let de := G.grid.symm ∘ S'.discardedGridEmbedding ω
  let gd i := if i ∈ Finset.univ.image de then (cutO i : ℂ) / a i else 0
  have hde (i : Fin m) : de i = e (Fin.castAdd 2 i) := by
    rw [← hJ₀]
    change G.grid.symm (S'.discardedGridEmbedding ω i) =
      G.grid.symm (S'.terminalGridEmbedding ω (Function.Embedding.refl _) (Fin.castAdd 2 i))
    rw [S'.terminalGridEmbedding_castAdd]
    rfl
  have hsel (w : Fin 2) : (G.grid.symm ∘ S'.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd m) w = selected w := (hJ₀ _).trans (hE w)
  have hg : gd = g := by
    funext i
    by_cases hi : i ∈ Finset.univ.image de
    · have hn : i ∉ Finset.univ.image selected := by
        intro hs
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨w, _, he⟩ := Finset.mem_image.mp hs
        have hei := (hE w).trans (he.trans (hde j))
        have heIndex := E.injective (Subtype.ext hei)
        have hidx : m + w.val = j.val := congrArg Fin.val heIndex
        have hj : j.val < m := j.isLt
        omega
      simp only [gd, g, ite_eq_left hi, ite_eq_right hn]
    · by_cases hs : i ∈ Finset.univ.image selected
      · simp only [gd, g, ite_eq_right hi, ite_eq_left hs]
      · have hzero : cutO i = 0 := by
          by_contra hn
          let v := E.symm ⟨i, hn⟩
          have hv : e v = i := congrArg Subtype.val (E.apply_symm_apply _)
          revert hv
          refine Fin.addCases ?_ ?_ v
          · intro j hj
            exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (hde j).trans hj⟩)
          · intro w hw
            exact hs (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, (hE w).symm.trans hw⟩)
        simp only [gd, g, ite_eq_right hi, ite_eq_right hs, hzero, Complex.ofReal_zero, zero_div]
  let ψ := lastModeGridRestriction selected
  have hkeep : Function.Injective selected := by
    intro v w he
    exact Fin.natAdd_injective 2 m (E.injective (Subtype.ext ((hE v).trans (he.trans (hE w).symm))))
  have hProj : ψ.comp (finiteVolumeActiveModeProjection I) = ψ := by
    dsimp only [ψ]
    rw [← nativeKeep_eq_restriction selected hkeep, LinearMap.comp_assoc, finiteVolumeActiveModeProjection_comp]
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    rw [← hE w]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E _).property⟩
  have hgzero i (hi : i ∉ I) : g i = 0 := by
    have hzero : cutO i = 0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    simp only [g, hzero, Complex.ofReal_zero, zero_div, ite_self]
  have hRaw : rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1 (torusFirstStepProjectSources T Esrc Asrc) =
      berezin 2 (lastModeMovingStoppedPolynomial T G.twist S.family S.member hcard transform U) := by
    symm
    exact S'.polynomial_berezin_eq_of_bareSymbol hβ hξ hy Esrc Asrc hbare
  have hAux : ((T.scale : ℝ) : ℂ) / (T.scale : ℂ) = 1 := by
    rw [Complex.ofReal_natCast, div_self hN]
  let phases := (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ * ΔD
  have hH : lastModeMovingStoppedPolynomial T G.twist S.family S.member hcard transform U =
      phases • (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ X *
        bilinearExp 2 (Matrix.diagonal (a ∘ selected))) := by
    let selOrder := G.grid.symm ∘ S'.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd m
    have hψ : S'.scale • lastModeGridRestriction selOrder = ψ := by
      have hparams : selOrder = selected := funext hsel
      rw [hparams, show S'.scale = 1 from rfl, one_smul]
    dsimp only at hOuter
    rw [hmode 0, hmode 1, hAux, one_pow, mul_one, Complex.exp_zero, one_smul, hψ] at hOuter
    change _ = phases • (finiteVolumeShellMoment (Matrix.diagonal gd) LinearMap.id ψ X *
      IsNilpotent.exp (ExteriorAlgebra.map ψ (bilinearForm G.modes (Matrix.diagonal a)))) at hOuter
    rw [hg, show ExteriorAlgebra.map ψ (bilinearForm G.modes (Matrix.diagonal a)) =
      bilinearForm 2 (Matrix.diagonal (a ∘ selected)) from lastModeGridRestriction_diagonal selected hkeep a,
      ← bipartiteBilinearExp_eq_nilpotent_exp] at hOuter
    exact hOuter
  let D := ExteriorAlgebra.map (firstBulkDualGeneratorMap G.modes)
  let Y := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r G.sites Esrc Asrc *
    IsNilpotent.exp (physicalTorusOuterUVCompensatingForm G S O)
  have hXY : Y = ExteriorAlgebra.map (finiteVolumeActiveModeProjection I) (D X) := by
    have houter : physicalTorusOuterUVPolynomial F β ξ hT G S O cut r G.sites Esrc Asrc =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection I) (D (ExteriorAlgebra.map φ H)) := by
      unfold physicalTorusOuterUVPolynomial
      dsimp only
      change _ = ExteriorAlgebra.map (G.projection O 0) (D (ExteriorAlgebra.map φ H))
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      rfl
    dsimp only [Y, D, X]
    rw [houter]
    dsimp only [D]
    rw [map_mul, map_mul, nativeOuter_dual_diagonalExp,
      bipartiteBilinearExp_eq_nilpotent_exp,
      IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero _⟩]
    rfl
  have hDual : berezin 2 (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ Y *
      bilinearExp 2 (Matrix.diagonal (a ∘ selected))) =
      berezin 2 (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ X *
      bilinearExp 2 (Matrix.diagonal (a ∘ selected))) := by
    rw [hXY, nativeShellMoment_after_projection I g hgzero ψ hProj]
    change berezin 2 (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ
        (ExteriorAlgebra.map (firstBulkDualGeneratorMap G.modes) X) * _) = _
    rw [diagonalShellMoment_dual g ψ (ultravioletRestriction_comp_dual selected)]
    let P := finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ X
    let B := bilinearExp 2 (Matrix.diagonal (a ∘ selected))
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap 2)
    have he : dual (P * B) = dual P * B :=
      (map_mul dual P B).trans (congrArg (dual P * ·) (nativeOuter_dual_diagonalExp (a ∘ selected)))
    exact (congrArg (berezin 2) he).symm.trans (physicalT3_berezin_nativeDual 2 (P * B))
  rw [hRaw, hH, map_smul, smul_eq_mul, ← hDual,
    physicalT3_nativeSlowBerezin_source_eq_outer_of_geometry F β ξ hT G S O cut r G.sites Esrc Asrc hGeo]

/-- The signed sourced identity on the matched native grid before
division by the terminal augmentation. It keeps the Fourier Jacobian,
the deleted determinant, and the two field factors in their complex
units. Neither selected eigenvalue enters a denominator. -/
theorem physicalT3_rgBerezin_source_eq_signedNativeStop_of_geometry
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    {V : JetKernel (movingNativeChart O).shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (h : PhysicalT3ReferenceHistory (movingNativeChart O) V u)
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member))
    (hD : O.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k = 1) :
    let A := movingNativeChart O
    let P := sourceFastSetup S.family S.member
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      (rgDressedFourierDispersion P) (mode 0) (mode 1)
    ΔD ≠ 0 →
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E X
    let z k := KernelChart.z (u k).1
    let Z := criticalComplexCumulativeNormalization z
    let q := physicalT3NativeMomentum G A
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let R i := localDispersion A.shell (G.grid i).1 (q i) - L i
    let χ j i := nativeAdaptedInfraredCutoff A j (q i)
    (∀ j ≤ J, ‖z j‖ ≤ 1 / 4) →
    (∀ j ≤ J, ∀ i, i ∉ Finset.univ.image selected → χ j i ≠ 0 →
      L i + R i / Z (j-1) ≠ 0 ∧ (1 + z j * (χ j i : ℂ)) * L i + R i / Z (j-1) ≠ 0) →
    (∀ j < J, ∀ i, i ∉ Finset.univ.image selected → χ (j+1) i ≠ 0 →
      L i ≠ 0 ∧ ‖R i / (Z j * L i)‖ ≤ 1 / 2) →
    let ZJ := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
    let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog G A z Z j i) -
      physicalT3NativeSelectedKineticResidual G A z Z J selected
    rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1 (torusFirstStepProjectSources T E X) =
      (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ *
        (ZJ^2)⁻¹ * (ZJ / (T.scale : ℂ))^2 * ΔD * Complex.exp kinetic *
          berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) := by
  classical
  intro A P mode ΔD hΔ UV z Z q L R χ hz hden hsmall ZJ kinetic
  have hRaw := physicalT3_rgBerezin_source_eq_nativeSlowReadout_of_geometry F β hβ ξ hξ hT
    G hy S O cut r hr E X hGeo hp hχ hD hbare hplateau hΔ
  have hStop := physicalT3_nativeSlowBerezin_eq_stopped_of_geometry G h hGeo UV hz hden hsmall
  have hζ (j : ℕ) (hj : j < J) : 1 + z (j+1) ≠ 0 :=
    norm_pos_iff.mp (by linarith [norm_one_add_ge (x := z (j+1)), hz (j+1) hj])
  have hDelete := physicalT3_nativeKineticDeletion_of_geometry hGeo z Z hζ
  have hZJ : ZJ = Z J := h.scalar_normalization J J le_rfl
  rw [hRaw, hStop, hDelete, hZJ]
  ring

end

end TiltedIsing.Impl.RG.Packet3

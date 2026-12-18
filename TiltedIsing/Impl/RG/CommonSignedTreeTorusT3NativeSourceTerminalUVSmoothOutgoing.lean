-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteImageFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVActiveReceiving
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedQuotientConvolution

/-! # Physical outgoing site lines with smooth receiving -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The smoothly received shell-zero emission from one original UV slot.
The original site line still sums its signed images at the intermediate
site. The smooth diagonal acts after that emission. -/
@[expose] noncomputable def physicalT3UVSmoothOutgoingVector
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (p : Fin (Fintype.card X[T]) × Fin 2) : GeneratorSpace G.modes :=
  let A := movingNativeChart O
  let μ (i : Fin G.modes) :=
    (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G A i) : ℂ) *
      (physicalTorusUVJetFactor G S O 0 i)⁻¹
  ∑ q : X[T], (∑' γ : Γ[T], physicalT3OuterSiteLine cut G.twist r p.2
      (o (rgBerezinCoordinateIndex T p.1)) (o q) γ) •
    ∑ w : Fin 2, physicalTorusFieldDiagonalScaling μ
      (physicalT3SiteGenerator G A ((if p.2 = 0 then jetWhiteLabel w else jetBlackLabel w,
        JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T q))

/-- The physical retained emission and its smooth representative agree on
every terminal test supported on the native shell-zero retained modes. -/
theorem physicalT3_uvSmoothOutgoingVector_eq_on_active
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (p : Fin (Fintype.card X[T]) × Fin 2)
    {m : ℕ} (I : Fin m ↪ Fin G.modes)
    (hSupport : ∀ i, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) (I i)) ≠ 0) :
    let active := finiteVolumeActiveModeProjection (Finset.univ.image I)
    active (physicalTorusUVRetainedSiteMap G S O cut r G.sites 0 (physicalTorusOuterWordVector p)) =
      active (physicalT3UVSmoothOutgoingVector G S O cut r o p) := by
  classical
  intro active
  let A := movingNativeChart O
  let D := physicalNativeShellChart A
  let d (i : Fin G.modes) := (physicalTorusUVJetFactor G S O 0 i)⁻¹
  let μ (i : Fin G.modes) := (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G A i) : ℂ) * d i
  let R := physicalTorusFieldDiagonalScaling d
  let M := physicalTorusFieldDiagonalScaling μ
  have hNative : active.comp (G.projection D 0) = active := by
    dsimp only [active, CoefficientRgSampledPhysicalGrid.projection]
    apply finiteVolumeActiveModeProjection_comp
    intro i hi
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSupport l⟩
  have hOuter : active.comp (G.projection O 0) = active := by
    calc
      _ = active.comp ((G.projection D 0).comp (G.projection O 0)) := by
        rw [← LinearMap.comp_assoc, hNative]
      _ = active := by rw [physicalT3_uvNativeProjection_comp_outer G O, hNative]
  have hMasks : active.comp ((G.projection D 0).comp (R.comp (G.projection O 0))) =
      active.comp R := by
    have hComm : R.comp (G.projection O 0) = (G.projection O 0).comp R :=
      uvDiagonal_comp_active_comm _ _
    rw [hComm]
    calc
      _ = ((active.comp (G.projection D 0)).comp (G.projection O 0)).comp R := by
        simp only [LinearMap.comp_assoc]
      _ = _ := by rw [hNative, hOuter]
  have hμ (i : Fin G.modes) (hi : i ∈ Finset.univ.image I) : μ i = d i := by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
    change (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) (I l)) : ℂ) * d (I l) = _
    rw [movingNativeChart_outer_plateau O 0 _ (hSupport l)]
    simp
  have hDiag : active.comp R = active.comp M := by
    apply uvGeneratorMap_ext
    · intro i
      change active (physicalTorusFieldDiagonalScaling d (blackVector i)) =
        active (physicalTorusFieldDiagonalScaling μ (blackVector i))
      rw [physicalTorusFieldDiagonalScaling_black, physicalTorusFieldDiagonalScaling_black,
        map_smul, map_smul]
      by_cases hi : i ∈ Finset.univ.image I <;>
        simp [active, hi, hμ, finiteVolumeActiveModeProjection_black]
    · intro i
      change active (physicalTorusFieldDiagonalScaling d (whiteVector i)) =
        active (physicalTorusFieldDiagonalScaling μ (whiteVector i))
      rw [physicalTorusFieldDiagonalScaling_white, physicalTorusFieldDiagonalScaling_white,
        map_smul, map_smul]
      by_cases hi : i ∈ Finset.univ.image I <;>
        simp [active, hi, hμ, finiteVolumeActiveModeProjection_white]
  rw [physicalT3_outerRetainedSiteMap_eq_postcompose,
    LinearMap.comp_apply, physicalT3_outerSiteMap_eq_signedSiteSum G O cut r G.sites p _ o (ho _) ho]
  simp only [LinearMap.comp_apply, map_sum, map_smul, physicalT3UVSmoothOutgoingVector]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  change (active.comp ((G.projection D 0).comp (R.comp (G.projection O 0)))) _ =
    ∑ w : Fin 2, (active.comp M) _
  rw [hMasks, hDiag, map_sum]

/-- For a receiving label of the emitted colour, the actual signed
outgoing line and the smooth grid multiplier spend the product of their
weighted masses. The estimate retains the original Fourier units. -/
theorem physicalT3_uvSmoothOutgoingVector_weightedMass_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (p : Fin (Fintype.card X[T]) × Fin 2)
    (w : Fin 2) {a : ℝ} (ha : 0 ≤ a) :
    let l := if p.2 = 0 then jetWhiteLabel w else jetBlackLabel w
    let z := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T p.1)
    let f (x : Q[T]) := physicalT3AssignedSiteReadout G
      (physicalT3UVSmoothOutgoingVector G S O cut r o p) l (x + z)
    let g (x : Q[T]) := ∑' γ : Γ[T], physicalT3OuterSiteLine cut G.twist r p.2
      (o (rgBerezinCoordinateIndex T p.1)) (o ((torusFirstStepModeQuotientEquiv T).symm (x+z))) γ
    let m (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p w)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) w q)
    firstStepTorusWeightedNorm Γ[T] a f ≤
      firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist m) *
        firstStepTorusWeightedNorm Γ[T] a g := by
  classical
  intro l z f g m
  let label (v : Fin 2) := if p.2 = 0 then jetWhiteLabel v else jetBlackLabel v
  let A := movingNativeChart O
  let μ (i : Fin G.modes) :=
    (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G A i) : ℂ) *
      (physicalTorusUVJetFactor G S O 0 i)⁻¹
  let R (v : Fin 2) (q : Q[T]) :=
    physicalTorusFieldDiagonalScaling μ (physicalT3SiteGenerator G A ((label v, JetMultiIndex.zero), q))
  let b (x : Q[T]) := physicalT3AssignedSiteReadout G (R w 0) l x
  have hlabel (v : Fin 2) : infraredLabelFlavor (label v) = v := by
    by_cases hc : p.2 = 0
    · simp only [label, hc, ite_true]
      fin_cases v <;> rfl
    · simp only [label, hc, ite_false]
      fin_cases v <;> rfl
  have hread (x q : Q[T]) : physicalT3AssignedSiteReadout G (∑ v, R v q) l (x+z) =
      b (x+z-q) := by
    have hsum := physicalT3AssignedSiteReadout_sum_smul G (Finset.univ : Finset (Fin 2))
      (fun _ => 1) (fun v => R v q) l (x+z)
    rw [show physicalT3AssignedSiteReadout G (∑ v, R v q) l (x+z) =
        ∑ v, physicalT3AssignedSiteReadout G (R v q) l (x+z) from
      by simpa only [one_smul, one_mul] using hsum]
    rw [Finset.sum_eq_single w]
    · simp only [R, b, physicalT3_uvSmoothSiteReadout_eq_fourier, show label w = l from rfl,
        ite_true, zero_sub, neg_sub]
    · intro v _ hv
      have hneq : l ≠ label v := by
        intro h
        apply hv
        simpa only [show l = label w from rfl, hlabel] using (congrArg infraredLabelFlavor h).symm
      simp only [R, physicalT3_uvSmoothSiteReadout_eq_fourier, ite_eq_right hneq]
    · simp
  have hf (x : Q[T]) : f x = ∑ y : Q[T], b (x-y) * g y := by
    let e : Q[T] ≃ X[T] :=
      (Equiv.addRight z).trans (torusFirstStepModeQuotientEquiv T).symm.toEquiv
    simp only [f, physicalT3UVSmoothOutgoingVector, physicalT3AssignedSiteReadout_sum_smul]
    change (∑ q : X[T], _ * physicalT3AssignedSiteReadout G
      (∑ v, R v (torusFirstStepModeQuotientEquiv T q)) l (x+z)) = _
    simp only [hread]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro y _
    have he : torusFirstStepModeQuotientEquiv T (e y) = y+z := by
      simp [e]
    rw [he, add_sub_add_right_eq_sub]
    exact mul_comm _ _
  have hb : firstStepTorusWeightedNorm Γ[T] a b =
      firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist m) := by
    have h := physicalT3_uvSmoothSiteReadout_weightedMass_eq_periodicRow G S O hO l 0 a
    simpa only [add_zero, b, R, show label w = l from rfl,
      show infraredLabelFlavor l = w from hlabel w] using h
  rw [← hb]
  simp only [firstStepTorusWeightedNorm, hf]
  exact PhysicalT3Successor.uvFiniteQuotientConv_weightedMass_le
    (PhysicalT3Successor.uvQuotientSpatialWeight Γ[T] a) (fun _ => Real.exp_nonneg _)
    (PhysicalT3Successor.uvQuotientSpatialWeight_add_le Γ[T] ha) b g

end TiltedIsing.Impl.RG.Packet3

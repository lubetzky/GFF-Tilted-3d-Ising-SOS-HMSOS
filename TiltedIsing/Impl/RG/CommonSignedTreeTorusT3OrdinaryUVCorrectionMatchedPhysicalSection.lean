-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CanonicalShortWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeReceivingSplit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSamplerQuotient

/-! # The physical root and receiving test of the common finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T

/-- The same shortest representative serves every site of a primitive
window based at the chosen physical pin. -/
@[expose] noncomputable def physicalT3UVMatchedSiteLift (T : RGTorusShape) (root : HexCoord)
    (x : X[T]) : HexCoord :=
  torusFirstStepModeCoordinates.symm
    (physicalT3CanonicalWindowLeg T (torusFirstStepModeCoordinates root)
      ((jetBlackLabel 0, JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T x)).2

/-- The root-based site lift is a section of the native quotient. -/
theorem physicalT3_uvMatchedSiteLift_project (T : RGTorusShape) (root : HexCoord) (x : X[T]) :
    (physicalT3UVMatchedSiteLift T root x : X[T]) = x := by
  apply (torusFirstStepModeQuotientEquiv T).injective
  rw [torusFirstStepModeQuotientEquiv_mk]
  simp only [physicalT3UVMatchedSiteLift, AddEquiv.apply_symm_apply]
  exact congrArg Prod.snd (physicalT3CanonicalWindowLeg_project T (torusFirstStepModeCoordinates root)
    ((jetBlackLabel 0, JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T x))

/-- Every site strictly inside the pinned quarter-systole window is
recovered by the same section, for both colours and for every primitive
on that window. -/
theorem physicalT3_uvMatchedSiteLift_eq_of_short (T : RGTorusShape) (root x : HexCoord)
    (hs : momentumNorm (rgIntegerDisplacement (x - root)) < vacuumTreeSystole T / 4) :
    physicalT3UVMatchedSiteLift T root (x : X[T]) = x := by
  let R := torusFirstStepModeCoordinates
  let l : JetLeg × Pt := ((jetBlackLabel 0, JetMultiIndex.zero), R x)
  have h := physicalT3CanonicalWindowLeg_of_short T (R root) l (by
    change momentumNorm (rgIntegerDisplacement (R.symm (R x - R root))) < _
    rwa [← map_sub, AddEquiv.symm_apply_apply])
  unfold physicalT3UVMatchedSiteLift
  rw [torusFirstStepModeQuotientEquiv_mk]
  have hpos := congrArg Prod.snd h
  change (physicalT3CanonicalWindowLeg T (R root)
    ((jetBlackLabel 0, JetMultiIndex.zero), (R x : Q[T]))).2 = R x at hpos
  rw [hpos, AddEquiv.symm_apply_apply]

/-- The matched finite section uses the original quotient indices and
can use one site coordinate for both colours. -/
theorem physicalT3_uvMatchedSiteLift_exists_siteCoords (T : RGTorusShape) (root : HexCoord) :
    ∃ (n : ℕ) (s : Fin n → Pt) (loc : HexVertex → Fin n),
      ∀ q : X[T], ∀ b : Bool,
        s (loc (physicalT3UVMatchedSiteLift T root q, b)) =
          torusFirstStepModeCoordinates (physicalT3UVMatchedSiteLift T root q) := by
  let e := rgBerezinCoordinateIndex T
  let o := physicalT3UVMatchedSiteLift T root
  refine ⟨Fintype.card X[T], torusFirstStepModeCoordinates ∘ o ∘ e,
    fun x => e.symm (x.1 : X[T]), fun q _ => ?_⟩
  simp only [Function.comp_apply, Equiv.apply_symm_apply, o, physicalT3_uvMatchedSiteLift_project]

/-- The native receiving split tested at the original ordered
word is the independent plane wave test after restoring the two
absolute site phases. The sample window may depend on the history. -/
theorem physicalT3_uvQuadraticReceivingSplit_mul_phase_eq_planeWaves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (root z : Pt) (y : Fin 2 → Q[T]) (W : Finset Pt) :
    let τ := G.flavorTwist (physicalNativeShellChart A)
    let phase := ∏ i, absoluteSitePhase τ (α i) ((![0,z] : Fin 2 → Pt) i + root)
    phase * physicalT3UVQuadraticReceivingSplit G A ζ α root z y W =
      ∑ χ : ↥(physicalT3UVReceivingModes G A 1 ζ α y),
        singletonReceivingMultiplier G A 1 ζ α χ.val y *
          jetTranslatedJetProduct (physicalT3UVReceivingPlaneWave G A 1 ζ α y χ)
            (fun _ => JetMultiIndex.zero) ⟨(root.1 : ℝ), (root.2 : ℝ)⟩ ![0,z] := by
  intro τ phase
  let b : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
  have hb : (∑ i, (b i).order) < 2 := by simp [b, JetMultiIndex.order, JetMultiIndex.zero]
  have hphase : phase ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => absoluteSitePhase_ne_zero τ (α i) _
  rw [← physicalT3_uvReceivingProbe_eq_planeWaves G A 1 ζ α root z y b]
  unfold physicalT3UVQuadraticReceivingSplit
  change phase * (phase⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ hphase, one_mul,
    physicalT3_ordinaryQuadraticPrimitive_receiving_eq_local_add_sample G A 1 ζ α b hb root z y W]

end TiltedIsing.Impl.RG.Packet3

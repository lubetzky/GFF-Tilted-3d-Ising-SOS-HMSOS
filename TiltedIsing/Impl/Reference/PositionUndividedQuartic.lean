-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUndividedKinetic
public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticLimit
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # The native ordinary quartic as a signed series of untrimmed rows -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

private theorem quarticSupport_neutral (c L T : ℝ)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes c L) (z : ℝ × ℝ) :
    (∏ l ∈ packet7C3QuarticSupport c L (0,0) h,
      nativeCenteredRetainedTranslation c L T z l) = 1 := by
  classical
  let A := irEquiv c L (⟨(0,0),h⟩,1)
  let B := irEquiv c L (⟨(0,0),h⟩,-1)
  have hAB : A ≠ B := fun e =>
    (by decide : (1 : ℤˣ) ≠ -1) (congrArg Prod.snd ((irEquiv c L).injective e))
  let pair (p : Fin (irDim c L)) : Finset (Fin (4*irDim c L)) :=
    {phiIdx p true, phiIdx p false}
  have hd : Disjoint (pair A) (pair B) := by
    simp [pair, Finset.disjoint_insert_right, phiIdx_inj, hAB.symm]
  have he : packet7C3QuarticSupport c L (0,0) h = pair A ∪ pair B := by
    ext x
    simp only [packet7C3QuarticSupport, A, B, pair, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [he, Finset.prod_union hd, nativeCenteredRetainedTranslation_phiPair_neutral,
    nativeCenteredRetainedTranslation_phiPair_neutral, one_mul]

/-- Before the outgoing field division, the native quartic mesh has
the signed ordered-tuple expansion given by the untrimmed undivided
position rows. The comparison takes place on the actual receiving mask. -/
theorem selectedPositionOrdinaryQuarticTest_hasSum_untrimmedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (_hDirs : ∀ n i k, (labels.directions n i k).length ≤ 2)
    (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation]
    (_hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight
      (packet7C3Parameters (packet7C3SelectedChart P i)) packet7C3UVProfile
      (packet7InitialRadius (packet7C3SelectedChart P i)) packet7Gaussian g L N) ≠ 0)
    (_hIR : ∀ k < j, nativeReceivingVacuum (packet7C3SelectedChart P i) g L k ≠ 0)
    (hMode : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius (packet7C3SelectedChart P i)) L)
    (hLow : ∀ w : ℤˣ, irEquiv _ L (⟨(0,0),hMode⟩,w) ∈
      lowShellModes (packet7InitialRadius (packet7C3SelectedChart P i)) L j) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let Pm := packet7C3Parameters D
    let T := c/2*L
    let V := gmt20NativePotential Pm packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput Pm c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * Pm.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
      (substitute A) n)‖) →
    (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, ((r+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, packet7C3QuarticLogReadout c L (nativeSuccessorPairedJetWord c L T a
          (nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
            (fun l => labels.colors _ (p l)) k).colors
          ((nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
            (fun l => labels.colors _ (p l)) k).directions fun l => labels.directions _ (p l))
          (nativePositionUndividedTupleRow labels D g j L U p k)))
      (packet7C3QuarticLogReadout c L (V (j+1) L)) := by
  classical
  intro D c Pm T V A Q b a Y hVac hYs hY
  let u := packet7C3QuarticSupport c L (0,0) hMode
  have hcard : u.card = 4 := packet7C3QuarticSupport_card c L (0,0) hMode
  have hu : u.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  have hCoord (X : Alg (irDim c L)) :
      packet7C3QuarticLogReadout c L X = (L : ℂ)^6 * b.coord u X := by
    unfold packet7C3QuarticLogReadout
    rw [dite_eq_left hMode, LinearMap.smul_apply, smul_eq_mul]
    have he : (packet7C3OccupiedQuarticSupport c L hMode).map (phiEmb _) = u :=
      quadSet_map _ _
    rw [he]
  have hX : scalarPart (substitute A) = 0 :=
    scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j _hUV _hIR
  obtain ⟨_, hLog⟩ := stepLog_coord_hasSum_of_vacuumLog
    (nativeReceivingCovariance D g L j) hX (parityMap_split_nativeReceivingExponent D g L j) hVac
  have hV : V (j+1) L = logNormalized ((partialWick (nativeReceivingCovariance D g L j))
      (expTrunc (substitute A))) := by
    simp only [V, gmt20NativePotential, nativeReceivingCovariance, A, nativeStepRatio]
    rfl
  have hRaw : HasSum (fun r => packet7C3QuarticLogReadout c L
      (stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute A) (r+1)))
      (packet7C3QuarticLogReadout c L (V (j+1) L)) := by
    simpa only [hCoord, hV] using (hLog u hu).mul_left ((L : ℂ)^6)
  have hMask := selectedOrdinaryQuarticLogReadout_lowModeProjection c L j hMode hLow
  refine hRaw.congr_fun fun r => ?_
  rw [← (nativePositionOrdinaryCumulantRead_hasSum labels D g j L U r hYs hY _ hMask).tsum_eq]
  apply tsum_congr
  intro p
  have hOne : b.coord u 1 = 0 := by
    rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Finset.nonempty_iff_ne_empty.mp hu)]
  let keep : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val := Fin.elim0
  have hTuple := selectedPositionTorusConnectedTuple_coord_eq_cumulant P i g j hz hL
    (fun l => labels.even _ (p l)) (fun l => labels.colors _ (p l))
    (fun l => labels.directions _ (p l)) (fun l k => _hDirs _ _ k) keep
    (fun l => U _ (p l)) u hOne (quarticSupport_neutral c L T hMode)
  simp only [nativePositionTupleCumulantRead, hCoord, ite_true,
    nativePositionTupleSector_zero, one_pow, Finset.prod_const_one, mul_one,
    ← Finset.mul_sum, nativePositionUndividedTupleRow]
  rw [hTuple]
  ring

end TiltedIsing.Impl.Reference.Packet7R1

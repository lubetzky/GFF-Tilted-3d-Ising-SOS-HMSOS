-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeRootedRead
import Mathlib.Tactic

/-! # Summing a moving marked order on the native receiving mask -/

public section

open MeasureTheory PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Sum the exact signed subset reads over the incoming tuples of a
single shell order. The receiving mask uses the complex native
covariance, and field division is applied only at the marked root. -/
theorem selectedNativeTransferRootedOrder_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [∀ m v, IsFiniteMeasure (U m v).variation]
    (hDirs : ∀ m v l, (labels.directions m v l).length ≤ 2)
    (r : ℕ) (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    let Y (m : Fin 2) (v : I m) :=
      finiteWindowTransferWord w (labels.colors m v) (labels.directions m v) (fun _ => n) (U m v)
    let d k : ℂ := if nativePositionTupleSector 1 (r := r) k = 0 then 1 else (nativeDivisor D g j)⁻¹
    let tested (p : NativePositionShellTuple I 1 r)
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k)) (fun k => labels.colors _ (p k))) :=
      let dirs k := labels.directions _ (p k)
      let ν := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
        (fun k => U _ (p k)) d 1
      read (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) ν)
    ∀ (x : Alg (irDim c L)), parityMap _ x = x →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      finiteWindowTransferCharacter T z n) →
    (∀ Z, read (Q Z) = read Z) →
    (∀ m v, HasSum (fun l => (basis _).coord v (Q (Y m l)))
      ((basis _).coord v (Q (if m = 0 then A else x)))) →
    HasSum (fun p => ∑ K, tested p K)
      (read (coeff r (markedStepLogSeries (partialWick C) (substitute A)
        (substitute (rescaleEven (nativeDivisor D g j)⁻¹ x))))) := by
  classical
  intro D c T w read Q C V A Y d tested x hx hConserve hMask hRows
  have hOrd v := hRows (0 : Fin 2) v
  have hMarked v := hRows (1 : Fin 2) v
  simp only [ite_true] at hOrd
  simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at hMarked
  have h := nativeMarkedOrder_hasSum_of_maskedRows_of_even D g L j r x hx (Y 0) (Y 1)
    (fun v => (hOrd v).summable.norm) hOrd (fun v => (hMarked v).summable.norm) hMarked read hMask
  let e := nativePositionRootedTupleEquiv (I := I) 1 r
  refine (e.symm.hasSum_iff.mpr h).congr_fun fun p => ?_
  exact selectedNativeTransferRootedTuple_coord_eq_cumulant P i g j hz hL labels U
    hDirs r p n u hu hConserve

/-- The rooted order reads sum to the actual moving native transfer
on a nonempty receiving coordinate, under the vacuum log budget. -/
theorem selectedNativeTransferRootedSeries_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [∀ m v, IsFiniteMeasure (U m v).variation]
    (hDirs : ∀ m v l, (labels.directions m v l).length ≤ 2)
    (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    let Y (m : Fin 2) (v : I m) :=
      finiteWindowTransferWord w (labels.colors m v) (labels.directions m v) (fun _ => n) (U m v)
    let tested (r : ℕ) (p : NativePositionShellTuple I 1 r)
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k)) (fun k => labels.colors _ (p k))) :=
      let dirs k := labels.directions _ (p k)
      let d k : ℂ := if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹
      let ν := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
        (fun k => U _ (p k)) d 1
      read (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) ν)
    ∀ (x : Alg (irDim c L)), parityMap _ x = x →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      finiteWindowTransferCharacter T z n) →
    (∀ Z, read (Q Z) = read Z) →
    (∀ m v, HasSum (fun l => (basis _).coord v (Q (Y m l)))
      ((basis _).coord v (Q (if m = 0 then A else x)))) →
    (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
    Summable (fun t => ‖scalarPart (stepLogCoefficient C (substitute A) t)‖) →
    HasSum (fun r => ∑' p, ∑ K, tested r p K) (read (nativeReceivingTransfer D g L j x)) := by
  intro D c T w read Q C V A Y tested x hx hConserve hMask hRows hUV hIR hVac
  have hTransfer := nativeTransfer_coord_hasSum_of_vacuumLog D g L j x hUV hIR hVac u hu
  refine hTransfer.congr_fun fun r => ?_
  exact (selectedNativeTransferRootedOrder_hasSum P i g j hz hL labels U
    hDirs r n u hu x hx hConserve hMask hRows).tsum_eq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

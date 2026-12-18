-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeTupleDivision
public import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

/-! # Rooted marked orders with a moving Fourier transfer -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Positive retained subsets of one ordered marked tuple give its
rooted cumulant at the native field division. The ordinary slots use
the empty transfer profile and the root uses the prescribed transfer. -/
theorem selectedNativeTransferRootedTuple_coord_eq_cumulant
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
    (r : ℕ) (p : NativePositionShellTuple I 1 r) (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let β k := labels.colors _ (p k)
    let dirs k := labels.directions _ (p k)
    let d k : ℂ := if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹
    let ν (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k)) β) :=
      K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
        (fun k => U _ (p k)) d 1
    let Y (m : Fin 2) (v : I m) :=
      finiteWindowTransferWord w (labels.colors m v) (labels.directions m v) (fun _ => n) (U m v)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      finiteWindowTransferCharacter T z n) →
    (∑ K, read (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) (ν K))) =
      (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun k => splitAlg (substitute (Fin.cons (α := fun _ => Alg (irDim c L))
          (rescaleEven (nativeDivisor D g j)⁻¹ (Y 1 (p 0))) (Y 0 ∘ Fin.tail p) k))))) := by
  classical
  intro D c T w read β dirs d ν Y hConserve
  let e := nativePositionRetainedSubsetSlotsEquiv (fun k => labels.even _ (p k)) β
  let F (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k)) β) :=
    read (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) (ν K))
  change (∑ K, F K) = _
  rw [← e.sum_comp F]
  have hOne (X : Alg (irDim c L)) : rescaleEven 1 X = X := by
    refine (basis _).ext_elem fun v => ?_
    change (basis _).coord v (rescaleEven 1 X) = (basis _).coord v X
    rw [coord_rescaleEven, one_pow, one_mul]
  have h := selectedNativeTransferTuple_divided_coord_eq_cumulant P i g j hz hL (m := 1)
    (fun k => labels.even _ (p k)) β dirs (fun k => hDirs _ (p k))
    (Equiv.ofBijective _ (nativePositionTupleSource_bijective 1 r)) (fun _ => n) (fun k => U _ (p k)) d u hu
    (fun z => by rw [Fin.prod_univ_one]; exact hConserve z)
  have hInput (k : Fin (r+1)) :
      rescaleEven (d k) (Y _ (p k)) =
        Fin.cons (α := fun _ => Alg (irDim c L))
          (rescaleEven (nativeDivisor D g j)⁻¹ (Y 1 (p 0))) (Y 0 ∘ Fin.tail p) k := by
    refine Fin.cases ?_ (fun a => ?_) k
    · simp [d, nativePositionTupleSector]
    · change rescaleEven 1 (Y 0 (p a.succ)) = Y 0 (p a.succ)
      exact hOne _
  have hTerm : (fun k => rescaleEven (d k) (Y _ (p k))) = _ := funext hInput
  have hTermRead := congrArg (fun K : Fin (r+1) → Alg (irDim c L) =>
    (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun k => splitAlg (substitute (K k)))))) hTerm
  exact h.trans hTermRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

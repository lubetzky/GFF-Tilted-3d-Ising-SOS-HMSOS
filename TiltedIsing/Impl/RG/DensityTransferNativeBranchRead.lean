-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeCarry
public import TiltedIsing.Impl.RG.DensityTransferNativeFullSubset
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import Mathlib.Tactic

/-! # The uncontracted contribution of a moving rooted tuple -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- An uncontracted retained subset contributes zero at positive rooted
order, where every connected history needs at least one contraction. -/
theorem nativeTransferRootedSubset_coord_eq_zero_of_pairs_lt
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (w : Window)
    (g : ℂ) (j r : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : NativePositionWords labels) (p : NativePositionShellTuple I 1 r)
    (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) (hK : K.pairs < r)
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let dirs := fun k => labels.directions _ (p k)
    let d (k : Fin (r+1)) :=
      if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else (nativeDivisor w.D g j)⁻¹
    let raw := K.coefficient (nativePositionShellGeometryT w.D g j w.L) 0 dirs nativePositionTupleSource
      (fun k => U _ (p k)) d 1
    (basis _).coord u (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) raw) = 0 := by
  intro dirs d raw
  have h := K.coefficient_eq_zero_of_pairs_lt hK
    (nativePositionShellGeometryT w.D g j w.L) 0 dirs nativePositionTupleSource (fun k => U _ (p k)) d 1
  rw [show raw = 0 from h, finiteWindowTransferWord_coord]
  let T := packet7InitialRadius w.D / 2 * w.L
  let : IsFiniteMeasure
      (0 : VectorMeasure ((Fin K.degree ⊕ Fin 1) → ℝ × ℝ) ℂ).variation := by
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hz : referenceUV_restoreCoefficient T
      (0 : VectorMeasure ((Fin K.degree ⊕ Fin 1) → ℝ × ℝ) ℂ) = 0 := by
    simpa only [zero_smul] using referenceUV_restoreCoefficient_smul T (0 : ℂ)
      (0 : VectorMeasure ((Fin K.degree ⊕ Fin 1) → ℝ × ℝ) ℂ)
  rw [hz, VectorMeasure.integral_zero_vectorMeasure]

/-- For the unary rooted tuple the uncontracted term is precisely the
moving incoming word multiplied by its field divisor factor. -/
theorem selectedNativeTransferFullRootSubset_divided_coord_eq_input
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (p : NativePositionShellTuple I 1 0) [∀ k, IsFiniteMeasure (U _ (p k)).variation]
    (hDirs : ∀ k l, (labels.directions _ (p k) l).length ≤ 2)
    (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) (hK : K.pairs = 0)
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let dirs := fun k => labels.directions _ (p k)
    let d (k : Fin 1) :=
      if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let raw := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
      (fun k => U _ (p k)) d 1
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    read (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) raw) =
      (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 (p 0)/2) *
        read (finiteWindowTransferWord w (labels.colors 1 (p 0)) (labels.directions 1 (p 0))
          (fun _ => n) (U 1 (p 0))) := by
  intro D c T w read dirs d raw hConserve
  let G := nativePositionShellGeometryT D g j L
  let base := K.coefficient G 0 dirs nativePositionTupleSource (fun k => U _ (p k)) (fun _ => 1) 1
  let ζ := (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 (p 0)/2)
  obtain ⟨_, κ₀, _, hκ₀, hMass⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  let : IsFiniteMeasure base.variation :=
    ((hMass i g j hz hL 0 le_rfl hκ₀.le K 0 dirs hDirs (fun k => labels.even _ (p k))
      nativePositionTupleSource (fun _ => 1) 1).1 (fun k => U _ (p k))).1
  have hFactor : (∏ k : Fin 1, d k^(labels.degree _ (p k)/2)) = ζ := by
    simp [Fin.prod_univ_one, d, nativePositionTupleSector, ζ]
  have hRaw : raw = ζ • base := by
    simpa only [one_mul, hFactor] using
      K.coefficient_eq_smul_unit G 0 dirs nativePositionTupleSource (fun k => U _ (p k)) d 1
  rw [hRaw]
  exact (finiteWindowTransferWord_coord_smul w K.colors (K.directions dirs) (fun _ => n) base ζ u).trans
    (congrArg (ζ * ·) (selectedNativeTransferFullRootSubset_coord_eq_input P i g j hz hL
      labels U p hDirs K hK n u hConserve))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

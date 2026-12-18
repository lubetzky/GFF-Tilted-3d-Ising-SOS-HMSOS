-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesCarrierBridge
public import TiltedIsing.Impl.RG.TorusFirstTreesActualConvolution
public import TiltedIsing.Impl.RG.TorusFirstStepQuadraticBridge
public import TiltedIsing.Impl.RG.TorusFirstTreesPatternOccurrences
import Mathlib.Tactic

/-! # Actual occurrence coefficients in torus Fourier coordinates

This module unfolds the Grassmann site-to-mode map on one field occurrence.  Its black and
white coordinate formulas are the Fourier coefficients of the actual quotient-site impulse
kernels; the white formula retains the source gauge and its dual-transform normalization.  These
are the occurrence coefficients entering the exterior-word expansion of each reduced node
(the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge

noncomputable section

/-- Spatial impulse kernel for one actual black site occurrence, expressed in the transformed
quotient coordinates used by the source Fourier basis. -/
@[expose] noncomputable def torusFirstTreesBlackOccurrenceSpatialKernel
    {T : RGTorusShape} (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ :=
  fun q => if torusFirstStepBlackModeIndex T q = i then 1 else 0

/-- Spatial impulse kernel for one actual white site occurrence.  The shifted white-site
coordinate already removes the frozen orientation-2 displacement, as in the actual Grassmann
Fourier map. -/
@[expose] noncomputable def torusFirstTreesWhiteOccurrenceSpatialKernel
    {T : RGTorusShape} (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ :=
  fun q => if torusFirstStepWhiteModeIndex T q = i then 1 else 0

/-- Fourier coordinates of a black site impulse are exactly its actual shifted-character
coefficients. -/
theorem torusFirstTrees_blackOccurrenceFourierCoefficient
    {T : RGTorusShape}
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (torusFirstStepBlackFourierCoordinates T (fun j => if j = i then 1 else 0))
        (torusFirstStepCharacterModeIndex T η) =
      torusFirstTreesSpatialFourierCoefficient
        (torusFirstTreesBlackOccurrenceSpatialKernel i) η := by
  classical
  have hvec : (fun q => (fun j => if j = i then 1 else 0)
        (torusFirstStepBlackModeIndex T q)) =
      torusFirstTreesBlackOccurrenceSpatialKernel i := by
    funext q
    rfl
  have hfun := congrArg (fun f => torusFirstStepModeFourierEquiv T f η) hvec
  have hcoord : (torusFirstStepBlackFourierCoordinates T
        (fun j => if j = i then 1 else 0))
        (torusFirstStepCharacterModeIndex T η) =
      torusFirstStepModeFourierEquiv T
        (torusFirstTreesBlackOccurrenceSpatialKernel i) η := by
    simpa [torusFirstStepBlackFourierCoordinates, torusFirstStepFunctionReindex] using hfun
  rw [hcoord]
  have hmode : torusFirstStepModeFourierEquiv T
      (torusFirstTreesBlackOccurrenceSpatialKernel i) η =
        ((rgBerezinModeFourierBasis (T := T)).repr
          (torusFirstTreesBlackOccurrenceSpatialKernel i)) η := by
    simp [torusFirstStepModeFourierEquiv, torusFirstStepFinsuppFunctionEquiv]
  rw [hmode]
  exact rgBerezinModeFourierBasis_repr_eq_spatialFourierCoefficient _ _

/-- Fourier coordinates of a white site impulse are the actual dual Fourier coefficients. -/
theorem torusFirstTrees_whiteOccurrenceDualFourierCoefficient
    {T : RGTorusShape}
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (torusFirstStepWhiteFourierCoordinatesBase T (fun j => if j = i then 1 else 0))
        (torusFirstStepCharacterModeIndex T η) =
      torusFirstStepModeFourierDualEquiv T
        (torusFirstTreesWhiteOccurrenceSpatialKernel i) η := by
  classical
  have hvec : (fun q => (fun j => if j = i then 1 else 0)
        (torusFirstStepWhiteModeIndex T q)) =
      torusFirstTreesWhiteOccurrenceSpatialKernel i := by
    funext q
    rfl
  have hfun := congrArg (fun f => torusFirstStepModeFourierDualEquiv T f η) hvec
  have hcoord : (torusFirstStepWhiteFourierCoordinatesBase T
        (fun j => if j = i then 1 else 0))
        (torusFirstStepCharacterModeIndex T η) =
      torusFirstStepModeFourierDualEquiv T
        (torusFirstTreesWhiteOccurrenceSpatialKernel i) η := by
    simpa [torusFirstStepWhiteFourierCoordinatesBase,
      torusFirstStepFunctionReindex] using hfun
  exact hcoord

/-- The actual black Grassmann generator, after the site-to-mode change of variables, has at
each mode the Fourier coefficient of its spatial occurrence kernel.  This unfolds the full
colorwise Grassmann equivalence, not just an abstract scalar Fourier basis. -/
theorem torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient
    {T : RGTorusShape} (y : Fin 3 → ℂ)
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (((torusFirstStepGeneratorColorEquiv
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      ((torusFirstStepActualGrassmannFourierEquiv T y) (blackVector i))).1
        (torusFirstStepCharacterModeIndex T η)) =
      torusFirstTreesSpatialFourierCoefficient
        (torusFirstTreesBlackOccurrenceSpatialKernel i) η := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hsingle : (Pi.single i (1 : ℂ) : Fin n → ℂ) =
      (fun j => if j = i then 1 else 0) := by
    funext j
    simp [Pi.single_apply]
  have hcolor :
      ((torusFirstStepGeneratorColorEquiv
        n)
        ((torusFirstStepActualGrassmannFourierEquiv T y) (blackVector i))).1 =
      torusFirstStepBlackFourierCoordinates T (fun j => if j = i then 1 else 0) := by
    have hmap := congrArg (fun f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n =>
        f (blackVector i)) (torusFirstStepActualGrassmannFourierEquiv_eq_colorwise y)
    have hproj := congrArg (fun v : GeneratorSpace n =>
        (torusFirstStepGeneratorColorEquiv n v).1) hmap
    have hcolorMap :
        ((torusFirstStepGeneratorColorEquiv n)
          ((torusFirstStepColorwiseGeneratorMap
            (torusFirstStepBlackFourierCoordinates T).toLinearMap
            (torusFirstStepWhiteFourierCoordinates T y).toLinearMap)
              (blackVector i))).1 =
          torusFirstStepBlackFourierCoordinates T (Pi.single i 1) := by
      have hblack := torusFirstStepColorwiseGeneratorMap_black
        (torusFirstStepBlackFourierCoordinates T).toLinearMap
        (torusFirstStepWhiteFourierCoordinates T y).toLinearMap i
      have hblack' :
          torusFirstStepColorwiseGeneratorMap
            (torusFirstStepBlackFourierCoordinates T).toLinearMap
            (torusFirstStepWhiteFourierCoordinates T y).toLinearMap
            (blackVector i) =
          fun j => if h : j.val < n then
            torusFirstStepBlackFourierCoordinates T (Pi.single i 1) ⟨j.val, h⟩ else 0 := by
        simpa [blackVector, n] using hblack
      have hproj' := congrArg (fun v : GeneratorSpace n =>
        (torusFirstStepGeneratorColorEquiv n v).1) hblack'
      simpa [torusFirstStepGeneratorColorEquiv] using hproj'
    calc
      _ = ((torusFirstStepGeneratorColorEquiv n)
          ((torusFirstStepColorwiseGeneratorMap
            (torusFirstStepBlackFourierCoordinates T).toLinearMap
            (torusFirstStepWhiteFourierCoordinates T y).toLinearMap)
              (blackVector i))).1 := hproj
      _ = torusFirstStepBlackFourierCoordinates T (Pi.single i 1) := hcolorMap
      _ = torusFirstStepBlackFourierCoordinates T (fun j => if j = i then 1 else 0) := by
        rw [hsingle]
  rw [hcolor, torusFirstTrees_blackOccurrenceFourierCoefficient]

/-- The actual white Grassmann generator carries the dual Fourier coefficient and the source
unitary gauge factor.  Its spatial impulse is in the shifted white coordinate carrier. -/
theorem torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient
    {T : RGTorusShape} (y : Fin 3 → ℂ)
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (((torusFirstStepGeneratorColorEquiv
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      ((torusFirstStepActualGrassmannFourierEquiv T y) (whiteVector i))).2
        (torusFirstStepCharacterModeIndex T η)) =
      torusFirstStepModeGauge y *
        torusFirstStepModeFourierDualEquiv T
          (torusFirstTreesWhiteOccurrenceSpatialKernel i) η := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hsingle : (Pi.single i (1 : ℂ) : Fin n → ℂ) =
      (fun j => if j = i then 1 else 0) := by
    funext j
    simp [Pi.single_apply]
  have hcolor :
      ((torusFirstStepGeneratorColorEquiv
        n)
        ((torusFirstStepActualGrassmannFourierEquiv T y) (whiteVector i))).2 =
      torusFirstStepWhiteFourierCoordinates T y (fun j => if j = i then 1 else 0) := by
    have hmap := congrArg (fun f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n =>
        f (whiteVector i)) (torusFirstStepActualGrassmannFourierEquiv_eq_colorwise y)
    have hproj := congrArg (fun v : GeneratorSpace n =>
        (torusFirstStepGeneratorColorEquiv n v).2) hmap
    have hcolorMap :
        ((torusFirstStepGeneratorColorEquiv n)
          ((torusFirstStepColorwiseGeneratorMap
            (torusFirstStepBlackFourierCoordinates T).toLinearMap
            (torusFirstStepWhiteFourierCoordinates T y).toLinearMap)
              (whiteVector i))).2 =
          torusFirstStepWhiteFourierCoordinates T y (Pi.single i 1) := by
      have hwhite := torusFirstStepColorwiseGeneratorMap_white
        (torusFirstStepBlackFourierCoordinates T).toLinearMap
        (torusFirstStepWhiteFourierCoordinates T y).toLinearMap i
      have hwhite' :
          torusFirstStepColorwiseGeneratorMap
            (torusFirstStepBlackFourierCoordinates T).toLinearMap
            (torusFirstStepWhiteFourierCoordinates T y).toLinearMap
            (whiteVector i) =
          fun j => if h : j.val < n then 0 else
            torusFirstStepWhiteFourierCoordinates T y (Pi.single i 1)
              ⟨j.val - n, by omega⟩ := by
        simpa [whiteVector, n] using hwhite
      have hproj' := congrArg (fun v : GeneratorSpace n =>
        (torusFirstStepGeneratorColorEquiv n v).2) hwhite'
      simpa [torusFirstStepGeneratorColorEquiv] using hproj'
    calc
      _ = ((torusFirstStepGeneratorColorEquiv n)
          ((torusFirstStepColorwiseGeneratorMap
            (torusFirstStepBlackFourierCoordinates T).toLinearMap
            (torusFirstStepWhiteFourierCoordinates T y).toLinearMap)
              (whiteVector i))).2 := hproj
      _ = torusFirstStepWhiteFourierCoordinates T y (Pi.single i 1) := hcolorMap
      _ = torusFirstStepWhiteFourierCoordinates T y
          (fun j => if j = i then 1 else 0) := by
        rw [hsingle]
  rw [hcolor]
  simp only [torusFirstStepWhiteFourierCoordinates, LinearEquiv.trans_apply]
  change torusFirstStepModeGauge y •
      ((torusFirstStepWhiteFourierCoordinatesBase T
        (fun j => if j = i then 1 else 0))
          (torusFirstStepCharacterModeIndex T η)) = _
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [torusFirstTrees_whiteOccurrenceDualFourierCoefficient]

/-- On a single actual torus edge insertion, the Grassmann Fourier change maps its pair to the
pair of the transformed black and white occurrence vectors.  The preceding two coefficient
identities identify every coordinate of those vectors with the spatial occurrence Fourier
kernels. -/
theorem torusFirstTrees_actualGrassmannFourier_pair
    {T : RGTorusShape}
    (y : Fin 3 → ℂ)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (pair b w) =
      ExteriorAlgebra.ι ℂ
          ((torusFirstStepActualGrassmannFourierEquiv T y) (blackVector b)) *
        ExteriorAlgebra.ι ℂ
          ((torusFirstStepActualGrassmannFourierEquiv T y) (whiteVector w)) := by
  rw [pair, psiB, psiW, map_mul,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  rfl

/-- Applying an exterior-algebra map to an occurrence-family insertion maps each occurrence
vector in place, preserving its order and all Grassmann signs. -/
theorem torusFirstTrees_occurrenceInsertion_map
    {V X : Type} [Fintype V] [LinearOrder V] {n : ℕ}
    (words : V → List X) (v : X → GeneratorSpace n)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (i : V) :
    ExteriorAlgebra.map L
        ((firstTreeInputWordFamily words).insertion
          (fun j => v (firstTreeInputSlotLabel words j)) i) =
      (firstTreeInputWordFamily words).insertion
        (fun j => L (v (firstTreeInputSlotLabel words j))) i := by
  simp only [GaussianOccurrenceFamily.insertion, map_list_prod, List.map_map,
    Function.comp_def, ExteriorAlgebra.map_apply_ι]

/-- The actual Fourier map of a labelled torus pattern insertion is its ordered occurrence word
with the actual Fourier-transformed generator at each slot. Thus every coefficient of the
single-node word is built from the spatial Fourier coefficients proved above. -/
theorem torusFirstTrees_actualFourier_patternOccurrenceInsertion
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (rgInsertedPatternTerm D β ξ hT w y A P) =
      torusFirstTreesPatternWordScalar D β ξ hT w y A P •
        (firstTreeInputWordFamily (torusFirstTreesPatternWords T)).insertion
          (fun j => (torusFirstStepActualGrassmannFourierEquiv T y)
            (torusFirstTreesPatternWordVector
              (firstTreeInputSlotLabel (torusFirstTreesPatternWords T) j)))
          ((Fintype.equivFin (RGTorusPattern T)) P) := by
  rw [torusFirstTrees_patternTerm_eq_scalar_occurrenceWord]
  rw [map_smul]
  exact congrArg (fun X => torusFirstTreesPatternWordScalar D β ξ hT w y A P • X)
    (torusFirstTrees_occurrenceInsertion_map
      (torusFirstTreesPatternWords T) torusFirstTreesPatternWordVector
      (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
      ((Fintype.equivFin (RGTorusPattern T)) P))

/-- The full occurrence word of a pattern after the actual site-to-mode Grassmann change. -/
@[expose] noncomputable def torusFirstTreesActualFourierPatternOccurrenceWord
    {T : RGTorusShape} (y : Fin 3 → ℂ) (P : RGTorusPattern T) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  (firstTreeInputWordFamily (torusFirstTreesPatternWords T)).insertion
    (fun j => (torusFirstStepActualGrassmannFourierEquiv T y)
      (torusFirstTreesPatternWordVector
        (firstTreeInputSlotLabel (torusFirstTreesPatternWords T) j)))
    ((Fintype.equivFin (RGTorusPattern T)) P)

/-- The actual one-pattern convolution input represented by its Fourier-transformed occurrence
word, including the free-source variation and the field lift into fast/slow coordinates. -/
@[expose] noncomputable def torusFirstTreesActualConvolutionPatternFourierInput
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) +
      Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)) :=
  ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift cutoff y)
    (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
      (IsNilpotent.exp (torusFirstTreesSourceVariation w y A)) *
      (torusFirstTreesPatternWordScalar D β ξ hT w y A P •
        torusFirstTreesActualFourierPatternOccurrenceWord y P))

/-- The input of a singleton actual pattern node is exactly the Fourier-transformed occurrence
word input. -/
theorem torusFirstTrees_actualConvolutionInput_singleton_eq_occurrenceWord
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T) :
    torusFirstTreesActualConvolutionInput D β ξ hT w y cutoff A {P} =
      torusFirstTreesActualConvolutionPatternFourierInput
        D β ξ hT w y cutoff A P := by
  classical
  let l := (Finset.univ : Finset (RGTorusPattern T)).toList.filter
    (fun Q => Q ∈ ({P} : Finset (RGTorusPattern T)))
  have hnod : l.Nodup := by
    dsimp [l]
    exact (Finset.nodup_toList _).filter _
  have hall : ∀ Q, Q ∈ l → Q = P := by
    intro Q hQ
    simp only [l, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hQ
    exact of_decide_eq_true hQ
  have hP : P ∈ l := by simp [l]
  have hl : l = [P] := by
    cases hlist : l with
    | nil =>
      rw [hlist] at hP
      simp at hP
    | cons Q qs =>
      rw [hlist] at hnod
      have hQ : Q = P := hall Q (by rw [hlist]; simp)
      subst Q
      have hqs : qs = [] := by
        cases htail : qs with
        | nil => rfl
        | cons R rs =>
          rw [htail] at hnod
          have hR : R = P := hall R (by rw [hlist, htail]; simp)
          subst R
          exact False.elim ((List.nodup_cons.mp hnod).1 (by simp))
      rw [hqs]
  have hsingle : rgInsertedPatternFamilyTerm D β ξ hT w y A {P} =
      rgInsertedPatternTerm D β ξ hT w y A P := by
    change (l.map (rgInsertedPatternTerm D β ξ hT w y A)).prod = _
    rw [hl]
    simp
  unfold torusFirstTreesActualConvolutionInput
    torusFirstTreesActualConvolutionPatternFourierInput
  rw [hsingle, map_mul, torusFirstTrees_actualFourier_patternOccurrenceInsertion]
  simp [torusFirstTreesActualFourierPatternOccurrenceWord]

/-- The singleton all-mode reduced node is the fast Gaussian partial of the explicit actual
Fourier occurrence-word input, with the source's slow quadratic polynomial retained. -/
theorem torusFirstTrees_actualConvolutionReducedNode_eq_occurrenceWordInput
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T) :
    torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A {P} =
      firstStepGaussianConvolutionPartial
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
        (torusFirstTreesActualFastModeCovariance cutoff y)
        (torusFirstTreesActualConvolutionPatternFourierInput
          D β ξ hT w y cutoff A P *
          ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift
            (n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
            (k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)))
            (bilinearExp (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
              (torusFirstTreesActualSlowModeKernel cutoff y))) := by
  unfold torusFirstTreesActualConvolutionReducedNode
  rw [torusFirstTrees_actualConvolutionInput_singleton_eq_occurrenceWord]

/-- Each monomial coefficient of the actual singleton reduced node is obtained by the actual
fast Gaussian partial from an input whose slot coefficients are the spatial Fourier coefficients
of the occurrence kernels. -/
theorem torusFirstTrees_actualReducedNode_coefficient_eq_occurrenceFourier_convolution
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T)
    (U : Finset (Fin (2 * Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)))) :
    (monomialBasis (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))).coord U
        (torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A {P}) =
      (monomialBasis (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))).coord U
        (firstStepGaussianConvolutionPartial
          (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
          (torusFirstTreesActualFastModeCovariance cutoff y)
          (torusFirstTreesActualConvolutionPatternFourierInput
            D β ξ hT w y cutoff A P *
            ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift
              (n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
              (k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)))
              (bilinearExp (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
                (torusFirstTreesActualSlowModeKernel cutoff y)))) := by
  exact congrArg ((monomialBasis
    (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))).coord U)
    (torusFirstTrees_actualConvolutionReducedNode_eq_occurrenceWordInput
      D β ξ hT w y cutoff A P)

/-- The black coordinate at an actual edge-word slot is the spatial Fourier coefficient of that
slot's quotient-site impulse kernel. -/
theorem torusFirstTrees_actualPatternSlot_blackFourierCoefficient
    {T : RGTorusShape} (y : Fin 3 → ℂ)
    (z : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2)
    (hz : z.2 = 0)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (((torusFirstStepGeneratorColorEquiv
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      ((torusFirstStepActualGrassmannFourierEquiv T y)
        (torusFirstTreesPatternWordVector z))).1
        (torusFirstStepCharacterModeIndex T η)) =
      torusFirstTreesSpatialFourierCoefficient
        (torusFirstTreesBlackOccurrenceSpatialKernel z.1) η := by
  have hz' : torusFirstTreesPatternWordVector z = blackVector z.1 := by
    simp [torusFirstTreesPatternWordVector, hz]
  rw [hz']
  exact torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient y z.1 η

/-- The white coordinate at an actual edge-word slot is the gauged dual Fourier coefficient of
that slot's shifted spatial occurrence kernel. -/
theorem torusFirstTrees_actualPatternSlot_whiteFourierCoefficient
    {T : RGTorusShape} (y : Fin 3 → ℂ)
    (z : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2)
    (hz : z.2 = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (((torusFirstStepGeneratorColorEquiv
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      ((torusFirstStepActualGrassmannFourierEquiv T y)
        (torusFirstTreesPatternWordVector z))).2
        (torusFirstStepCharacterModeIndex T η)) =
      torusFirstStepModeGauge y *
        torusFirstStepModeFourierDualEquiv T
          (torusFirstTreesWhiteOccurrenceSpatialKernel z.1) η := by
  have hz' : torusFirstTreesPatternWordVector z = whiteVector z.1 := by
    simp [torusFirstTreesPatternWordVector, hz]
  rw [hz']
  exact torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient y z.1 η

end

/-! ## Statements

### Black occurrence coefficient

Lean statement, verbatim: `torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient` above.

- Actual source occurrence: `i` selects the black generator in the original `rgBerezin` site
  carrier.
- Actual Fourier map: `torusFirstStepActualGrassmannFourierEquiv T y` is unfolded through its
  black color coordinates.
- Mode: `η` selects the actual shifted quotient character.
- Conclusion: the transformed generator coefficient equals the normalized spatial Fourier
  coefficient of the black occurrence impulse kernel.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; the coefficient convention is proved in
  `rgBerezinModeFourierBasis_repr_eq_spatialFourierCoefficient`.

### White occurrence coefficient

Lean statement, verbatim: `torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient` above.

- Actual source occurrence and mode: `i` and `η` select the source white generator and its
  shifted quotient character.
- Fourier change: the conclusion identifies the actual white coordinate with the dual Fourier
  coefficient of its spatial impulse, multiplied by the frozen-edge gauge.
- Normalization: the dual transform is deliberately left in its actual unnormalized convention.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Single-edge exterior insertion

Lean statement, verbatim: `torusFirstTrees_actualGrassmannFourier_pair` above.

- Edge occurrence: `b` and `w` identify its original black and white Grassmann generators.
- Conclusion: the actual site-to-mode algebra map acts on the single pair by transforming each
  occurrence vector; the two preceding coefficient theorems identify all resulting mode
  coefficients.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Actual pattern occurrence insertion

Lean statement, verbatim:

```lean
theorem torusFirstTrees_actualFourier_patternOccurrenceInsertion
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (rgInsertedPatternTerm D β ξ hT w y A P) =
      torusFirstTreesPatternWordScalar D β ξ hT w y A P •
        (firstTreeInputWordFamily (torusFirstTreesPatternWords T)).insertion
          (fun j => (torusFirstStepActualGrassmannFourierEquiv T y)
            (torusFirstTreesPatternWordVector
              (firstTreeInputSlotLabel (torusFirstTreesPatternWords T) j)))
          ((Fintype.equivFin (RGTorusPattern T)) P)
```

- Actual input: `D`, `β`, `ξ`, `hT`, `w`, `y`, `A`, and `P` specify the source-labelled torus
  pattern term with its exact scalar weight.
- Occurrence carrier and order: `firstTreeInputWordFamily (torusFirstTreesPatternWords T)` keeps
  every black/white edge endpoint as a distinct ordered occurrence.
- Fourier map: every occurrence generator is sent through the actual site-to-mode Grassmann
  equivalence before it appears in the insertion.
- Conclusion: the transformed actual pattern term is exactly its scalar times this transformed
  occurrence word; the slot coefficient theorems identify each black/white component with the
  corresponding spatial Fourier coefficient, including the white gauge and dual normalization.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
- Scope: the node's fast Gaussian partial is linear and is applied to this actual transformed
  insertion in `torusFirstTreesActualConvolutionReducedNode`; its basis coefficients therefore
  use these occurrence Fourier coefficients together with the actual fast Wick weights.
- The coefficient theorem states this for every monomial coefficient of the actual all-mode
  singleton node. Its exact Lean statement is:

```lean
theorem torusFirstTrees_actualReducedNode_coefficient_eq_occurrenceFourier_convolution
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T)
    (U : Finset (Fin (2 * Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)))) :
    (monomialBasis (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))).coord U
        (torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A {P}) =
      (monomialBasis (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))).coord U
        (firstStepGaussianConvolutionPartial
          (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
          (torusFirstTreesActualFastModeCovariance cutoff y)
          (torusFirstTreesActualConvolutionPatternFourierInput
            D β ξ hT w y cutoff A P *
            ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift
              (n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
              (k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)))
              (bilinearExp (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
                (torusFirstTreesActualSlowModeKernel cutoff y))))
```
-/

end TiltedIsing.Impl.RG

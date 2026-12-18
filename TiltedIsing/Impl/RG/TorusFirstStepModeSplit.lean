-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepActualConvolution
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwist
public import TiltedIsing.Impl.RG.InfraredTorusCharacterMomentum
import Mathlib.Tactic

/-! # The actual cutoff split of torus quotient modes

This module orders the actual Grassmann mode coordinates with zero-cutoff modes first and
positive-cutoff modes second, then specializes the `rgBerezin` convolution to that split
(the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- The signed Brillouin momentum used by the actual `rgBerezinTorusKernel` eigenvalue. -/
@[expose] noncomputable def torusFirstStepActualModeMomentum {T : RGTorusShape}
    (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : ℝ × ℝ :=
  -infraredCharacterMomentum
    (infraredShiftedCharacter (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y) η)

/-- Cutoff on the actual mode whose eigenvalue is the corresponding `rgBerezinModeSymbol`. -/
@[expose] noncomputable def torusFirstStepActualModeCutoff {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : ℝ :=
  C.chi (torusFirstStepActualModeMomentum y η)

/-- Every signed momentum of an actual shifted quotient character is in the Brillouin square. -/
theorem torusFirstStepActualModeMomentum_mem {T : RGTorusShape}
    (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepActualModeMomentum y η ∈ momentumSquare := by
  have hm := infraredCharacterMomentum_mem
    (infraredShiftedCharacter (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y) η)
  have hsquare : |(torusFirstStepActualModeMomentum y η).1| ≤ Real.pi ∧
      |(torusFirstStepActualModeMomentum y η).2| ≤ Real.pi := by
    simpa [torusFirstStepActualModeMomentum, abs_neg] using hm
  simp only [momentumSquare, Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨(abs_le.mp hsquare.1).1, (abs_le.mp hsquare.1).2⟩,
    ⟨(abs_le.mp hsquare.2).1, (abs_le.mp hsquare.2).2⟩⟩

/-- The three singular-twist cases at an actual quotient-character mode of the torus
`rgBerezin` kernel. -/
@[expose] def TorusFirstStepActualModeLaw {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : Prop :=
  ∀ F : Algebra 1,
    (torusFirstStepActualModeCutoff C y η = 0 →
      rgBerezinModeSymbol C.weights y η ≠ 0 ∧
        rgBerezinModeSymbol C.weights y η *
          firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) = 1) ∧
    (0 < torusFirstStepActualModeCutoff C y η →
      torusFirstStepActualModeCutoff C y η < 1 →
        rgBerezinModeSymbol C.weights y η ≠ 0 ∧
          ∃ hK : Matrix.det (singularTwistSlowKernel
              (rgBerezinModeSymbol C.weights y η)
              (torusFirstStepActualModeCutoff C y η)) ≠ 0,
            rgBerezinModeSymbol C.weights y η *
              gaussianExpectation
                (singularTwistSlowKernel (rgBerezinModeSymbol C.weights y η)
                  (torusFirstStepActualModeCutoff C y η)) hK F =
              singularTwistSlowPolynomial (torusFirstStepActualModeCutoff C y η)
                (rgBerezinModeSymbol C.weights y η) F) ∧
    (torusFirstStepActualModeCutoff C y η = 1 →
      singularTwistSlowKernel (rgBerezinModeSymbol C.weights y η)
          (torusFirstStepActualModeCutoff C y η) 0 0 =
        rgBerezinModeSymbol C.weights y η ∧
      (rgBerezinModeSymbol C.weights y η ≠ 0 →
        ∃ hK : Matrix.det (singularTwistSlowKernel
            (rgBerezinModeSymbol C.weights y η)
            (torusFirstStepActualModeCutoff C y η)) ≠ 0,
          rgBerezinModeSymbol C.weights y η *
            gaussianExpectation
              (singularTwistSlowKernel (rgBerezinModeSymbol C.weights y η)
                (torusFirstStepActualModeCutoff C y η)) hK F =
            singularTwistSlowPolynomial (torusFirstStepActualModeCutoff C y η)
              (rgBerezinModeSymbol C.weights y η) F) ∧
      (rgBerezinModeSymbol C.weights y η = 0 →
        singularTwistSlowPolynomial (torusFirstStepActualModeCutoff C y η)
          (rgBerezinModeSymbol C.weights y η) F =
          (torusFirstStepActualModeCutoff C y η : ℂ) * berezin 1 F))

/-- The fast mode coordinates are precisely the quotient characters with zero actual cutoff. -/
noncomputable def torusFirstStepActualFastModeFinset {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Finset (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :=
  Finset.univ.filter fun i =>
    torusFirstStepActualModeCutoff C y
      ((torusFirstStepCharacterModeIndex T).symm i) = 0

/-- The fast-mode subtype of the actual Grassmann Fourier coordinates. -/
abbrev TorusFirstStepFastModeIndex (T : RGTorusShape)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :=
  {i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) //
    i ∈ torusFirstStepActualFastModeFinset C y}

/-- The slow-mode subtype is the complement of the zero-cutoff mode set. -/
abbrev TorusFirstStepSlowModeIndex (T : RGTorusShape)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :=
  {i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) //
    i ∉ torusFirstStepActualFastModeFinset C y}

/-- Number of fast Grassmann mode pairs. -/
noncomputable def torusFirstStepActualFastModeCount {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) : ℕ :=
  Fintype.card (TorusFirstStepFastModeIndex T C y)

/-- Number of retained slow Grassmann mode pairs. -/
noncomputable def torusFirstStepActualSlowModeCount {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) : ℕ :=
  Fintype.card (TorusFirstStepSlowModeIndex T C y)

/-- The quotient-mode carrier is partitioned into its zero-cutoff and complementary modes. -/
theorem torusFirstStepActualModeSplitCardEq {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    torusFirstStepActualFastModeCount (T := T) C y +
      torusFirstStepActualSlowModeCount (T := T) C y =
      Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
  let F := TorusFirstStepFastModeIndex T C y
  let S := TorusFirstStepSlowModeIndex T C y
  have e : F ⊕ S ≃ Fin (Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis)) :=
    Equiv.sumCompl (fun i => i ∈ torusFirstStepActualFastModeFinset C y)
  have hc := Fintype.card_congr e
  simpa [F, S, torusFirstStepActualFastModeCount,
    torusFirstStepActualSlowModeCount] using hc

/-- The actual mode ordering, with all zero-cutoff modes before the complementary retained
modes. The enumerations are inherited from `Fintype.equivFin` on the two mode subtypes. -/
noncomputable def torusFirstStepActualModePartitionEquiv {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Fin (torusFirstStepActualFastModeCount (T := T) C y) ⊕
      Fin (torusFirstStepActualSlowModeCount (T := T) C y) ≃
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) := by
  let F := TorusFirstStepFastModeIndex T C y
  let S := TorusFirstStepSlowModeIndex T C y
  exact ((Fintype.equivFin F).symm.sumCongr (Fintype.equivFin S).symm).trans
    (Equiv.sumCompl (fun i => i ∈ torusFirstStepActualFastModeFinset C y))

/-- Permutation of the actual Fourier indices that places fast modes first and slow modes after
those. -/
noncomputable def torusFirstStepActualModeOrderEquiv {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ((torusFirstStepActualModePartitionEquiv (T := T) C y).symm.trans
    (finSumFinEquiv.trans
      (Equiv.cast (congrArg Fin
        (torusFirstStepActualModeSplitCardEq (T := T) C y)))))

/-- Grassmann coordinate permutation implementing the cutoff ordering of the actual mode pairs. -/
noncomputable def torusFirstStepActualModeSplitGrassmannEquiv {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let color := torusFirstStepGeneratorColorEquiv n
  let reindex := torusFirstStepFunctionReindex
    (torusFirstStepActualModeOrderEquiv (T := T) C y)
  exact color.trans ((reindex.prodCongr reindex).trans color.symm)

/-- The actual `rgBerezin` integral factors through the fast and slow Berezin blocks selected by
the first-integration cutoff on the actual twisted quotient-character spectrum. -/
theorem torusFirstStep_rgBerezin_actual_cutoffMode_convolution
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      berezin (torusFirstStepActualSlowModeCount (T := T) C y)
        (firstStepFastBerezinPartial
          (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualSlowModeCount (T := T) C y)
          (cast (congrArg Algebra
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm)
            (ExteriorAlgebra.map
              (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap
              (ExteriorAlgebra.map
                (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
                (IsNilpotent.exp
                  (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
                  bilinearExp (Fintype.card
                    (HexCoord ⧸ rgPeriodLattice T.basis))
                    (rgBerezinTorusKernel C.weights y)))))) := by
  exact torusFirstStep_rgBerezin_actual_fastSlow_convolution
    D β hβ ξ hξ T hT C.weights y hy A
    (torusFirstStepActualModeSplitCardEq (T := T) C y).symm
    (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y)

/-- The actual torus mode facts, the local intermediate-mode Gaussian-addition law, and the
zero-cutoff fast/slow Fubini split for `rgBerezin`. The second conjunct is only a one-mode law
for an arbitrary external polynomial; it does not by itself convolve the intermediate modes on
the actual insertion. The last conjunct integrates only the `χ = 0` modes, leaving every
`χ > 0` mode in the original slow quadratic block (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_singularTwist_actual_rgBerezin
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      TorusFirstStepActualModeLaw C y η) ∧
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      0 < torusFirstStepActualModeCutoff C y η →
      torusFirstStepActualModeCutoff C y η < 1 →
      ∀ {d : ℕ} (F : GaussianExternalAlgebra 1 d),
        externalCovarianceFunctional
            (Matrix.of fun _ _ : Fin 1 => (rgBerezinModeSymbol C.weights y η)⁻¹) F =
          externalCovarianceFunctional
            (firstStepGaussianAdditionDirectSumCovariance
              (Matrix.of fun _ _ : Fin 1 =>
                ((1 - torusFirstStepActualModeCutoff C y η : ℝ) : ℂ) /
                  rgBerezinModeSymbol C.weights y η)
              (Matrix.of fun _ _ : Fin 1 =>
                (torusFirstStepActualModeCutoff C y η : ℂ) /
                  rgBerezinModeSymbol C.weights y η))
            (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap 1 d) F)) ∧
    (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (rgBerezinTorusKernel C.weights y)) =
      bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (Matrix.diagonal fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))) ∧
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      rgBerezinModeSymbol C.weights y η = 0 →
        torusFirstStepActualModeCutoff C y η = 1 ∧
        (torusFirstStepCharacterModeIndex T) η ∉
          torusFirstStepActualFastModeFinset C y ∧
        Matrix.diagonal (fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))
            ((torusFirstStepCharacterModeIndex T) η)
            ((torusFirstStepCharacterModeIndex T) η) = 0) ∧
    (∀ i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)),
      i ∉ torusFirstStepActualFastModeFinset C y →
        0 < torusFirstStepActualModeCutoff C y
          ((torusFirstStepCharacterModeIndex T).symm i)) ∧
    ((LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      berezin (torusFirstStepActualSlowModeCount (T := T) C y)
        (firstStepFastBerezinPartial
          (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualSlowModeCount (T := T) C y)
          (cast (congrArg Algebra
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm)
            (ExteriorAlgebra.map
              (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap
              (ExteriorAlgebra.map
                (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
                (IsNilpotent.exp
                  (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
                  bilinearExp (Fintype.card
                    (HexCoord ⧸ rgPeriodLattice T.basis))
                    (rgBerezinTorusKernel C.weights y))))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η F
    let q := torusFirstStepActualModeMomentum y η
    have hq : q ∈ momentumSquare := by
      simpa [q] using torusFirstStepActualModeMomentum_mem y η
    have hsymbol := rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂ η
    have hmode := torusFirstStep_singularTwist C q hq F
    simpa [TorusFirstStepActualModeLaw, torusFirstStepActualModeCutoff,
      torusFirstStepActualModeMomentum, q, hsymbol] using hmode
  · intro η hχ hχlt d F
    let q := torusFirstStepActualModeMomentum y η
    have hq : q ∈ momentumSquare := by
      simpa [q] using torusFirstStepActualModeMomentum_mem y η
    have hχlt' : C.chi q < 1 := by
      simpa [torusFirstStepActualModeCutoff, q] using hχlt
    have hμq := singularTwist_symbol_ne_zero_of_cutoff_lt_one C q hq hχlt'
    have hsymbol := rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂ η
    have hμ : rgBerezinModeSymbol C.weights y η ≠ 0 := by
      rw [hsymbol]
      exact hμq
    exact singularTwist_intermediate_gaussian_addition_external
      (torusFirstStepActualModeCutoff C y η) hχ hχlt
      (rgBerezinModeSymbol C.weights y η) hμ F
  · exact torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal C.weights y
  · intro η hμ
    let q := torusFirstStepActualModeMomentum y η
    have hq : q ∈ momentumSquare := by
      simpa [q] using torusFirstStepActualModeMomentum_mem y η
    have hsymbol := rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂ η
    have hK : kasteleynSymbol C.weights
        (-infraredCharacterMomentum
          (infraredShiftedCharacter (torusFirstStepModePeriodLattice T)
            (torusFirstStepOrientationCharacter y) η)) = 0 := by
      rw [← hsymbol]
      exact hμ
    have hroots := (kasteleynSymbol_zero_iff_liquidRoots C.weights q hq).mp
      (by simpa [q, torusFirstStepActualModeMomentum] using hK)
    have hcut : C.chi q = 1 := by
      rcases hroots with hroot | hroot
      · apply C.chi_one
        left
        rw [hroot]
        simp [momentumNorm]
        exact C.d.2
      · apply C.chi_one
        right
        rw [hroot]
        simp [momentumNorm]
        exact C.d.2
    have hcut' : torusFirstStepActualModeCutoff C y η = 1 := by
      change C.chi q = 1
      exact hcut
    have hslow : (torusFirstStepCharacterModeIndex T) η ∉
        torusFirstStepActualFastModeFinset C y := by
      simp [torusFirstStepActualFastModeFinset, hcut']
    have hdiag : Matrix.diagonal (fun i => rgBerezinModeSymbol C.weights y
        ((torusFirstStepCharacterModeIndex T).symm i))
          ((torusFirstStepCharacterModeIndex T) η)
          ((torusFirstStepCharacterModeIndex T) η) = 0 := by
      simpa [Matrix.diagonal] using hμ
    exact ⟨hcut', hslow, hdiag⟩
  · intro i hi
    let η := (torusFirstStepCharacterModeIndex T).symm i
    have hne : torusFirstStepActualModeCutoff C y η ≠ 0 := by
      intro hzero
      apply hi
      simp [torusFirstStepActualFastModeFinset, η, hzero]
    have hnonneg := C.chi_range (torusFirstStepActualModeMomentum y η)
    rcases eq_or_lt_of_le hnonneg.1 with hzero | hpos
    · exact (hne (by simpa [torusFirstStepActualModeCutoff, η] using hzero.symm)).elim
    · exact hpos
  · exact torusFirstStep_rgBerezin_actual_cutoffMode_convolution
      D β hβ ξ hξ T hT C y hy A

/-- A vanishing eigenvalue of the actual torus `rgBerezin` kernel is retained in the slow
Berezin integral: its cutoff is one, it is outside the fast block, and its slow quadratic
coefficient is zero. The final clause is the actual unnormalized slow integral produced by
fast-mode Fubini, with both coordinate-change determinants explicit
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_zeroMode_actual_unnormalizedSlowIntegral
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      rgBerezinModeSymbol C.weights y η = 0 →
        torusFirstStepActualModeCutoff C y η = 1 ∧
        (torusFirstStepCharacterModeIndex T) η ∉
          torusFirstStepActualFastModeFinset C y ∧
        Matrix.diagonal (fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))
            ((torusFirstStepCharacterModeIndex T) η)
            ((torusFirstStepCharacterModeIndex T) η) = 0) ∧
    ((LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      berezin (torusFirstStepActualSlowModeCount (T := T) C y)
        (firstStepFastBerezinPartial
          (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualSlowModeCount (T := T) C y)
          (cast (congrArg Algebra
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm)
            (ExteriorAlgebra.map
              (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap
              (ExteriorAlgebra.map
                (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
                (IsNilpotent.exp
                  (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
                  bilinearExp (Fintype.card
                    (HexCoord ⧸ rgPeriodLattice T.basis))
                    (rgBerezinTorusKernel C.weights y))))))) := by
  have h := torusFirstStep_singularTwist_actual_rgBerezin
    D β hβ ξ hξ T hT C y hy hy₁ hy₂ A
  exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Actual zero modes remain in the unnormalized slow integral

Lean statement (verbatim):

```lean
theorem torusFirstStep_zeroMode_actual_unnormalizedSlowIntegral
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      rgBerezinModeSymbol C.weights y η = 0 →
        torusFirstStepActualModeCutoff C y η = 1 ∧
        (torusFirstStepCharacterModeIndex T) η ∉
          torusFirstStepActualFastModeFinset C y ∧
        Matrix.diagonal (fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))
            ((torusFirstStepCharacterModeIndex T) η)
            ((torusFirstStepCharacterModeIndex T) η) = 0) ∧
    ((LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      berezin (torusFirstStepActualSlowModeCount (T := T) C y)
        (firstStepFastBerezinPartial
          (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualSlowModeCount (T := T) C y)
          (cast (congrArg Algebra
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm)
            (ExteriorAlgebra.map
              (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap
              (ExteriorAlgebra.map
                (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
                (IsNilpotent.exp
                  (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
                  bilinearExp (Fintype.card
                    (HexCoord ⧸ rgPeriodLattice T.basis))
                    (rgBerezinTorusKernel C.weights y)))))))
```

- Admissible family and source data: `D`, `β`, `hβ`, `ξ`, `hξ`, `T`, `hT`, and `A` occur
  in the actual `rgBerezin` integrand and its insertion.
- Twist: `C.weights`, `y`, `hy`, `hy₁`, and `hy₂` identify the same actual kernel and unitary
  boundary phases used by the mode symbol.
- Mode quantifier and zero hypothesis: `∀ η` ranges over the actual quotient characters, and
  `rgBerezinModeSymbol ... η = 0` is the antecedent of the first clause.
- Retention clauses: the first result gives cutoff one, exclusion from the fast index set, and
  zero diagonal coefficient in the slow quadratic matrix.
- Slow integral clause: the second result is the unnormalized Berezin integral over the slow
  carrier after the fast partial integral, with both coordinate-change determinants retained.
- No division clause: the statement contains no inverse of the vanishing mode or slow
  partition function; this is witnessed by the explicit unnormalized `berezin` expression.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; node
  `thm:torus-first-step` zero-mode clause.
-/

/-! ### Singular-twist bridge to actual `rgBerezin`

The declaration `torusFirstStep_singularTwist_actual_rgBerezin` has the following statement:

```lean
theorem torusFirstStep_singularTwist_actual_rgBerezin
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      TorusFirstStepActualModeLaw C y η) ∧
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      0 < torusFirstStepActualModeCutoff C y η →
      torusFirstStepActualModeCutoff C y η < 1 →
      ∀ {d : ℕ} (F : GaussianExternalAlgebra 1 d),
        externalCovarianceFunctional
            (Matrix.of fun _ _ : Fin 1 => (rgBerezinModeSymbol C.weights y η)⁻¹) F =
          externalCovarianceFunctional
            (firstStepGaussianAdditionDirectSumCovariance
              (Matrix.of fun _ _ : Fin 1 =>
                ((1 - torusFirstStepActualModeCutoff C y η : ℝ) : ℂ) /
                  rgBerezinModeSymbol C.weights y η)
              (Matrix.of fun _ _ : Fin 1 =>
                (torusFirstStepActualModeCutoff C y η : ℂ) /
                  rgBerezinModeSymbol C.weights y η))
            (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap 1 d) F)) ∧
    (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (rgBerezinTorusKernel C.weights y)) =
      bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (Matrix.diagonal fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))) ∧
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      rgBerezinModeSymbol C.weights y η = 0 →
        torusFirstStepActualModeCutoff C y η = 1 ∧
        (torusFirstStepCharacterModeIndex T) η ∉
          torusFirstStepActualFastModeFinset C y ∧
        Matrix.diagonal (fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))
            ((torusFirstStepCharacterModeIndex T) η)
            ((torusFirstStepCharacterModeIndex T) η) = 0) ∧
    (∀ i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)),
      i ∉ torusFirstStepActualFastModeFinset C y →
        0 < torusFirstStepActualModeCutoff C y
          ((torusFirstStepCharacterModeIndex T).symm i)) ∧
    ((LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      berezin (torusFirstStepActualSlowModeCount (T := T) C y)
        (firstStepFastBerezinPartial
          (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualSlowModeCount (T := T) C y)
          (cast (congrArg Algebra
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm)
            (ExteriorAlgebra.map
              (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap
              (ExteriorAlgebra.map
                (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
                (IsNilpotent.exp
                  (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
                  bilinearExp (Fintype.card
                    (HexCoord ⧸ rgPeriodLattice T.basis))
                    (rgBerezinTorusKernel C.weights y)))))))
```

- Admissible coefficients and source insertion: `D`, `β`, `ξ`, `T`, and `A` appear in the
  final `rgBerezin` convolution clause with their range and torus membership hypotheses.
- Liquid weights and boundary twist: `C.weights`, `y`, `hy`, `hy₁`, and `hy₂` specify the source
  liquid weights and unitary orientation twist; the mode law uses the signed actual momentum.
- Modewise cases: the first conjunct states the fast, intermediate, and wholly retained cases
  for every shifted quotient character.
- Intermediate-mode one-mode law: the second conjunct states the single-character Gaussian
  addition identity for arbitrary external Grassmann coefficients. It is a reusable local law;
  it does not by itself apply that law iteratively to the full actual insertion.
- Site-to-mode quadratic: the third conjunct states the actual Grassmann substitution and its
  diagonal matrix of actual `rgBerezinModeSymbol` coefficients.
- Singular zero modes: the fourth conjunct forces cutoff one, excludes a zero mode from the fast
  set, and gives its zero diagonal coefficient in the slow block.
- Slow carrier: the fifth conjunct proves every nonfast mode has positive cutoff and is retained.
- Zero-cutoff Fubini identity: the final conjunct is the exact fast partial Berezin integral
  over only the `χ = 0` modes of the actual source and interaction insertion, with both
  coordinate-change determinants retained. Modes with `0 < χ < 1` remain in the slow block in
  this clause; the mixed-mode convolution on the actual insertion is a separate required
  conjunct.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-! ### Cutoff-indexed actual `rgBerezin` convolution

The declaration `torusFirstStep_rgBerezin_actual_cutoffMode_convolution` has only the source
integrand data `D`, `β`, `ξ`, `T`, `w = C.weights`, `y`, and `A`. The fast carrier is exactly
`χ=0` on the actual signed quotient-mode momentum; the slow carrier is its complement. It uses
the finite mode-count equality and canonical mode-ordering equivalence defined above, so the Fubini
step is the actual source-to-mode integrand split and retains both Berezin Jacobians. Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

end

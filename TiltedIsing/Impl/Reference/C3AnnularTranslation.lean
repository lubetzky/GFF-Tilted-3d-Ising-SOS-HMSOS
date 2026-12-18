-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # Translation of finite Fourier coefficients with external fields -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A translation on the real cover acts by opposite antiperiodic phases
on the black and white generators of each momentum. -/
@[expose] noncomputable def packet7C3TranslationWeight
    (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ) :
    let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    Fin (2*n) → ℂ :=
  fun i => if hi : i.val < Fintype.card (ReferenceDensityTorusFieldMode L hL M) then
    Complex.exp (referenceDensityTorusRawFourierPhase L
      (referenceDensityTorusDecode L hL M ⟨i.val, hi⟩).2.val y)
  else
    Complex.exp (-referenceDensityTorusRawFourierPhase L
      (referenceDensityTorusDecode L hL M ⟨i.val - Fintype.card (ReferenceDensityTorusFieldMode L hL M),
        by have := i.isLt; omega⟩).2.val y)

/-- Translate the finite exterior generators in the adapted torus units. -/
@[expose] noncomputable def packet7C3Translation
    (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ) :=
  gaussianDiagonalScale (packet7C3TranslationWeight L hL M y)

private theorem translation_black (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    packet7C3Translation L hL M y (blackVector i) =
      Complex.exp (referenceDensityTorusRawFourierPhase L
        (referenceDensityTorusDecode L hL M i).2.val y) • blackVector i := by
  ext j
  by_cases hj : j = i.castLE (by omega)
  · subst j
    simp only [packet7C3Translation, gaussianDiagonalScale, blackVector,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]
    unfold packet7C3TranslationWeight
    rw [dite_eq_left (show (i.castLE (by omega) : Fin (2*Fintype.card
      (ReferenceDensityTorusFieldMode L hL M))).val <
      Fintype.card (ReferenceDensityTorusFieldMode L hL M) from i.isLt)]
    rfl
  · simp [packet7C3Translation, gaussianDiagonalScale, blackVector, hj]

private theorem translation_white (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    packet7C3Translation L hL M y (whiteVector i) =
      Complex.exp (-referenceDensityTorusRawFourierPhase L
        (referenceDensityTorusDecode L hL M i).2.val y) • whiteVector i := by
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let k : Fin (2*n) := ⟨n + i.val, by have := i.isLt; omega⟩
  have hw : whiteVector i = Pi.single k 1 := rfl
  rw [hw]
  ext j
  change packet7C3TranslationWeight L hL M y j * (Pi.single k 1 : GeneratorSpace n) j =
    Complex.exp (-referenceDensityTorusRawFourierPhase L
      (referenceDensityTorusDecode L hL M i).2.val y) * (Pi.single k 1 : GeneratorSpace n) j
  by_cases hj : j = k
  · subst j
    have hk : ¬ k.val < Fintype.card (ReferenceDensityTorusFieldMode L hL M) := by
      change ¬ n + i.val < n
      omega
    have hi : i.val < n := i.isLt
    have he : (⟨k.val - n, by simpa [k] using hi⟩ : Fin n) = i := Fin.ext (by simp [k])
    simp only [Pi.single_eq_same, mul_one, packet7C3TranslationWeight, dite_eq_right hk]
    exact congrArg (fun j : Fin n => Complex.exp (-referenceDensityTorusRawFourierPhase L
      (referenceDensityTorusDecode L hL M j).2.val y)) he
  · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]

private theorem rawFourierPhase_sub (L : ℝ) (p q : ℤ × ℤ) (y : ℝ × ℝ) :
    Complex.exp (referenceDensityTorusRawFourierPhase L p y) *
        Complex.exp (-referenceDensityTorusRawFourierPhase L q y) =
      referenceDensityTorusDifferencePhase L y (p-q) := by
  rw [← Complex.exp_add]
  unfold referenceDensityTorusRawFourierPhase referenceDensityTorusDifferencePhase
  congr 1
  simp only [referenceDensityShellMomentum_eq_physicalModeMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, Prod.fst_sub,
    Prod.snd_sub, Int.cast_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-- A density Fourier mode acquires exactly its periodic transfer phase. -/
theorem packet7C3_translation_densityFourier
    (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ) (ω : Bool) (p : ℤ × ℤ) :
    ExteriorAlgebra.map (packet7C3Translation L hL M y)
      (referenceDensityTorusDensityFourier L hL M ω p) =
        referenceDensityTorusDifferencePhase L y p • referenceDensityTorusDensityFourier L hL M ω p := by
  let a := referenceDensityTorusDecode L hL M
  let T := packet7C3Translation L hL M y
  unfold referenceDensityTorusDensityFourier bilinearForm
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hp : (a i).1 = ω ∧ (a j).1 = ω ∧ (a i).2.val - (a j).2.val = p
  · have hB : ExteriorAlgebra.map T (psiB i) =
        Complex.exp (referenceDensityTorusRawFourierPhase L (a i).2.val y) • psiB i := by
      change ExteriorAlgebra.map T (ExteriorAlgebra.ι ℂ (blackVector i)) = _
      rw [ExteriorAlgebra.map_apply_ι, translation_black, map_smul]
      rfl
    have hW : ExteriorAlgebra.map T (psiW j) =
        Complex.exp (-referenceDensityTorusRawFourierPhase L (a j).2.val y) • psiW j := by
      change ExteriorAlgebra.map T (ExteriorAlgebra.ι ℂ (whiteVector j)) = _
      rw [ExteriorAlgebra.map_apply_ι, translation_white, map_smul]
      rfl
    change referenceDensityTorusDensityMatrix L hL M ω p i j •
      ExteriorAlgebra.map T (psiB i * psiW j) =
      referenceDensityTorusDifferencePhase L y p •
        referenceDensityTorusDensityMatrix L hL M ω p i j • (psiB i * psiW j)
    rw [map_mul, hB, hW, smul_mul_smul_comm, rawFourierPhase_sub, hp.2.2, smul_comm]
  · have hz : referenceDensityTorusDensityMatrix L hL M ω p i j = 0 :=
      ite_eq_right (fun h => hp h)
    simp only [hz, zero_smul, smul_zero]

private theorem densityPhase_add (L : ℝ) (p : ℤ × ℤ) (x y : ReferenceUVSquareTorus L) :
    referenceUV_densityPhase L p (x+y) =
      referenceUV_densityPhase L p x * referenceUV_densityPhase L p y := by
  simp only [referenceUV_densityPhase, Prod.fst_add, Prod.snd_add, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-- Translating both field colours sends the density insertion to the
translated torus position, with its full periodic density phase. -/
theorem packet7C3_translation_densityOnTorus
    (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    ExteriorAlgebra.map (packet7C3Translation L hL M y) (referenceUV_densityOnTorus L hL M ω z) =
      referenceUV_densityOnTorus L hL M ω (z + referenceUV_toSquareTorus L y) := by
  unfold referenceUV_densityOnTorus
  simp only [map_sum, map_smul, packet7C3_translation_densityFourier, smul_smul,
    ← referenceUV_densityPhase_toSquareTorus, densityPhase_add]

/-- The opposite transfer phases cancel in the bare quartic interaction. -/
theorem packet7C3_translation_interaction
    (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ) (g : ℂ) (v : (ℤ × ℤ) → ℂ) :
    ExteriorAlgebra.map (packet7C3Translation L hL M y)
      (referenceDensityTorusInteraction L hL M g v) =
        referenceDensityTorusInteraction L hL M g v := by
  unfold referenceDensityTorusInteraction
  simp only [map_sum, map_smul, map_mul, packet7C3_translation_densityFourier, smul_mul_smul_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : referenceDensityTorusDifferencePhase L y p *
      referenceDensityTorusDifferencePhase L y (-p) = 1 := by
    rw [referenceDensityTorusDifferencePhase, referenceDensityTorusDifferencePhase, ← Complex.exp_add]
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    rw [show -Complex.I * _ + -Complex.I * _ = 0 by push_cast; ring, Complex.exp_zero]
  rw [h, one_smul]

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedProbeTranslation
public import TiltedIsing.Impl.Reference.C3QuarticShellPlaneLine
public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import Mathlib.Tactic

/-! # Image and translation covariance of signed occupied C.3 rows -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The actual contracted black and white retained probes of the ordinary
C.3 shell, in the transported period `s * L`. -/
@[expose] noncomputable def packet7C3OccupiedProbeMatrix {m : ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  let c := 2*s
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  Matrix.of fun i k => ∑ l,
    packet7C3RetainedPositionProbe c L T a (χ i,true) (x i) (phiIdx l false) *
      packet7C3WardShellVacuumCovariance P c L j z l *
      packet7C3RetainedPositionProbe c L T a (ψ k,false) (y k) (phiIdx l true)

/-- The contracted matrix depends only on white-minus-black separations,
with the original sign and determinant factor. -/
theorem packet7C3OccupiedProbeMatrix_apply {m : ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (j : ℕ) (z : ℂ)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) (i k : Fin m) :
    packet7C3OccupiedProbeMatrix P s L j z χ ψ x y i k =
      if χ i = ψ k then -(P.sqrtDisc : ℂ) *
        packet7C3WardVacuumPosition P 2 (s*L) j z (if χ i then 1 else -1) (y k-x i)
      else 0 :=
  packet7C3WardRetainedVacuumProbe_contract P s L hs hL j z (χ i) (ψ k) (x i) (y k)

/-- Changing the lifts of the contracted slots contributes a black row
sign and a white column sign to the actual outgoing covariance. -/
theorem packet7C3OccupiedProbeMatrix_add_images {m : ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (j : ℕ) (z : ℂ)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) (a b : Fin m → ℤ × ℤ) (i k : Fin m) :
    packet7C3OccupiedProbeMatrix P s L j z χ ψ
      (fun i => x i + referenceUV_imageDisplacement (s*L) (a i))
      (fun k => y k + referenceUV_imageDisplacement (s*L) (b k)) i k =
      referenceDensityTorusImageSign (a i) *
        packet7C3OccupiedProbeMatrix P s L j z χ ψ x y i k *
        referenceDensityTorusImageSign (b k) := by
  rw [packet7C3OccupiedProbeMatrix_apply P s L hs hL, packet7C3OccupiedProbeMatrix_apply P s L hs hL]
  by_cases h : χ i = ψ k
  · rw [if_pos h, if_pos h]
    have he : y k + referenceUV_imageDisplacement (s*L) (b k) -
        (x i + referenceUV_imageDisplacement (s*L) (a i)) =
        (y k-x i) + referenceUV_imageDisplacement (s*L) (b k-a i) := by
      ext <;> simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring
    rw [he, packet7C3WardVacuumPosition_add_image P 2 (s*L) (mul_pos hs hL), imageSign_sub]
    ring
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

/-- The slow coordinate of an occupied term carries the image sign of
each surviving slot, including slots that share the same position. -/
theorem packet7C3OccupiedSlowWedge_coord_add_images
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (u : Finset (Fin (2*irDim c L)))
    {t : ℕ} (β : Fin t → Bool × Bool) (x : Fin t → ℝ × ℝ) (γ : Fin t → ℤ × ℤ) :
    let E (i : Fin t) (p : ℝ × ℝ) :=
      phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) p))
    (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ t
        (fun i => E i (x i + referenceUV_imageDisplacement T (γ i)))) =
      (∏ i, referenceDensityTorusImageSign (γ i)) *
        (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ t (fun i => E i (x i))) := by
  intro E
  have h (i : Fin t) : E i (x i + referenceUV_imageDisplacement T (γ i)) =
      referenceDensityTorusImageSign (γ i) • E i (x i) :=
    packet7C3SlowProbe_add_image c L T hT a (β i) (x i) (γ i)
  simp_rw [h]
  rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]

/-- A signed BBF row uses each contracted endpoint once across the tree
edges and the residual determinant, and each slow endpoint once in the
surviving alternating form. -/
theorem packet7C3OccupiedMarkedDensity_mul_slotFactors
    {V : Type*} [Fintype V] [LinearOrder V] {m d t : ℕ}
    (A : GaussianOccurrenceFamily V (m+m+t)) (E E' : Fin t → GeneratorSpace d)
    (C C' : Matrix (Fin m) (Fin m) ℂ) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory m S.toList.length)
    (b w : Fin m → ℂ) (v : ℂ)
    (hC : ∀ i k, C' i k = b i * C i k * w k)
    (hE : (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t E') =
      v * (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t E)) :
    referenceUV_markedDensity A id id E' C' u S H =
      (((∏ i, b i) * ∏ k, w k) * v) * referenceUV_markedDensity A id id E C u S H := by
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have hContract : contractionCovarianceProduct C' H *
      (∫ p in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C' p H).det) =
      ((∏ i, b i) * ∏ k, w k) * (contractionCovarianceProduct C H *
        ∫ p in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C p H).det) := by
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro p _
    exact referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex
      C C' b w hC p
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)),
    show (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S A.blackVertex A.whiteVertex C' p H).det) =
      (∫ p in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C' p H).det) from rfl,
    hContract, hE]
  dsimp only [I]
  ring

end TiltedIsing.Impl.Reference

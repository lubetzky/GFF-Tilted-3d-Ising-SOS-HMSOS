-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import Mathlib.Tactic

/-! # Signed changes of representatives in an occupied centered history -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed integrand of an occupied centered history pays the
image sign of each original occurrence exactly once. Integrated
occurrences contribute through the tree or residual matrix, and
surviving occurrences contribute through a linear two-field readout. -/
theorem nativeCenteredPairHistory_apply_add_images
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (S : Finset (ForestPair V)) (H : ContractionHistory m S.toList.length)
    (bv wv : Fin m → V) (χ ψ : Fin m → Bool)
    (u v : Fin m → ℝ × ℝ) (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ)
    (γ δ : Fin m → ℤ × ℤ) (ε : Fin 2 → ℤ × ℤ)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let K (u v : Fin m → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      packet7C3RetainedPositionProbe c L T a (χ p,true) (u p) (phiIdx l false) *
        (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
        packet7C3RetainedPositionProbe c L T a (ψ q,false) (v q) (phiIdx l true)
    let F (y : Fin 2 → ℝ × ℝ) := read
      (ExteriorAlgebra.ιMulti ℂ 2
        (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y l)))
    let J (C : Matrix (Fin m) (Fin m) ℂ) :=
      (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S bv wv C p H).det) * contractionCovarianceProduct C H
    let u' p := u p + referenceUV_imageDisplacement T (γ p)
    let v' p := v p + referenceUV_imageDisplacement T (δ p)
    let y' p := y p + referenceUV_imageDisplacement T (ε p)
    F y' * J (K u' v') =
      (((∏ i, referenceDensityTorusImageSign (γ i)) *
        ∏ i, referenceDensityTorusImageSign (δ i)) *
        ∏ i, referenceDensityTorusImageSign (ε i)) * (F y * J (K u v)) := by
  classical
  intro c s T a K F J u' v' y'
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  let A i := referenceDensityTorusImageSign (γ i)
  let B i := referenceDensityTorusImageSign (δ i)
  let E i := referenceDensityTorusImageSign (ε i)
  have hK (p q : Fin m) : K u' v' p q = A p * K u v p q * B q := by
    simp only [K, Matrix.of_apply, u', v', nativeCenteredRetainedProbe_add_image c L T hT,
      Pi.smul_apply, smul_eq_mul, A, B, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hF : F y' = (∏ l, E l) * F y := by
    simp only [F, y', nativeCenteredRetainedProbe_add_image c L T hT, E,
      AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
  have hJ : J (K u' v') = ((∏ i, A i) * ∏ i, B i) * J (K u v) := by
    unfold J
    simp only [mul_comm (∫ _ in _, _) (contractionCovarianceProduct _ _),
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    simpa only [← mul_assoc] using
      referenceUV_bbfContraction_mul_endpointFactors S H bv wv (K u v) (K u' v') A B hK s
  rw [hF, hJ]
  dsimp only [A, B, E]
  ring

/-- The signed integrand of an occupied centered history pays the
image sign of each original occurrence exactly once. Integrated
occurrences contribute through the tree or residual matrix, and
surviving occurrences contribute through the actual outgoing probe. -/
theorem nativeCenteredPairHistory_add_images
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (S : Finset (ForestPair V)) (H : ContractionHistory m S.toList.length)
    (bv wv : Fin m → V) (χ ψ : Fin m → Bool)
    (u v : Fin m → ℝ × ℝ) (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ)
    (γ δ : Fin m → ℤ × ℤ) (ε : Fin 2 → ℤ × ℤ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let K (u v : Fin m → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      packet7C3RetainedPositionProbe c L T a (χ p,true) (u p) (phiIdx l false) *
        (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
        packet7C3RetainedPositionProbe c L T a (ψ q,false) (v q) (phiIdx l true)
    let F (y : Fin 2 → ℝ × ℝ) := nativeOutgoingProbe D g w L (j+1)
      (ExteriorAlgebra.ιMulti ℂ 2
        (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y l)))
    let J (C : Matrix (Fin m) (Fin m) ℂ) :=
      (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S bv wv C p H).det) * contractionCovarianceProduct C H
    let u' p := u p + referenceUV_imageDisplacement T (γ p)
    let v' p := v p + referenceUV_imageDisplacement T (δ p)
    let y' p := y p + referenceUV_imageDisplacement T (ε p)
    F y' * J (K u' v') =
      (((∏ i, referenceDensityTorusImageSign (γ i)) *
        ∏ i, referenceDensityTorusImageSign (δ i)) *
        ∏ i, referenceDensityTorusImageSign (ε i)) * (F y * J (K u v)) :=
  nativeCenteredPairHistory_apply_add_images D g w L hL j x τ S H bv wv χ ψ u v β y γ δ ε
    (nativeOutgoingProbe D g w L (j+1))

end TiltedIsing.Impl.Reference.Packet7R1

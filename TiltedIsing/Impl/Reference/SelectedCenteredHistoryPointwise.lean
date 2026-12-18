-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPinnedHistory
import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Tactic

/-! # Signed limit of the area-normalized occupied integrand -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At fixed incoming positions the area-normalized occupied history
tends to the signed planar history. The finite subtraction in each
matrix entry converges inside the same interpolation determinant. -/
theorem tendsto_nativeCenteredOccupiedHistoryTest_area
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ < 1)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let pos k := y (pick k).1 (.inl (pick k).2)
    let C := Matrix.of fun p q =>
      let k : ℤˣ := if χ p then 1 else -1
      let F := Q.shellMultiplier c j (nativeStepRatio D g j) k
      let d := s⁻¹ • (pos (.inr (.inl q)) - pos (.inl p))
      if χ p = ψ q then -(Q.sqrtDisc : ℂ) / (s : ℂ) *
        (shellInverseFourierInterpolation F d +
          (if k = w then τ else 0) *
            shellInverseFourierInterpolation
              (fun p => F p ^ 2 * (sourceBilinearPhase p p x - sourceBilinearPhase 0 0 x)) d)
      else 0
    let B := (decide (w = 1), true)
    let W := (decide (w = 1), false)
    let R := nativeCarry D j g * ((s * Q.sqrtDisc : ℝ) : ℂ) *
      (if β 0 = B ∧ β 1 = W then 1 else if β 0 = W ∧ β 1 = B then -1 else 0)
    let bv p := (pick (.inl p)).1
    let wv q := (pick (.inr (.inl q))).1
    Tendsto (fun L : ℝ => ((s*L : ℝ) : ℂ)^2 *
      nativeCenteredOccupiedHistoryTest D g w L j x τ S H pick χ ψ β y)
      atTop (𝓝 (R * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S bv wv C p H).det) * contractionCovarianceProduct C H))) := by
  classical
  intro Q c s pos C B W R bv wv
  let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
  let K (L : ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
    packet7C3RetainedPositionProbe c L (s*L) a (χ p,true) (pos (.inl p)) (phiIdx l false) *
      (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
      packet7C3RetainedPositionProbe c L (s*L) a (ψ q,false) (pos (.inr (.inl q))) (phiIdx l true)
  let O (L : ℝ) := ((s*L : ℝ) : ℂ)^2 * nativeOutgoingProbe D g w L (j+1)
    (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => packet7C3RetainedPositionProbe c L (s*L) a (β i) (pos (.inr (.inr i)))))
  have hK (p q : Fin m) :
      Tendsto (fun L => K L p q) atTop (𝓝 (C p q)) :=
    tendsto_nativeCenteredRetainedProbe_contract D g w j hz x τ (χ p) (ψ q)
      (pos (.inl p)) (pos (.inr (.inl q)))
  have hK' : Tendsto (fun L => fun p q => K L p q) atTop (𝓝 (fun p q => C p q)) :=
    tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr (hK p)
  have hO : Tendsto O atTop (𝓝 R) :=
    tendsto_nativeOutgoingProbe_retainedPair_signed D g w j β (pos ∘ Sum.inr ∘ Sum.inr)
  let J (M : Fin m → Fin m → ℂ) :=
    (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S bv wv (Matrix.of M) p H).det)
  let P (M : Fin m → Fin m → ℂ) := contractionCovarianceProduct (Matrix.of M) H
  have hJ : Continuous J := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      (((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
        (continuous_forestEdgeParameters _ _ S)).comp continuous_snd)).mul
        ((continuous_apply_apply (ρ := fun (_ _ : Fin m) => ℂ)
          (contractionResidualBlack H i) (contractionResidualWhite H k)).comp continuous_fst)
  have hP : Continuous P :=
    referenceUV_continuous_covarianceProduct Matrix.of
      (fun i k => (continuous_apply k).comp (continuous_apply i)) H
  have ht := hO.mul (((hJ.tendsto _).comp hK').mul ((hP.tendsto _).comp hK'))
  refine ht.congr fun L => ?_
  change (O L * _) = _
  dsimp only [O, Function.comp_apply]
  rw [mul_assoc]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1

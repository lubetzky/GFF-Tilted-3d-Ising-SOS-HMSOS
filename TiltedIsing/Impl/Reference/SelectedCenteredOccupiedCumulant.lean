-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupied
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.Reference.SelectedCenteredLine
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # Signed cumulant on the occupied restored shell -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A balanced placement in the finite native pencil is exactly its
signed BBF sum on the restored positions. Both surviving probes and
contracted occurrences retain their order in the original words. -/
theorem nativeCenteredRestoredCumulant_eq_signedHistories
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m t d : ℕ}
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (A : GaussianOccurrenceFamily V (m+m+t)) (heven : ∀ i, Even (A.words i).length)
    (χ ψ : Fin m → Bool) (u v : Fin m → ℝ × ℝ) (E : Fin t → GeneratorSpace d) :
    let Q := packet7C3Parameters G
    let c := packet7InitialRadius G
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
    let B h l := packet7C3RetainedPositionProbe c L T a (χ h,true) (u h) (phiIdx l false)
    let W k l := packet7C3RetainedPositionProbe c L T a (ψ k,false) (v k) (phiIdx l true)
    let C l := nativeReceivingCovariance G g L j l *
      (1 + τ * nativeCenteredCovarianceDirection G g w L j x l)
    let F := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k => ∑ l, B h l * C l * W k l
    gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (A.insertion (F ∘ gaussianPhysicalSourceVectors id id E)) =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex,
          (((A.wickSign * (contractionHistorySign H : ℂ)) * contractionCovarianceProduct K H *
            ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S A.blackVertex A.whiteVertex K p H).det) •
            ExteriorAlgebra.ιMulti ℂ t E) := by
  classical
  intro Q c s T a B W C F K
  have hword (i : V) :
      A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) i =
        ExteriorAlgebra.map F (A.insertion (gaussianPhysicalSourceVectors id id E) i) :=
    (A.insertion_map_linear F _ i).symm
  rw [show A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) =
      (fun i => ExteriorAlgebra.map F (A.insertion (gaussianPhysicalSourceVectors id id E) i))
    from funext hword]
  rw [referenceUV_covarianceCumulant_linear]
  have hK : (Matrix.of fun h k => ∑ l, ∑ l', B h l * Matrix.diagonal C l l' * W k l') = K := by
    ext h k
    simp [Matrix.of_apply, K, Matrix.diagonal_apply, mul_ite, ite_mul]
  rw [hK, A.physical_tree_expansion id id E K heven, Matrix.submatrix_id_id]

/-- The signed bound uses the full determinant. The pointwise plane
limit of the same centered history keeps that determinant and the
placement and cofactor signs. The two phases are subtracted on the
finite pencil before taking its entrywise limit. -/
theorem tendsto_nativeCenteredRestoredMarkedHistory
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m t d : ℕ}
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio G g j‖ < 1)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (A : GaussianOccurrenceFamily V (m+m+t)) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (χ ψ : Fin m → Bool) (u v : Fin m → ℝ × ℝ)
    (E : Fin t → GeneratorSpace d) (U : Finset (Fin (2*d))) :
    let Q := packet7C3Parameters G
    let c := packet7InitialRadius G
    let s := c/2
    let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
    let C (L : ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k => ∑ l,
      packet7C3RetainedPositionProbe c L (s*L) a (χ h,true) (u h) (phiIdx l false) *
      (nativeReceivingCovariance G g L j l * (1 + τ * nativeCenteredCovarianceDirection G g w L j x l)) *
      packet7C3RetainedPositionProbe c L (s*L) a (ψ k,false) (v k) (phiIdx l true)
    let F (k : ℤˣ) := Q.shellMultiplier c j (nativeStepRatio G g j) k
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k =>
      if χ h = ψ k then
        let ω : ℤˣ := if χ h then 1 else -1
        let y := s⁻¹ • (v k-u h)
        (-(Q.sqrtDisc : ℂ) / (s : ℂ)) *
          (shellInverseFourierInterpolation (F ω) y +
            (if ω = w then τ else 0) * shellInverseFourierInterpolation
              (fun p => F ω p ^ 2 * (sourceBilinearPhase p p x - sourceBilinearPhase 0 0 x)) y)
      else 0
    Tendsto (fun L => referenceUV_markedDensity A id id E (C L) U S H) atTop
      (𝓝 (referenceUV_markedDensity A id id E K U S H)) := by
  intro Q c s a C F K
  have hC : Tendsto (fun L h k => C L h k) atTop (𝓝 (fun h k => K h k)) := by
    apply tendsto_pi_nhds.mpr
    intro h
    apply tendsto_pi_nhds.mpr
    intro k
    exact tendsto_nativeCenteredRetainedProbe_contract G g w j hz x τ (χ h) (ψ k) (u h) (v k)
  have h := referenceUV_markedDensity_continuous A E U (fun M : Fin m → Fin m → ℂ => Matrix.of M)
    (fun h k => (continuous_apply k).comp (continuous_apply h)) S hS H
  exact (h.tendsto (fun h k => K h k)).comp hC

end TiltedIsing.Impl.Reference.Packet7R1

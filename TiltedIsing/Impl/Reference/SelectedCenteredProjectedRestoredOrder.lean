-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedAtom
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedWords
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.FreeInsertion
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # The centered source and ordinary words on one restored product -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At each ordinary word tuple the actual centered insertion is the
difference of two connected integrals on the single restored C.3
carrier. The source is the distinguished bilinear block and the
contact multiplier is the exact finite probe phase. The normalization
counts the ordinary vertices and divides the incoming source field
once (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredProjectedWordTest_centeredAtom_eq_restoredCumulants
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L s : ℝ)
    (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)] (a : ℂ) (ha : a ≠ 0)
    (j : ℕ) (hd : nativeDivisor D g j ≠ 0)
    (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    {I : Type*} (f : I → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ)
    {r : ℕ} (p : Fin r → I) :
    let c := packet7InitialRadius D
    let T := s*L
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let d : Fin (r+1) → ℕ := Fin.cons 2 (f ∘ p)
    let B : Fin 2 → Bool × Bool := fun l => (decide (w = 1), l = 1)
    let γ : ∀ i, Fin (d i) → Bool × Bool := Fin.cons B (fun i => β (p i))
    let Y := (ℝ × ℝ) × (ℝ × ℝ)
    let R (v : Y) : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
      VectorMeasure.dirac (Sum.elim (fun l => if l = 0 then s • v.1 else s • v.2)
        Fin.elim0) (-((s : ℂ)*a)^2)
    let M (v : Y) : ∀ i, VectorMeasure ((Fin (d i) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
      Fin.cons (R v) (fun i => U (p i))
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let A (v : Y) := ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (d i) (fun l =>
        packet7C3RetainedPositionProbe c L T a (γ i l) (y i (.inl l))))))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient T (M v i))]
    let p₀ := adaptedMode L (0,0)
    nativeCenteredProjectedWordTest D g L j T a V f β U read p =
      (r.factorial : ℂ)⁻¹ * (A x - sourceBilinearPhase p₀ p₀ x * A 0) := by
  intro c T X V d B γ Y R M C A p₀
  let K := centeredCumulantTest C read (n := r+1)
  let S (v : Y) := nativeCenteredPairedWord c L T a B (R v)
  let Z (i : Fin r) := nativeCenteredPairedWord c L T a (β (p i)) (U (p i))
  have hA (v : Y) : A v = K (Fin.cons (S v) Z) := by
    letI hFinite (i : Fin (r+1)) : IsFiniteMeasure (M v i).variation := by
      refine Fin.cases (motive := fun i => IsFiniteMeasure (M v i).variation) ?_ (fun k => ?_) i
      · change IsFiniteMeasure (R v).variation
        dsimp only [R]
        infer_instance
      · change IsFiniteMeasure (U (p k)).variation
        infer_instance
    have hAeq : A v = centeredPairedTupleIntegral c L T a γ (M v) K := by
      unfold A centeredPairedTupleIntegral
      apply VectorMeasure.integral_congr_ae
      exact Filter.Eventually.of_forall fun y => (centeredCumulantTest_apply C read _).symm
    let W : Fin (r+1) → Alg (irDim c L) := Fin.cons (S v) Z
    have hWords : (fun i => nativeCenteredPairedWord c L T a (γ i) (M v i)) = W := by
      funext i
      refine Fin.cases (motive := fun i => nativeCenteredPairedWord c L T a (γ i) (M v i) =
        W i) ?_ (fun k => ?_) i
      · rfl
      · rfl
    rw [hAeq, centeredPairedTupleIntegral_eq, hWords]
  have hRoot (v : Y) : S v = rescaleEven (nativeDivisor D g j)⁻¹
      (nativeReceivingBilinear D g w L j (VectorMeasure.dirac v 1)) :=
    nativeCenteredPairedWord_dilatedSourceAtom D g w L s hL hs a ha j hd v
  have hp : nativeOutgoingProbe D g w L j X = sourceBilinearPhase p₀ p₀ x := by
    rw [nativeOutgoingProbe_nativeReceivingBilinear D g w hL j hn hd]
    simp only [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one, p₀]
  have hJ : rescaleEven (nativeDivisor D g j)⁻¹ V =
      S x - sourceBilinearPhase p₀ p₀ x • S 0 := by
    simp only [V, X, hp, map_sub, map_smul, hRoot, nativeReceivingBilinear_contact]
  rw [hA x, hA 0]
  dsimp only [nativeCenteredProjectedWordTest]
  rw [centeredPairedTupleIntegral_eq]
  change (r.factorial : ℂ)⁻¹ * K.curryLeft (rescaleEven (nativeDivisor D g j)⁻¹ V) Z = _
  rw [hJ, map_sub, map_smul]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1

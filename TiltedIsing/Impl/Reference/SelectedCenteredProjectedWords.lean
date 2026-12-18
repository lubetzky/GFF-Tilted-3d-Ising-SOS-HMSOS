-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedRoot
public import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneInput
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # The signed rooted orders of the actual first native interaction -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredCumulantTest_curryLeft_apply {m r : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (read : Alg m →ₗ[ℂ] ℂ) (J : Alg m) (Z : Fin r → Alg m) :
    ((centeredCumulantTest C read).curryLeft J) Z =
      read (phiEmbed (gaussianCovarianceJointCumulant C
        (Fin.cons (splitAlg (substitute J)) (fun i => splitAlg (substitute (Z i)))))) := by
  change (centeredCumulantTest C read) (Fin.cons J Z) = _
  rw [centeredCumulantTest_apply]
  apply congrArg (fun X => read (phiEmbed (gaussianCovarianceJointCumulant C X)))
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private noncomputable def centeredPairedTupleIntegral
    {r : ℕ} {f : Fin r → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (F : MultilinearMap ℂ (fun _ : Fin r => Alg (irDim c L)) ℂ) : ℂ :=
  ∫ᵛ y, F (fun i => ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
    packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient T (U i))]

private theorem centeredPairedTupleIntegral_eq
    {r : ℕ} {f : Fin r → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ) [∀ i, IsFiniteMeasure (U i).variation]
    (F : MultilinearMap ℂ (fun _ : Fin r => Alg (irDim c L)) ℂ) :
    centeredPairedTupleIntegral c L T a β U F =
      F (fun i => nativeCenteredPairedWord c L T a (β i) (U i)) := by
  let ν (i : Fin r) := referenceUV_restoreCoefficient T (U i)
  let X (i : Fin r) (y : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l => packet7C3RetainedPositionProbe c L T a (β i l) (y (.inl l)))
  letI finiteOrdinary (i : Fin r) : IsFiniteMeasure (ν i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  have hInt (i : Fin r) (u : Finset (Fin (4*irDim c L))) :
      (ν i).Integrable (fun y => (basis (irDim c L)).coord u (X i y)) :=
    nativeCentered_wordCoord_integrable c L T a (β i) (U i) u
  exact referenceUV_coefficientProduct_pair_multilinear ν (basis (irDim c L)) F X hInt

/-- The ordinary word tuple with its genuine incoming coefficients.
The source is fixed at the distinguished root in the native fields,
and the factorial counts only the ordinary vertices. -/
noncomputable def nativeCenteredProjectedWordTest
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (T : ℝ)
    [Fact (0 < T)] (a : ℂ) (V : Alg (irDim (packet7InitialRadius D) L))
    {I : Type*} (f : I → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ)
    {r : ℕ} (p : Fin r → I) : ℂ :=
  let c := packet7InitialRadius D
  let J := rescaleEven (nativeDivisor D g j)⁻¹ V
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  let F := (centeredCumulantTest C read).curryLeft J
  (r.factorial : ℂ)⁻¹ * centeredPairedTupleIntegral c L T a (fun i => β (p i)) (fun i => U (p i)) F

/-- At fixed ordinary order the signed position tests sum to the
rooted Gaussian coefficient of the localized native input, on
every linear output test. -/
theorem nativeCenteredProjectedWordTest_hasSum_of_input
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (T : ℝ)
    [Fact (0 < T)] (a : ℂ) (V : Alg (irDim (packet7InitialRadius D) L))
    {I : Type*} (f : I → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) (r : ℕ) :
    let c := packet7InitialRadius D
    let Y i := nativeCenteredPairedWord c L T a (β i) (U i)
    let b := basis (irDim c L)
    (∀ u, Summable (fun i => ‖b.coord u (Y i)‖)) →
    (∀ u, HasSum (fun i => b.coord u (Y i)) (b.coord u (nativeCenteredPositionInput D g L j))) →
    HasSum (fun p : Fin r → I => nativeCenteredProjectedWordTest D g L j T a V f β U read p)
      (read (nativeCenteredProjectedCumulant D g L j V r)) := by
  intro c Y b hAbs hInput
  let m := irDim c L
  let J := rescaleEven (nativeDivisor D g j)⁻¹ V
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  let K : MultilinearMap ℂ (fun _ : Fin (r+1) => Alg m) ℂ := centeredCumulantTest C read
  let F := K.curryLeft J
  have hSum := hasSum_basis_multilinear b F Y (nativeCenteredPositionInput D g L j) hAbs hInput
  have hTarget : read (nativeCenteredProjectedCumulant D g L j V r) =
      (r.factorial : ℂ)⁻¹ * F (fun _ => nativeCenteredPositionInput D g L j) := by
    change _ = (r.factorial : ℂ)⁻¹ * ((centeredCumulantTest C read).curryLeft J) _
    rw [centeredCumulantTest_curryLeft_apply]
    simp only [nativeCenteredProjectedCumulant, J, C, map_smul, smul_eq_mul]
  rw [hTarget]
  refine (hSum.mul_left _).congr_fun fun p => ?_
  unfold nativeCenteredProjectedWordTest
  exact congrArg ((r.factorial : ℂ)⁻¹ * ·)
    (centeredPairedTupleIntegral_eq c L T a (fun i => β (p i)) (fun i => U (p i)) F)

/-- For each fixed tuple of genuine ordinary words, the root is the
Haar-restored displacement minus its finite probe contact. The
identity tests every outgoing coordinate before summing ordinary
orders or taking a plane limit. -/
theorem nativeCenteredProjectedWordTest_centeredAtom_eq_rootHaar
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) [hL : Fact (0 < L)]
    (j : ℕ) (hd : nativeDivisor D g j ≠ 0)
    (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (T : ℝ) [Fact (0 < T)] (a : ℂ)
    {I : Type*} (f : I → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ)
    {r : ℕ} (p : Fin r → I) :
    let c := packet7InitialRadius D
    let p₀ := adaptedMode L (0,0)
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let W (y : ∀ i, (Fin (f (p i)) ⊕ Fin 0) → ℝ × ℝ) (i : Fin r) :=
      ExteriorAlgebra.ιMulti ℂ (f (p i)) (fun l =>
        packet7C3RetainedPositionProbe c L T a (β (p i) l) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U (p i)))
    let J (q : ReferenceUVSquareTorus L) := nativeCenteredRootHaarWord c L w x q -
      sourceBilinearPhase p₀ p₀ x • nativeCenteredRootHaarWord c L w 0 q
    nativeCenteredProjectedWordTest D g L j T a V f β U read p = (r.factorial : ℂ)⁻¹ *
      ∫ᵛ y, (∫ q : ReferenceUVSquareTorus L, read (phiEmbed (gaussianCovarianceJointCumulant C
        (Fin.cons (splitAlg (substitute (J q))) (fun i => splitAlg (substitute (W y i)))))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro c p₀ X V C W μ J
  let m := irDim c L
  let K : MultilinearMap ℂ (fun _ : Fin (r+1) => Alg m) ℂ := centeredCumulantTest C read
  let rootTest (Z : Fin r → Alg m) : Alg m →ₗ[ℂ] ℂ :=
    { toFun := fun Y => K.curryLeft Y Z
      map_add' := fun Y Y' => by rw [map_add]; rfl
      map_smul' := fun a Y => by rw [map_smul]; rfl }
  have hTest (Z : Fin r → Alg m) (Y : Alg m) :
      rootTest Z Y = read (phiEmbed (gaussianCovarianceJointCumulant C
        (Fin.cons (splitAlg (substitute Y)) (fun i => splitAlg (substitute (Z i)))))) := by
    change K (Fin.cons Y Z) = _
    rw [centeredCumulantTest_apply]
    apply congrArg (fun V => read (phiEmbed (gaussianCovarianceJointCumulant C V)))
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  unfold nativeCenteredProjectedWordTest centeredPairedTupleIntegral
  apply congrArg ((r.factorial : ℂ)⁻¹ * ·)
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with y
  change rootTest (W y) (rescaleEven (nativeDivisor D g j)⁻¹ V) = _
  have h := nativeCenteredAtom_rootHaarPairing D g w L j hd hn x (rootTest (W y))
  exact h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => hTest (W y) (J q)))

/-- On the selected shell-zero input the word summation represents
the actual localized rooted coefficients. The same incoming measures
have the signed plane limits and the degree-weighted budget. -/
theorem selectedCenteredZero_projectedWordTest_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ l, Filter.Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l))
          Filter.atTop (nhds 0)) ∧
        (∑' l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
          (∫⁻ y, referencePlanar_steinerWeight κ y ∂(V l).variation)) ≤ ENNReal.ofReal (C*‖g‖) ∧
        ∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          ∀ (S : Alg (irDim c L)) (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (r : ℕ),
            HasSum (fun p : Fin r → NativeCenteredZeroIndex =>
              nativeCenteredProjectedWordTest D g L 0 T a S nativeCenteredZeroDegree
                nativeCenteredZeroColors (U L) read p)
              (read (nativeCenteredProjectedCumulant D g L 0 S r)) := by
  obtain ⟨d,C,κ,L₀,hd,hC,hκ,H⟩ := selectedCenteredZero_planeInputMass P ρ hρ
  refine ⟨d,C,κ,hd,hC,hκ,?_⟩
  intro i g hg D c t a
  obtain ⟨_,_,_,_,U,V,hU,_,hlim,hActual,_,hPlane⟩ := H i g hg
  refine ⟨U,V,hlim,hPlane,?_⟩
  intro L hL hSide T S read r
  letI period : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  letI finiteIncoming (l : NativeCenteredZeroIndex) : IsFiniteMeasure (U L l).variation := hU L l
  exact nativeCenteredProjectedWordTest_hasSum_of_input D g L 0 T a S
    nativeCenteredZeroDegree nativeCenteredZeroColors (U L) read r
    (hActual L hL hSide).1 (hActual L hL hSide).2

end TiltedIsing.Impl.Reference.Packet7R1

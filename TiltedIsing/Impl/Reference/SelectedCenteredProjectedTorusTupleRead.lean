-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusRead
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusTail
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedRestoredOrder
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedWords
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic

/-! # The normalized finite retained tests of the actual centered tuple -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredDirac_smul_one {Y : Type*} [MeasurableSpace Y] (x : Y) (a : ℂ) :
    VectorMeasure.dirac x a = a • VectorMeasure.dirac x 1 := by
  apply VectorMeasure.ext
  intro S hS
  by_cases hx : x ∈ S <;> simp [hS, hx]

/-- The actual shell-zero centered cumulant tuple, tested by a
translation-invariant readout that kills the scalar part, equals the
signed normalized retained sum with its Haar area and source
normalization restored. -/
theorem nativeCenteredZeroWordTest_eq_torusTuple_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g 0‖ ≤ 1/2) (hd : nativeDivisor D g 0 ≠ 0)
    (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) (hread : read 1 = 0)
    {r : ℕ} (p : Fin r → NativeCenteredZeroIndex) :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let σ : ℂ := -((t : ℂ)*a)^2
    let X := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L 0 X) • nativeSourceUnit D g w L 0
    let test := nativeCenteredRetainedRead c L T a read
    (∀ n γ (y : Fin n → ℝ × ℝ) z, test n γ (fun i => y i+z) = test n γ y) →
    nativeCenteredProjectedWordTest D g L 0 T a V nativeCenteredZeroDegree
      nativeCenteredZeroColors U read p =
      σ * (T : ℂ)^2 * (r.factorial : ℂ)⁻¹ *
        ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x U test p K := by
  classical
  intro c t T a σ X V test hTest
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (by positivity [(packet7C3Parameters D).sqrtDisc_pos] :
      0 < t^3 * (packet7C3Parameters D).sqrtDisc)).ne')
  let d : Fin (r+1) → ℕ := Fin.cons 2 (nativeCenteredZeroDegree ∘ p)
  let β : ∀ i, Fin (d i) → Bool × Bool := Fin.cons (fun l : Fin 2 => (decide (w = 1), l = 1))
    (fun i => nativeCenteredZeroColors (p i))
  let Y := (ℝ × ℝ) × (ℝ × ℝ)
  let pos (v : Y) : (Fin 2 ⊕ Fin 0) → ℝ × ℝ := Sum.elim
    (fun l => if l = 0 then t • v.1 else t • v.2) Fin.elim0
  let C := Matrix.diagonal (nativeReceivingCovariance D g L 0)
  let B (v : Y) (a₀ : ℂ) : ∀ i, VectorMeasure ((Fin (d i) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    Fin.cons (VectorMeasure.dirac (pos v) a₀) (fun i => U (p i))
  let finiteIncoming (v : Y) (a₀ : ℂ) (i : Fin (r+1)) : IsFiniteMeasure (B v a₀ i).variation := by
    refine Fin.cases (motive := fun i => IsFiniteMeasure (B v a₀ i).variation) ?_ (fun k => ?_) i
    · change IsFiniteMeasure (VectorMeasure.dirac (pos v) a₀).variation
      infer_instance
    · change IsFiniteMeasure (U (p k)).variation
      infer_instance
  let F (v : Y) (a₀ : ℂ) := ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (d i) (fun l =>
        packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))))))))
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (B v a₀ i))]
  let τ := sourceBilinearPhase (adaptedMode L (0,0)) (adaptedMode L (0,0)) x
  have hActual : nativeCenteredProjectedWordTest D g L 0 T a V nativeCenteredZeroDegree
      nativeCenteredZeroColors U read p =
      (r.factorial : ℂ)⁻¹ * (F x σ - τ * F 0 σ) :=
    nativeCenteredProjectedWordTest_centeredAtom_eq_restoredCumulants D g w L t hL ht a ha 0 hd hn x
      nativeCenteredZeroDegree nativeCenteredZeroColors U read p
  let M := centeredCumulantTest C read (n := r+1)
  have hF (v : Y) (a₀ : ℂ) :
      F v a₀ = M (fun i => nativeCenteredPairedWord c L T a (β i) (B v a₀ i)) := by
    have hF' : F v a₀ = centeredPairedTupleIntegral c L T a β (B v a₀) M := by
      unfold F centeredPairedTupleIntegral
      apply VectorMeasure.integral_congr_ae
      exact Filter.Eventually.of_forall fun y => (centeredCumulantTest_apply C read _).symm
    have : ∀ i, IsFiniteMeasure (B v a₀ i).variation := finiteIncoming v a₀
    rw [hF', centeredPairedTupleIntegral_eq]
  have hσ (v : Y) : F v σ = σ * F v 1 := by
    rw [hF v σ, hF v 1]
    let Z (a₀ : ℂ) := nativeCenteredPairedWord c L T a
      (fun l : Fin 2 => (decide (w = 1), l = 1)) (VectorMeasure.dirac (pos v) a₀)
    let Q (i : Fin r) := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors (p i)) (U (p i))
    let W (a₀ : ℂ) : Fin (r+1) → Alg (irDim c L) := Fin.cons (Z a₀) Q
    have hcons (a₀ : ℂ) : (fun i => nativeCenteredPairedWord c L T a (β i) (B v a₀ i)) =
        W a₀ := by
      funext i
      refine Fin.cases (motive := fun i => nativeCenteredPairedWord c L T a (β i) (B v a₀ i)
        = W a₀ i) ?_ (fun k => ?_) i
      · rfl
      · simp only [β, B, W, Q, Fin.cons, Fin.cases_succ]
        rfl
    simp only [hcons]
    have hZ : Z σ = σ • Z 1 := by
      unfold Z
      rw [centeredDirac_smul_one (pos v) σ, nativeCenteredPairedWord_smul]
    change M.curryLeft (Z σ) Q = σ * M.curryLeft (Z 1) Q
    rw [hZ, map_smul]
    rfl
  have hEven (i : Fin (r+1)) : Even (d i) := by
    refine Fin.cases (motive := fun i => Even (d i)) even_two (fun k => ?_) i
    change Even (nativeCenteredZeroDegree (p k))
    rcases p k with v | v
    · exact v.1.property.2
    · exact even_two
  let finiteOne (v : Y) (i : Fin (r+1)) : IsFiniteMeasure (B v 1 i).variation :=
    finiteIncoming v 1 i
  have hFsum (v : Y) :
      F v 1 = (T : ℂ)^2 * ∑ K, nativeCenteredProjectedTorusSubsetPair
        D g 0 L 0 β (B v 1) K test :=
    nativeCenteredRestoredCumulant_pair_eq_torusSubsetSum_of_translate D g 0 hL hz hEven 0
      β (B v 1) read hread hTest
  have hsum :
      (∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x U test p K) =
      (∑ K, nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (B x 1) K test) -
        τ * ∑ K, nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (B 0 1) K test := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro K _
    have hpos0 : pos (0 : Y) = 0 := by
      funext l
      rcases l with l | l
      · simp [pos]
      · exact Fin.elim0 l
    unfold nativeCenteredProjectedTorusTupleTerm
    dsimp only
    change _ = nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (B x 1) K test -
      τ * nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β
        (Fin.cons (VectorMeasure.dirac (pos 0) 1) (fun i => U (p i))) K test
    simp only [hpos0, β, B, pos, t, c, τ]
  rw [hActual, hσ x, hσ 0, hFsum x, hFsum 0, hsum]
  simp only [mul_sub, mul_assoc]
  congr 1 <;> ac_rfl

/-- The native lowest-mode probe tests the same normalized signed
finite tuple. Its exterior read kills the scalar and is neutral in
the retained positions. -/
theorem nativeCenteredZeroWordTest_outgoing_eq_torusTuple
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g 0‖ ≤ 1/2) (hd : nativeDivisor D g 0 ≠ 0)
    (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    {r : ℕ} (p : Fin r → NativeCenteredZeroIndex) :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let X := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L 0 X) • nativeSourceUnit D g w L 0
    let read := nativeOutgoingProbe D g w L 1
    let test := nativeCenteredRetainedRead c L T a read
    nativeCenteredProjectedWordTest D g L 0 T a V nativeCenteredZeroDegree
      nativeCenteredZeroColors U read p =
      (-((t : ℂ)*a)^2) * (T : ℂ)^2 * (r.factorial : ℂ)⁻¹ *
        ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x U test p K := by
  classical
  intro c t T a X V read test
  have hread : read 1 = 0 := by
    let i := irEquiv c L (⟨(0,0),hn⟩,w)
    have hc : (basis (irDim c L)).coord {phiIdx i true,phiIdx i false} 1 = 0 := by
      rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hne : ({phiIdx i true,phiIdx i false} : Finset _).Nonempty :=
        ⟨phiIdx i true, by simp⟩
      rw [ite_eq_right (Ne.symm (Finset.nonempty_iff_ne_empty.mp hne))]
    simp only [read, nativeOutgoingProbe, nativeSourceProbe, dite_eq_left hn, LinearMap.smul_apply,
      smul_eq_mul]
    change _ * (_ * (basis (irDim c L)).coord {phiIdx i true,phiIdx i false} 1) = 0
    rw [hc, mul_zero, mul_zero]
  exact nativeCenteredZeroWordTest_eq_torusTuple_of_translate D g w hL hz hd hn x U read hread p
    (nativeCenteredRetainedRead_outgoing_translate D g w hL 0 hn)

/-- The signed sum over the original incoming words recovers one
ordinary order of the actual centered rooted coefficient.
The factorial, the source normalization and the area are those of
the finite projected history. -/
theorem nativeCenteredZeroCumulant_eq_torusOrder_of_input
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g 0‖ ≤ 1/2) (hd : nativeDivisor D g 0 ≠ 0)
    (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) (hread : read 1 = 0)
    (r : ℕ) :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let B l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (U l)
    let X := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L 0 X) • nativeSourceUnit D g w L 0
    let test := nativeCenteredRetainedRead c L T a read
    (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) →
    (∀ u, HasSum (fun l => (basis _).coord u (B l))
      ((basis _).coord u (nativeCenteredPositionInput D g L 0))) →
    (∀ n γ (y : Fin n → ℝ × ℝ) z, test n γ (fun i => y i+z) = test n γ y) →
    HasSum (fun p : Fin r → NativeCenteredZeroIndex =>
      (-((t : ℂ)*a)^2) * (T : ℂ)^2 * (r.factorial : ℂ)⁻¹ *
        ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x U test p K)
      (read (nativeCenteredProjectedCumulant D g L 0 V r)) := by
  intro c t T a B X V test hAbs hInput hTest
  have he : ∀ p : Fin r → NativeCenteredZeroIndex,
      nativeCenteredProjectedWordTest D g L 0 T a V nativeCenteredZeroDegree
        nativeCenteredZeroColors U read p =
      (-((t : ℂ)*a)^2) * (T : ℂ)^2 * (r.factorial : ℂ)⁻¹ *
        ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x U test p K :=
    fun p => nativeCenteredZeroWordTest_eq_torusTuple_of_translate D g w hL hz hd hn x U read hread p hTest
  rw [← funext he]
  exact nativeCenteredProjectedWordTest_hasSum_of_input D g L 0 T a V
    nativeCenteredZeroDegree nativeCenteredZeroColors U read r hAbs hInput

/-- On one selected disc, the ordinary coefficients used for the
period-uniform retained-test majorant also reconstruct each signed
rooted order with a translation-invariant finite readout. -/
theorem selectedCenteredZeroCumulant_torusOrders
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a₀ : ℝ) (ha₀ : 1 ≤ a₀) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hU : ∀ L l, IsFiniteMeasure (U L l).variation)
        (M : (n : ℕ) → (Fin (n+1) → NativeCenteredZeroIndex) → ℝ≥0∞),
        (∀ n, (∑' p, M n p) ≤ ENNReal.ofReal (C*‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L), ‖adaptedMode L (0,0)‖ ≤ c →
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          letI : ∀ l, IsFiniteMeasure (U L l).variation := hU L
          ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ))
            (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ),
          (∀ n γ, Measurable (test n γ)) → (∀ n γ y, ‖test n γ y‖ ≤ a₀^n) →
          ∀ (n : ℕ) (p : Fin (n+1) → NativeCenteredZeroIndex),
          ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
            nativeCenteredProjectedTorusTupleMass D g w L x (U L) test p ≤ M n p) ∧
        ∀ (L : ℝ), 0 < L → ∀ hSide : 1 ≤ t*L,
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          letI : ∀ l, IsFiniteMeasure (U L l).variation := hU L
          ((0 : ℤ),(0 : ℤ)) ∈ irModes c L →
          ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
          read 1 = 0 →
          let X := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
          let V := X - (nativeOutgoingProbe D g w L 0 X) • nativeSourceUnit D g w L 0
          let test := nativeCenteredRetainedRead c L T a read
          (∀ n γ (y : Fin n → ℝ × ℝ) z, test n γ (fun i => y i+z) = test n γ y) →
          ∀ r : ℕ,
          HasSum (fun p : Fin r → NativeCenteredZeroIndex =>
            (-((t : ℂ)*a)^2) * (T : ℂ)^2 * (r.factorial : ℂ)⁻¹ *
              ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x (U L) test p K)
            (read (nativeCenteredProjectedCumulant D g L 0 V r)) := by
  obtain ⟨d,C,hd,hC,H⟩ := selectedCenteredZero_projectedTorusTail P a₀ ha₀
  obtain ⟨dz,Cz,hdz,_,Hz⟩ := selectedNativeUV_kinetic_le P
  refine ⟨min d dz,C,lt_min hd hdz,hC,?_⟩
  intro i g hg D c t a
  obtain ⟨U,_,M,hU,_,_,hInput,hMass,hDom⟩ := H i g (hg.trans_le (min_le_left _ _))
  obtain ⟨_,hz,hdiv⟩ := Hz i g (hg.trans_le (min_le_right _ _))
  refine ⟨U,hU,M,hMass,?_,?_⟩
  · intro L hL hSide hp w x test hm hb n p
    have : ∀ l, IsFiniteMeasure (U L l).variation := hU L
    exact hDom L hL hSide hp w x test hm hb n p
  · intro L hL hSide T hn w x read hread X V test hTest r
    have : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨zero_lt_one.trans_le hSide⟩
    have : ∀ l, IsFiniteMeasure (U L l).variation := hU L
    exact nativeCenteredZeroCumulant_eq_torusOrder_of_input D g w hL hz hdiv hn x (U L) read hread r
      (hInput L hL hSide).1 (hInput L hL hSide).2 hTest

end TiltedIsing.Impl.Reference.Packet7R1

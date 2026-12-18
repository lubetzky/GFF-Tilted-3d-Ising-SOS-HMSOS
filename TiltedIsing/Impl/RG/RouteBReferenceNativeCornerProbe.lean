-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVProbeWord
import TiltedIsing.Impl.Reference.NativeSeedProbeMass
import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Native corner tests in common zero-momentum units -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem exteriorCoord_pair_of_eq {d k : ℕ} (hk : k = 2*d)
    {u v : Fin k} (h : u < v) (x y : Fin k → ℂ) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin k))).coord {u,v}
      (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y) =
      x u * y v - x v * y u := by
  subst k
  exact coord_pair_ι_mul_ι h x y

private theorem basis_coord_ordered_pair {m : ℕ} (i : Fin m) (x y : Gen m) :
    (basis m).coord {phiIdx i false, phiIdx i true}
      (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y) =
      x (phiIdx i false) * y (phiIdx i true) - x (phiIdx i true) * y (phiIdx i false) :=
  exteriorCoord_pair_of_eq (d := 2*m) (by omega) (phiIdx_false_lt_true i) x y

private theorem occurrence_nil_cornerMode (c L T : ℝ) (n : ℤ × ℤ) (a : ℂ) (β : Bool × Bool)
    (x : ℝ × ℝ) (hn : n ∈ irModes c L) (w : ℤˣ) (b : Bool) :
    nativeOrdinaryOccurrenceJet c L T a β [] x
      (phiIdx (irEquiv c L (⟨n, hn⟩, w)) b) =
      ((T : ℂ)^2)⁻¹ * (if β.2 then -a⁻¹ else a⁻¹) *
      (if decide (w = 1) = β.1 ∧ b = !β.2 then
        Complex.exp (referenceDensityTorusRawFourierPhase T n (if β.2 then x else -x))
       else 0) := by
  classical
  let J : IRPair c L := (⟨n, hn⟩, w)
  unfold nativeOrdinaryOccurrenceJet
  rw [Finset.sum_apply, Finset.sum_eq_single J]
  · simp only [List.map_nil, List.prod_nil, mul_one, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, phiIdx_inj, true_and, J]
    split_ifs <;> simp_all <;> ring
  · intro j _ hj
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne, mul_zero, mul_zero]
    intro h
    exact hj ((irEquiv c L).injective (phiIdx_inj.mp h).1.symm)
  · simp

/-- The finite-period phases in the raw neutral probe, after removing the
two generator factors and the Haar area. -/
@[expose] noncomputable def routeBNativeCornerModePhase (T : ℝ) (n : ℤ × ℤ) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) (y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (b : Bool) (i : Fin 2) : ℂ :=
  if decide (w = 1) = (β i).1 ∧ b = !(β i).2 then
    Complex.exp (referenceDensityTorusRawFourierPhase T n
      (if (β i).2 then y (.inl i) else -y (.inl i)))
  else 0

/-- The signed determinant of the two fixed-mode exterior test components. -/
@[expose] noncomputable def routeBNativeCornerModeTest (T : ℝ) (n : ℤ × ℤ) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) (y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) : ℂ :=
  let F := routeBNativeCornerModePhase T n w β y
  (if (β 0).2 then -1 else 1) * (if (β 1).2 then -1 else 1) *
    (F true 0 * F false 1 - F false 0 * F true 1)

private theorem measurable_nativeCornerTest (T : ℝ) (n : ℤ × ℤ) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) : Measurable (routeBNativeCornerModeTest T n w β) := by
  have h (b i) : Measurable (fun y => routeBNativeCornerModePhase T n w β y b i) := by
    unfold routeBNativeCornerModePhase
    split_ifs <;> try exact measurable_const
    all_goals unfold referenceDensityTorusRawFourierPhase; fun_prop
  exact measurable_const.mul (((h true 0).mul (h false 1)).sub ((h false 0).mul (h true 1)))

private theorem norm_nativeCornerTest_le (T : ℝ) (n : ℤ × ℤ) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) (y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :
    ‖routeBNativeCornerModeTest T n w β y‖ ≤ 2 := by
  have h (b i) : ‖routeBNativeCornerModePhase T n w β y b i‖ ≤ 1 := by
    unfold routeBNativeCornerModePhase
    split_ifs <;> simp [referenceDensityTorusRawFourierPhase, Complex.norm_exp]
  have hmul (b₁ b₂) : ‖routeBNativeCornerModePhase T n w β y b₁ 0 *
      routeBNativeCornerModePhase T n w β y b₂ 1‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (h _ _) (h _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hs (b : Bool) : ‖(if b then -1 else 1 : ℂ)‖ = 1 := by cases b <;> simp
  unfold routeBNativeCornerModeTest
  simp only [norm_mul, hs, one_mul]
  exact (norm_sub_le _ _).trans (by convert add_le_add (hmul true false) (hmul false true) using 1 <;> norm_num)

/-- The raw probe of a neutral two-leg word is a bounded signed test of its
pinned measure, with the two generator factors and the Haar area combined. -/
theorem routeB_nativeCornerProbe_word_eq (c L T : ℝ) [Fact (0 < T)] (n : ℤ × ℤ)
    (hn : n ∈ irModes c L) (a : ℂ) (w : ℤˣ) (β : Fin 2 → Bool × Bool)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    nativeSourceProbe c L n w w (nativeSuccessorPairedJetWord c L T a β (fun _ => []) U) =
      ((L : ℂ) / (T : ℂ))^2 * a⁻¹^2 *
        ∫ᵛ y, routeBNativeCornerModeTest T n w β y ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  let J : IRPair c L := (⟨n, hn⟩, w)
  let i := irEquiv c L J
  let u : Finset (Fin (4*irDim c L)) := {phiIdx i false, phiIdx i true}
  have hlt : ¬ phiIdx i true < phiIdx i false := not_lt_of_ge (phiIdx_false_lt_true i).le
  have hprobe (Z : Alg (irDim c L)) : nativeSourceProbe c L n w w Z =
      -((L : ℂ)^2) * (basis _).coord u Z := by
    simp only [nativeSourceProbe, hn, ↓reduceDIte, i, J] at hlt ⊢
    rw [if_neg hlt]
    simp only [LinearMap.smul_apply, smul_eq_mul, u, i, J, Finset.pair_comm,
      mul_neg, mul_one]
  rw [hprobe, coord_nativeSuccessorPairedJetWord,
    nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β (fun _ => []) U
      (fun y v => nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u
        (by simpa only [u, Finset.pair_comm] using
          nativeCenteredRetainedTranslation_phiPair_neutral c L T i) 2 β _ y v)]
  let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
  let p : ℂ := -(((T : ℂ)^2)⁻¹)^2 * a⁻¹^2
  have ht (y : X) : nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
      (fun _ => []) (y ∘ Sum.inl) = routeBNativeCornerModeTest T n w β y * p := by
    unfold nativeOrdinaryLabelledRetainedRead
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    rw [basis_coord_ordered_pair]
    have hgen (k : Fin 2) (b : Bool) :
        nativeOrdinaryOccurrenceJet c L T a (β k) [] (y (.inl k)) (phiIdx i b) =
          ((T : ℂ)^2)⁻¹ * (if (β k).2 then -a⁻¹ else a⁻¹) *
            routeBNativeCornerModePhase T n w β y b k :=
      occurrence_nil_cornerMode c L T n a (β k) (y (.inl k)) hn w b
    simp only [Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply, hgen, routeBNativeCornerModeTest, p]
    cases h0 : (β 0).2 <;> cases h1 : (β 1).2 <;>
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, one_mul] <;> ring
  simp only [List.map_nil]
  simp_rw [ht, mul_comm _ p]
  rw [referenceUV_pair_const_mul U _ (Integrable.of_bound
    (measurable_nativeCornerTest T n w β).aestronglyMeasurable 2
    (Eventually.of_forall (norm_nativeCornerTest_le T n w β))) p]
  simp only [p]
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
  field_simp
  <;> ring

private theorem nativeCornerTest_tendsto (n : ℤ × ℤ) (w : ℤˣ) (β : Fin 2 → Bool × Bool)
    (y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :
    Tendsto (fun T : ℝ => routeBNativeCornerModeTest T n w β y) atTop
      (𝓝 (nativeUVLowestModeTest 0 w β y)) := by
  have hp (x : ℝ × ℝ) :
      Tendsto (fun T : ℝ => referenceDensityTorusRawFourierPhase T n x) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ => 2 * Real.pi / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht' : Tendsto (fun T : ℝ => (2 * Real.pi / T) * ((↑n.1 + 1 / 2 : ℝ) * x.1 +
        (↑n.2 + 1 / 2 : ℝ) * x.2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using ht.mul_const ((↑n.1 + 1 / 2 : ℝ) * x.1 + (↑n.2 + 1 / 2 : ℝ) * x.2)
    have h := (Complex.continuous_ofReal.tendsto 0).comp ht'
    convert h.const_mul (-Complex.I) using 1
    · ext T
      simp only [Function.comp_apply, referenceDensityTorusRawFourierPhase,
        referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
        referenceDensityModeCoordinate, Prod.smul_mk, smul_eq_mul]
      congr 2
      ring
    · simp
  have h (b i) : Tendsto (fun T : ℝ => routeBNativeCornerModePhase T n w β y b i) atTop
      (𝓝 (nativeUVLowestModePhase 0 w β y b i)) := by
    by_cases hb : decide (w = 1) = (β i).1 ∧ b = !(β i).2
    · let x := if (β i).2 then y (.inl i) else -y (.inl i)
      simp only [routeBNativeCornerModePhase, nativeUVLowestModePhase, if_pos hb]
      change Tendsto (fun T : ℝ => Complex.exp (referenceDensityTorusRawFourierPhase T n x))
        atTop (𝓝 (Complex.exp (referenceDensityTorusRawFourierPhase 0 (0, 0) x)))
      have hzero : referenceDensityTorusRawFourierPhase 0 (0, 0) x = 0 := by
        simp [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
          referenceDensityPhysicalModeMomentum]
      rw [hzero]
      exact (Complex.continuous_exp.tendsto 0).comp (hp x)
    · simpa only [routeBNativeCornerModePhase, nativeUVLowestModePhase, if_neg hb] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
  simpa only [routeBNativeCornerModeTest, nativeUVLowestModeTest] using
    (((h true 0).mul (h false 1)).sub ((h false 0).mul (h true 1))).const_mul
      ((if (β 0).2 then -1 else 1) * (if (β 1).2 then -1 else 1))

theorem routeB_nativeCornerPairing_tendsto_of_variation {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (T : ι → ℝ) (hT : Tendsto T l atTop)
    (n : ℤ × ℤ) (w : ℤˣ) (β : Fin 2 → Bool × Bool)
    (U : ι → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (U L).variation] [IsFiniteMeasure V.variation]
    (hvar : Tendsto (fun L => VectorMeasure.etvDist (U L) V) l (𝓝 0)) :
    Tendsto (fun L => ∫ᵛ y, routeBNativeCornerModeTest (T L) n w β y
      ∂[ContinuousLinearMap.mul ℝ ℂ; U L]) l
      (𝓝 (∫ᵛ y, nativeUVLowestModeTest 0 w β y ∂[ContinuousLinearMap.mul ℝ ℂ; V])) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (L : ι) := routeBNativeCornerModeTest (T L) n w β
  have hpair : Tendsto (fun L => ∫ᵛ y, F L y ∂[B; V]) l
      (𝓝 (∫ᵛ y, nativeUVLowestModeTest 0 w β y ∂[B; V])) :=
    VectorMeasure.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 2)
      (Eventually.of_forall fun L => (measurable_nativeCornerTest (T L) n w β).aestronglyMeasurable)
      (Eventually.of_forall fun L => Eventually.of_forall (norm_nativeCornerTest_le (T L) n w β))
      (integrable_const _) (Eventually.of_forall fun y => (nativeCornerTest_tendsto n w β y).comp hT)
  have hdiff : Tendsto (fun L => (∫ᵛ y, F L y ∂[B; U L]) -
      (∫ᵛ y, F L y ∂[B; V])) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have hbound : Tendsto (fun L => (2 : ℝ≥0∞) * VectorMeasure.etvDist (U L) V) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hvar (Or.inr (by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ => zero_le) ?_
    intro L
    have hInt (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
        μ.Integrable (F L) :=
      Integrable.of_bound (measurable_nativeCornerTest (T L) n w β).aestronglyMeasurable 2
        (Eventually.of_forall (norm_nativeCornerTest_le (T L) n w β))
    have hB : ‖B‖ₑ ≤ 1 := by
      simpa only [← ofReal_norm, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    change ‖(∫ᵛ y, F L y ∂[B; U L]) - (∫ᵛ y, F L y ∂[B; V])‖ₑ ≤
      2 * VectorMeasure.etvDist (U L) V
    rw [← VectorMeasure.integral_sub_vectorMeasure (hInt (U L)) (hInt V)]
    calc
      _ ≤ ‖B‖ₑ * ∫⁻ y, ‖F L y‖ₑ ∂(U L - V).variation :=
        VectorMeasure.enorm_integral_le_lintegral_enorm
      _ ≤ ∫⁻ y, ‖F L y‖ₑ ∂(U L - V).variation := mul_le_of_le_one_left' hB
      _ ≤ ∫⁻ _ : (Fin 2 ⊕ Fin 1) → ℝ × ℝ, (2 : ℝ≥0∞) ∂(U L - V).variation := by
        apply lintegral_mono
        intro y
        change ‖F L y‖ₑ ≤ (2 : ℝ≥0∞)
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (norm_nativeCornerTest_le (T L) n w β y)).trans_eq (by norm_num)
      _ = _ := by rw [lintegral_const, VectorMeasure.etvDist]

  simpa only [zero_add, sub_add_cancel] using hdiff.add hpair

end TiltedIsing.Impl.Reference.Packet7R1

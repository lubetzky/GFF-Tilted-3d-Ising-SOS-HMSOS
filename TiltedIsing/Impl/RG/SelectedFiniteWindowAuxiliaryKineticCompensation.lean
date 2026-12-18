-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticBudget
public import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import TiltedIsing.Impl.Reference.PositionSourceLogReadout
import TiltedIsing.Impl.Reference.PositionWordSupport
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic

/-! # Quadratic diameter price of the compensated auxiliary seed -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem torusZeroSteinerWeight_twoSlot_le_edge
    (T κ : ℝ) [Fact (0 < T)] (hκ : 0 ≤ κ) (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T 0 x ≤
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        ((2 : ℝ) • (x (.inl 0) - x (.inl 1))) 0) := by
  classical
  let : Nonempty (Fin 2 ⊕ Fin 0) := ⟨.inl 0⟩
  refine (referencePlanar_torusSteinerWeight_le_planar T 0 le_rfl x).trans ?_
  unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
    referenceUV_steinerEdgeWeight
  have hImage : (↑(Finset.univ.image x) : Set (ℝ × ℝ)) = {x (.inl 0), x (.inl 1)} := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i | i,hi⟩
      · fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr hi.symm
      · exact Fin.elim0 i
    · rintro (h | h)
      · exact ⟨.inl 0, h.symm⟩
      · exact ⟨.inl 1, h.symm⟩
  rw [hImage, Metric.diam_pair, mul_zero, zero_mul, Real.exp_zero, mul_one,
    dist_eq_norm, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  let d := ‖x (.inl 0) - x (.inl 1)‖
  have hd : 0 ≤ d := norm_nonneg _
  have hPoly : (1+d)^2 ≤ (1+2*d)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  refine hPoly.trans ?_
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_exp (by positivity)

/-- At the initial auxiliary shell the compensated kinetic word pays
the same quadratic diameter mass as the positive bare words. The
price retains the small incoming ratio and the signed field divisor.
One constant works at every auxiliary period and in both chiralities. -/
theorem nativeCenteredC3KineticCoefficient_auxiliaryPolynomialMass (Q : GMT20Parameters) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi →
      ∀ (s T : ℝ), 0 < s → ∀ [Fact (0 < T)] (z : ℂ) (w : ℤˣ),
        let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
        let U := (-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient P s T 0 z a w
        (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂U.variation) ≤
          ‖(1+z)⁻¹‖ₑ * ENNReal.ofReal (C * ‖z‖) := by
  obtain ⟨C,κ,hC,hκ,H⟩ := nativeCenteredC3KineticCoefficient_weightedMass Q
  refine ⟨2*C, by positivity, ?_⟩
  intro P hχ s T hs _ z w a U
  let M := nativeCenteredC3KineticCoefficient P s T 0 z a w
  have hMass := H P hχ s T hs Fact.out 0 z w
  simp only [pow_zero, div_one] at hMass
  change (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂((-(1+z)⁻¹) • M).variation) ≤ _
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, enorm_neg]
  exact mul_le_mul' le_rfl ((lintegral_mono (torusZeroSteinerWeight_twoSlot_le_edge T κ hκ.le)).trans
    (hMass.trans_eq (congrArg ENNReal.ofReal (by ring))))

/-- The order-zero auxiliary subtraction in the prepared seed is the
signed sum of its two pinned ordinary quadratic words. At shell zero
the centered cutoff equals one at every carrier mode. -/
theorem nativeCenteredC3KineticCoefficient_auxiliarySubtraction_eq_words
    (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    [Fact (0 < c/2*L)] (z : ℂ) :
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    rescaleEven (1+z)⁻¹ (-K) =
      (-(1+z)⁻¹) • ∑ w : ℤˣ, nativeSuccessorPairedJetWord c L T a
        (fun i : Fin 2 => (decide (w = 1), i = 0)) (fun _ => [])
        (nativeCenteredC3KineticCoefficient P s T 0 z a w) := by
  classical
  intro s T a K
  have hs : 0 < s := half_pos hc
  have hcs : c = 2*s := by dsimp only [s]; ring
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (pow_pos hs _) P.sqrtDisc_pos)).ne')
  have hCentered : K = nativeCenteredKinetic P c L 0 z := by
    simp only [K, localQuadratic, nativeCenteredKinetic, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun w _ => ?_
    have hn' := (Finset.mem_filter.mp hn).2.le
    have hn'' : planeNorm (adaptedMode L n) ≤ c / 2^0 := by simpa only [pow_zero, div_one] using hn'
    simp only [nativeCenteredKineticSymbol, irCutoff_double_eq_one P hc 0 hn'', Complex.ofReal_one, one_mul]
  let A (w : ℤˣ) := nativeSuccessorPairedJetWord c L T a
    (fun i : Fin 2 => (decide (w = 1), i = 0)) (fun _ => [])
    (nativeCenteredC3KineticCoefficient P s T 0 z a w)
  have hA : nativeCenteredKinetic P c L 0 z = ∑ w, A w := by
    apply (basis _).ext_elem
    intro u
    rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply,
      nativeCenteredKinetic_coord_eq_restoredPairings P hcs hs hL 0 z a ha, map_sum]
    simp only [A, T, coord_nativeSuccessorPairedJetWord, nativeSuccessorPairedJetCoord,
      List.map_nil, nativeOrdinaryOccurrenceJet_nil]
  have hOne (w : ℤˣ) : rescaleEven (1+z)⁻¹ (A w) = (1+z)⁻¹ • A w := by
    simpa only [A, show 2 / 2 = (1 : ℕ) by decide, pow_one] using
      rescaleEven_nativeSuccessorPairedJetWord_eq_smul c L T a (1+z)⁻¹
        (fun i : Fin 2 => (decide (w = 1), i = 0)) (fun _ => [])
        (nativeCenteredC3KineticCoefficient P s T 0 z a w)
  change rescaleEven (1+z)⁻¹ (-K) = (-(1+z)⁻¹) • ∑ w, A w
  rw [hCentered, hA, map_neg, map_sum]
  simp only [hOne, ← Finset.smul_sum, neg_smul]

private theorem auxiliaryEvenWord_smul {f : ℕ} (hf : Even f)
    (c L T : ℝ) [Fact (0 < T)] (a d : ℂ) (β : Fin f → Bool × Bool)
    (M : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure M.variation] :
    nativeSuccessorPairedJetWord c L T a β (fun _ => []) (d • M) =
      d • nativeSuccessorPairedJetWord c L T a β (fun _ => []) M := by
  apply (basis _).ext_elem
  intro u
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, map_smul, smul_eq_mul]
  by_cases hu : ∀ y, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T y l) = 1
  · exact nativeSuccessorPairedJetWord_coord_smul c L T a β _ u hu M d
  · push Not at hu
    obtain ⟨y, hy⟩ := hu
    let : IsFiniteMeasure (d • M).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    simp only [coord_nativeSuccessorPairedJetWord,
      nativeSuccessorPairedJetCoord_eq_zero_of_nonneutral c L T a u hf β _ _ y hy, mul_zero]

/-- The actual initial kinetic subtraction is reconstructed by the
same two normalized position measures priced by the auxiliary
polynomial mass. This retains the sign before the kinetic test. -/
theorem nativeCenteredC3KineticCoefficient_auxiliarySubtraction_eq_positionMeasures
    (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    [Fact (0 < c/2*L)] (z : ℂ) :
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    rescaleEven (1+z)⁻¹ (-K) =
      ∑ w : ℤˣ, nativeSuccessorPairedJetWord c L T a
        (fun i : Fin 2 => (decide (w = 1), i = 0)) (fun _ => [])
        ((-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient P s T 0 z a w) := by
  intro s T a K
  rw [nativeCenteredC3KineticCoefficient_auxiliarySubtraction_eq_words P hc hL z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let M := nativeCenteredC3KineticCoefficient P s T 0 z a w
  obtain ⟨C, κ, _, hκ, H⟩ := nativeCenteredC3KineticCoefficient_weightedMass P
  have h := H P rfl s T (half_pos hc) Fact.out 0 z w
  simp only [pow_zero, div_one] at h
  let : IsFiniteMeasure M.variation := ⟨by
    rw [← lintegral_one]
    refine ((lintegral_mono fun x => ?_).trans h).trans_lt ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerEdgeWeight
    have hd : 1 ≤ 1 + dist ((2 : ℝ) • (x (.inl 0) - x (.inl 1))) 0 :=
      le_add_of_nonneg_right dist_nonneg
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd)
      (Real.one_le_exp (by positivity))⟩
  exact (auxiliaryEvenWord_smul even_two c L T a (-(1+z)⁻¹)
    (fun i : Fin 2 => (decide (w = 1), i = 0)) M).symm

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftPrice
public import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftWeightedTests
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel

/-! # Polynomial mass for the first auxiliary kinetic test -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

/-- The variation of the signed minimizing lift is bounded by the
pin-averaged torus mass. The multiplicities of minimizing images and
the reanchoring average are both included. -/
theorem finiteWindowLift_variation_le_of_projectedTorusMass
    {f q : ℕ} (w : Window) (r : ℕ) (hL : 1 ≤ w.L) (hf : Even f)
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q) (M : ℝ≥0∞)
    (hMass : ∀ l : Slots f q, (lift w r η β l).torus.variation univ ≤ M) :
    (lift w r η β o).plane.variation univ ≤ M := by
  classical
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let μ (l : Slots f q) := (lift w r η β l).torus
  let A (l : Slots f q) := (treeLift w.L l (μ l)).map (referenceUV_reanchor o)
  have hA (l : Slots f q) : (A l).variation univ ≤ M := by
    have hWrap : referenceUV_wrappedCoefficientReanchor w.L l (μ l) = μ l := by
      simp only [μ,lift,referenceUV_symmetrizeCoefficient,
        referenceUV_wrappedCoefficientReanchor_smul,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
      rw [referenceUV_wrappedMeasure_map_permutations w.L l p t,
        referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf]
    have h := finiteWindowTreeLift_weightedVariation_le_of_best w.L l (μ l)
      (fun _ => (1 : ℝ≥0∞)) (fun _ => 1) measurable_const measurable_const
      (fun _ _ _ => le_rfl)
    rw [hWrap, lintegral_one, lintegral_one] at h
    refine ((VectorMeasure.variation_map_le univ).trans_eq ?_).trans (h.trans (hMass l))
    rw [Measure.map_apply (referenceUV_reanchor_measurable o) MeasurableSet.univ, preimage_univ]
  have hn : f+q ≠ 0 := by
    rcases o with l | l
    · exact (Nat.add_pos_left (Nat.zero_lt_of_lt l.isLt) _).ne'
    · exact (Nat.add_pos_right _ (Nat.zero_lt_of_lt l.isLt)).ne'
  have hnC : ((f+q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hInv : ‖(((f+q : ℕ) : ℂ)⁻¹)‖ₑ = ((f+q : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [enorm_inv hnC,enorm_eq_nnnorm,Complex.nnnorm_natCast,ENNReal.coe_natCast,ENNReal.coe_inv]
  rw [finiteWindowLift_plane_eq_lift_wrapped w r hL η β o, VectorMeasure.variation_smul]
  change ‖(((f+q : ℕ) : ℂ)⁻¹)‖ₑ * (∑ l, A l).variation univ ≤ M
  rw [hInv]
  have hS := referenceUV_weightedVariation_finsetSum_le Finset.univ A (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_one] at hS
  calc
    _ ≤ ((f+q : ℕ) : ℝ≥0∞)⁻¹ * ∑ l, (A l).variation univ := mul_le_mul' le_rfl hS
    _ ≤ ((f+q : ℕ) : ℝ≥0∞)⁻¹ * ∑ _ : Slots f q, M :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ => hA l)
    _ = M := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Slots,nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _), one_mul]

private theorem planarSteinerWeight_zero_le_pairMoments
    {I : Type*} [Fintype I] (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight 0 x ≤
      2 + 2 * ∑ i : I, ∑ j : I, ENNReal.ofReal (‖x i - x j‖^2) := by
  classical
  let X := Finset.univ.image x
  let d := Metric.diam (X : Set (ℝ × ℝ))
  let F (i j : I) := ‖x i - x j‖^2
  have hd : d ≤ Real.sqrt (∑ i : I, ∑ j : I, F i j) := by
    apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show u ∈ X from hu)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show v ∈ X from hv)
    rw [dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    exact (Finset.single_le_sum (f := F i) (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖x k - x l‖)
        (Finset.mem_univ i))
  have hf : 0 ≤ ∑ i : I, ∑ j : I, F i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : d^2 ≤ ∑ i : I, ∑ j : I, F i j :=
    (pow_le_pow_left₀ Metric.diam_nonneg hd 2).trans_eq (Real.sq_sqrt hf)
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  change ENNReal.ofReal ((1+d)^2) ≤ 2 + 2 * ∑ i : I, ∑ j : I, ENNReal.ofReal (F i j)
  have hFsum : (∑ i : I, ∑ j : I, ENNReal.ofReal (F i j)) =
      ENNReal.ofReal (∑ i : I, ∑ j : I, F i j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ =>
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg ‖x i - x j‖)).symm
  rw [hFsum, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (by norm_num) hf)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [hsq, sq_nonneg (d-1)]

/-- The zero-exponent kinetic word weight on the auxiliary torus is
controlled by the variation and squared displacement moments of the
same lifted seed, in the incoming position units. -/
theorem finiteWindowLift_auxiliaryKineticMass_le
    {f q : ℕ} (w : Window) (r : ℕ) (hL : 1 ≤ w.L) (hf : Even f)
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (s T : ℝ) [Fact (0 < T)] (hs : 0 < s) (M : ℝ≥0∞)
    (hMass : ∀ l : Slots f q, (∫⁻ x, referenceUV_torusSteinerWeight w.L 0 x
      ∂(lift w r η β l).torus.variation) ≤ M) :
    (∫⁻ x, referenceUV_torusSteinerWeight T 0 x
      ∂((lift w r η β o).plane.map (fun x => s • x)).variation) ≤
      (2 + 2 * ((f+q : ℕ) : ℝ≥0∞)^2 *
        ENNReal.ofReal (s^2 * (4 * (f + q : ℝ)^2)^2)) * M := by
  classical
  let : Nonempty (Slots f q) := ⟨o⟩
  let μ := (lift w r η β o).plane
  let G (x : Pos f q) := referenceUV_torusSteinerWeight T 0 x
  let F (i j : Slots f q) (x : Pos f q) := ENNReal.ofReal (‖x i - x j‖^2)
  have hF (i j) : Measurable (F i j) := by
    unfold F
    fun_prop
  have hM : μ.variation univ ≤ M := by
    apply finiteWindowLift_variation_le_of_projectedTorusMass w r hL hf η β o M
    intro l
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le w.L 0 le_rfl x).trans
      (hMass l)
  have hPair (i j) : (∫⁻ x, F i j x ∂μ.variation) ≤
      ENNReal.ofReal ((4 * (f + q : ℝ)^2)^2) * M :=
    finiteWindowLift_displacementSq_le_of_projectedTorusMass w r hL hf η β o i j M hMass
  have hPoint (x : Pos f q) : G (s • x) ≤ 2 +
      2 * (ENNReal.ofReal (s^2) * ∑ i : Slots f q, ∑ j : Slots f q, F i j x) := by
    refine (referencePlanar_torusSteinerWeight_le_planar T 0 le_rfl (s • x)).trans
      ((planarSteinerWeight_zero_le_pairMoments (s • x)).trans_eq ?_)
    congr 2
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, F]
    exact ENNReal.ofReal_mul (sq_nonneg s)
  have hSumMeas : Measurable (fun x : Pos f q =>
      ∑ i : Slots f q, ∑ j : Slots f q, F i j x) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hF i j
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map (referenceUV_torusSteinerWeight_measurable T 0) (measurable_const_smul s)]
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  simp only [← mul_assoc (2 : ℝ≥0∞) (ENNReal.ofReal (s^2)), lintegral_const_mul _ hSumMeas]
  simp_rw [lintegral_finsetSum' _ (fun i _ =>
    (Finset.measurable_sum _ fun j _ => hF i j).aemeasurable)]
  simp_rw [lintegral_finsetSum' _ (fun j _ => (hF _ j).aemeasurable)]
  refine (add_le_add (mul_le_mul' le_rfl hM)
    (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hPair i j))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Slots, nsmul_eq_mul]
  rw [add_mul, ENNReal.ofReal_mul (sq_nonneg s), pow_two (((f+q : ℕ) : ℝ≥0∞))]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The dilated physical-window seed pays the native degree and
coupling-order weights on a common cutoff-first tail. The remaining
polynomial in the degree is independent of the auxiliary period. -/
theorem finiteWindow_ordinaryLiftKineticMass_nativePrice_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ γ > 0, ∃ C > 0,
      ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ K →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ (r k : ℕ), 0 < r → 0 < k →
          ∀ (β : Fin (2*k) → Bool × Bool) (o : Slots (2*k) 0) (T : ℝ) [Fact (0 < T)],
          let s := packet7InitialRadius D / 2
          let b := (packet7C3Parameters D).sqrtDisc
          let μ := (lift ⟨D,L,hL,N⟩ r Fin.elim0 β o).plane.map (fun x => s • x)
          ENNReal.ofReal (a^(2*k) * (s/b)^k * (γ*b^2)^r) *
            (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂μ.variation) ≤
            (2 + 2 * ((2*k : ℕ) : ℝ≥0∞)^2 *
              ENNReal.ofReal (s^2 * (4 * ((2*k : ℕ) : ℝ)^2)^2)) *
              ENNReal.ofReal (C * (max 1 s⁻¹)^2 * s^2) := by
  obtain ⟨κ,hκ,γ,hγ,C,hC,H⟩ := finiteWindow_ordinarySeedMass_tail_on_compact K hK hpos a ha
  refine ⟨γ,hγ,C,hC,?_⟩
  intro D hWidth
  filter_upwards [H D hWidth,eventually_ge_atTop (1 : ℝ)] with L hL hLarge
  intro hLp
  filter_upwards [hL hLp] with N hSeed r k hr hk β o T hT
  intro s b μ
  let w : Window := ⟨D,L,hLp,N⟩
  have hs : 0 < s := hpos hWidth
  have hb : 0 < b := (packet7C3Parameters D).sqrtDisc_pos
  let : Fact (0 < L) := ⟨hLp⟩
  let : Fact (0 < s*L) := ⟨mul_pos hs hLp⟩
  by_cases hf : k ≤ 2*r
  · let e := ENNReal.ofReal (a^(2*k) * γ^r)
    let d := (-(s/b)) ^ ((4*r-2*k)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))
    let M := ENNReal.ofReal ((max 1 s⁻¹)^2) * (‖d‖ₑ * ENNReal.ofReal C)
    let P := 2 + 2 * ((2*k : ℕ) : ℝ≥0∞)^2 *
      ENNReal.ofReal (s^2 * (4 * ((2*k : ℕ) : ℝ)^2)^2)
    let e' := ENNReal.ofReal ((s/b)^k * (b^2)^r)
    have he₀ : e ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < a^(2*k) * γ^r)).ne'
    have heT : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have hBudget (l : Slots (2*k) 0) :
        (∫⁻ x, referenceUV_torusSteinerWeight L 0 x
          ∂(lift w r Fin.elim0 β l).torus.variation) ≤ M/e := by
      let ν := (lift w r Fin.elim0 β l).torus
      have hPull := finiteWindow_torusDiameterMass_le_of_dilation L s κ hLp hs hκ.le l ν
      apply (ENNReal.le_div_iff_mul_le (Or.inl he₀) (Or.inl heT)).mpr
      rw [mul_comm]
      refine (mul_le_mul' le_rfl hPull).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (hSeed r (2*k) hr (by omega) (even_two_mul k) β l)
    have hPoly := finiteWindowLift_auxiliaryKineticMass_le w r hLarge (even_two_mul k)
      Fin.elim0 β o s T hs (M/e) hBudget
    simp only [Nat.cast_zero, add_zero] at hPoly
    have hE : ENNReal.ofReal (a^(2*k) * (s/b)^k * (γ*b^2)^r) = e' * e := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (s/b)^k * (b^2)^r)]
      congr 1
      rw [mul_pow]
      ring
    rw [hE]
    calc
      _ ≤ (e' * e) * (P * (M/e)) := mul_le_mul' le_rfl hPoly
      _ = P * (e' * M) := by
        rw [show (e' * e) * (P * (M / e)) = P * (e' * ((M/e)*e)) from by ac_rfl,
          ENNReal.div_mul_cancel he₀ heT]
      _ = _ := by
        have hScale : e' * ‖d‖ₑ = ENNReal.ofReal (s^2) :=
          finiteWindow_ordinaryDilationFactor_weight hs
            (packet7C3Parameters D).sqrtDisc_pos hr hf
        rw [show e' * M = (e' * ‖d‖ₑ) *
          (ENNReal.ofReal C * ENNReal.ofReal ((max 1 s⁻¹)^2)) from by unfold M; ac_rfl,
          hScale, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (sq_nonneg s)]
        congr 2
        ring
  · have hZero : (lift w r Fin.elim0 β o).plane = 0 :=
      finiteWindow_ordinaryLift_eq_zero_of_degree_gt w r (by omega) β o
    change ENNReal.ofReal _ * (∫⁻ x, referenceUV_torusSteinerWeight T 0 x
      ∂((lift w r Fin.elim0 β o).plane.map (fun x => s • x)).variation) ≤ _
    simp only [hZero, VectorMeasure.map_zero, VectorMeasure.variation_zero, lintegral_zero_measure,
      mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

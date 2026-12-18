-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPhysicalContraction
public import TiltedIsing.Impl.RG.CriticalFlowCausalReality
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
import Mathlib.Tactic

/-! # Conditional real fixed point for the physical beta -/

public section
open scoped ENNReal ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Complex conjugation in the opposite Fermi flavor, for the masses. -/
@[expose] noncomputable def sourceCriticalMassConj :
    CriticalNuJet (Fin 2) →L[ℝ] CriticalNuJet (Fin 2) :=
  ContinuousLinearMap.pi fun w => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (criticalFermiExchange w))

/-- Negative conjugation in the opposite flavor, for the slopes. -/
@[expose] noncomputable def sourceCriticalSlopeConj :
    CriticalVJet (Fin 2 × Fin 2) →L[ℝ] CriticalVJet (Fin 2 × Fin 2) :=
  ContinuousLinearMap.pi fun wa => -(Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (criticalFermiExchange wa.1, wa.2)))

/-- The closed real subspace is the source reality locus in weighted
coordinates. Conjugation commutes with the positive real weights. -/
theorem sourceCriticalHistoryReal_iff_coordinates (t : ℝ) (x : SourceCriticalCoordinates) :
    SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ↔
      CriticalTailReal sourceCriticalMassConj sourceCriticalSlopeConj x := by
  have hν (j : ℕ) :
      (∀ w, (criticalHistoryQuadratic x j).1 (criticalFermiExchange w) =
        conj ((criticalHistoryQuadratic x j).1 w)) ↔
        sourceCriticalMassConj (x.1 j) = x.1 j := by
    simp only [criticalHistoryQuadratic, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mul_right_inj' (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ criticalTailRatio_pos.ne'))]
    rw [funext_iff]
    apply forall_congr'
    intro w
    change (x.1 j) (criticalFermiExchange w) = conj ((x.1 j) w) ↔
      conj ((x.1 j) (criticalFermiExchange w)) = (x.1 j) w
    constructor <;> intro h <;> simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) h
  have hv (j : ℕ) :
      (∀ w a, (criticalHistoryQuadratic x j).2 (criticalFermiExchange w, a) =
        -conj ((criticalHistoryQuadratic x j).2 (w, a))) ↔
        sourceCriticalSlopeConj (x.2.1 j) = x.2.1 j := by
    simp only [criticalHistoryQuadratic, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      ← mul_neg, mul_right_inj' (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ criticalTailRatio_pos.ne'))]
    rw [funext_iff, Prod.forall]
    apply forall_congr'
    intro w
    apply forall_congr'
    intro a
    change (x.2.1 j) (criticalFermiExchange w, a) = -conj ((x.2.1 j) (w, a)) ↔
      -conj ((x.2.1 j) (criticalFermiExchange w, a)) = (x.2.1 j) (w, a)
    constructor <;> intro h
    · simpa only [map_neg, Complex.conj_conj, neg_neg] using congrArg (fun z => -conj z) h
    · simpa only [map_neg, Complex.conj_conj, neg_neg] using congrArg (fun z => -conj z) h
  exact and_congr (forall_congr' hν) (forall_congr' hv)

/-- The source recursion in the physical, unweighted coordinates. -/
@[expose] noncomputable def SourceCriticalForwardStep
    (B : SourceCriticalHistory → ℕ → JetLocalCoefficients) (H : SourceCriticalHistory) : Prop :=
  ∀ j : ℕ,
    (H.q (j + 1)).1 = (2 : ℝ) • (H.q j).1 + (B H j).nu ∧
    (H.q (j + 1)).2 = (H.q j).2 + (fun wa => (B H j).slope wa.1 wa.2) ∧
    H.lambda (j + 1) - H.lambda j = (B H j).quartic.re

private theorem sourceCritical_forward_iff_weighted
    (B : SourceCriticalHistory → ℕ → JetLocalCoefficients)
    (t : ℝ) (x : SourceCriticalCoordinates) (M : ℝ)
    (h : ∀ j, criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
      (B (sourceCriticalHistoryOfCoordinates t x) j)‖ ≤ M) :
    SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ↔
      CriticalWeightedStep x (sourceCriticalWeightedForce
        (fun j => jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t x) j)) M h) := by
  apply forall_congr'
  intro j
  let b := B (sourceCriticalHistoryOfCoordinates t x) j
  let r := criticalTailRatio ^ j
  let w := criticalFlowHistoryWeight j
  have hr : r ≠ 0 := pow_ne_zero _ criticalTailRatio_pos.ne'
  have hrw : r * w = 1 := by rw [mul_comm]; exact criticalFlowHistoryWeight_mul_ratio j
  change ((criticalTailRatio ^ (j + 1)) • x.1 (j + 1) = (2 : ℝ) • (r • x.1 j) + b.nu ∧
      (criticalTailRatio ^ (j + 1)) • x.2.1 (j + 1) = r • x.2.1 j + (fun wa => b.slope wa.1 wa.2) ∧
      criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j = b.quartic.re) ↔
    (criticalTailRatio • x.1 (j + 1) = (2 : ℝ) • x.1 j + w • b.nu ∧
      criticalTailRatio • x.2.1 (j + 1) = x.2.1 j + w • (fun wa => b.slope wa.1 wa.2) ∧
      x.2.2 j = w * b.quartic.re)
  rw [criticalHistoryQuartic_step]
  have hstep : criticalTailRatio ^ (j + 1) = r * criticalTailRatio := pow_succ _ _
  refine and_congr ?_ (and_congr ?_ ?_)
  · conv_rhs => rw [← smul_right_inj hr (M := CriticalNuJet (Fin 2))]
    rw [hstep, mul_smul, smul_add, smul_smul r w, hrw, one_smul]
    rw [smul_smul (2 : ℝ) r, smul_smul r 2, mul_comm (2 : ℝ) r]
  · conv_rhs => rw [← smul_right_inj hr (M := CriticalVJet (Fin 2 × Fin 2))]
    rw [hstep, mul_smul, smul_add, smul_smul r w, hrw, one_smul]
  · conv_rhs => rw [← mul_right_inj' hr]
    rw [criticalHistoryIncrement, ← mul_assoc, hrw, one_mul]

/-- The backward-tail contraction of the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] for the causal
beta. The size bound and the two-history Lipschitz bound on the weighted forcing, which that
proof derives with the initial endpoint fixed, are the hypothesis `hest`
(`SourceCausalCriticalTwoHistory`).
The weighted force, the real-ball self-map and the solution are all
constructed here. -/
theorem sourceCriticalFlow_backwardTailContraction_of_twoHistory
    (D : AdaptedInfraredCutoffData)
    (V₀ : JetKernel D.shell.p) (hV₀ : V₀.PhysicalReal)
    {ε ρ δ C t : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V₀ ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2) :
    let B := sourceSampledCausalCriticalBeta D V₀
    let S := Metric.closedBall (0 : SourceCriticalCoordinates) ρ ∩
      {x | CriticalTailReal sourceCriticalMassConj sourceCriticalSlopeConj x}
    ∃ (F : S → SourceCriticalCoordinates) (T : S → S),
      (∀ x j, ((F x).1 j, (F x).2.1 j, (F x).2.2 j) =
        criticalFlowHistoryWeight j • sourceCriticalForcingCoordinate
          (jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t x) j))) ∧
      (∀ x, (T x).val = criticalBackwardOperator (F x)) ∧
      ContractingWith (1 / 2) T ∧
    ∃ x : SourceCriticalCoordinates, (∃ hx : x ∈ S, Function.IsFixedPt T ⟨x, hx⟩) ∧
      ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      ∀ M : ℝ, (∀ j, criticalFlowHistoryWeight j *
          ‖jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤ M) →
        ‖x‖ ≤ 2 * (criticalTailConstant * M) := by
  let B := sourceSampledCausalCriticalBeta D V₀
  let H := sourceCriticalHistoryOfCoordinates t
  let S := Metric.closedBall (0 : SourceCriticalCoordinates) ρ ∩
    {x | CriticalTailReal sourceCriticalMassConj sourceCriticalSlopeConj x}
  let M := C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)
  let L := C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)
  have hK : 0 ≤ criticalTailConstant :=
    zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hs : 0 ≤ infraredScale (criticalHalfCutoff D).shell 0 := (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hm (x : SourceCriticalCoordinates) :
      x ∈ S ↔ ‖x‖ ≤ ρ ∧ SourceCriticalHistoryReal (H x) := by
    simp only [S, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      H, sourceCriticalHistoryReal_iff_coordinates]
  have hsm (x : S) : SourceCriticalHistorySmall (H x) ε ρ :=
    sourceCriticalHistorySmall_of_coordinates hρ hρε ht x ((hm x).mp x.property).1
  have hpoint (x : S) (j : ℕ) :
      criticalFlowHistoryWeight j * ‖jetFlowLocalEncode (B (H x) j)‖ ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    exact (le_iSup (fun j => ENNReal.ofReal
      (criticalFlowHistoryWeight j * ‖jetFlowLocalEncode (B (H x) j)‖)) j).trans
        (hest.1 (H x) ((hm x).mp x.property).2 (hsm x))
  let F := fun x : S => sourceCriticalWeightedForce (fun j => jetFlowLocalEncode (B (H x) j)) M (hpoint x)
  have hF (x : S) : ‖F x‖ ≤ M :=
    sourceCriticalWeightedForce_norm_le _ _ _
  have hdiff (x y : S) : ‖F x - F y‖ ≤ L * ‖x.val - y.val‖ := by
    apply sourceCriticalWeightedForce_sub_norm_le
    intro j
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (norm_nonneg _))).mp
    rw [ENNReal.ofReal_mul hL]
    have hb := hest.2 (H x) (H y) ((hm x).mp x.property).2 ((hm y).mp y.property).2
      (hsm x) (hsm y) (by dsimp [H, sourceCriticalHistoryOfCoordinates]; simp [criticalHistoryQuartic_zero])
    have hj := le_iSup (fun j => ENNReal.ofReal (criticalFlowHistoryWeight j *
      ‖jetFlowLocalEncode (B (H x) j) - jetFlowLocalEncode (B (H y) j)‖)) j
    refine hj.trans (hb.trans ?_)
    gcongr
    exact sourceCriticalHistoryDistance_coordinates_le t x y
  have hFreal (x : S) : CriticalTailReal sourceCriticalMassConj sourceCriticalSlopeConj (F x) := by
    have hr := ((hm x).mp x.property).2
    have hjet (j : ℕ) := sourceSampledCausalCriticalBeta_real D V₀ (H x) hV₀ hr j
    constructor
    · intro j
      apply (funext_iff.2 fun w => ?_)
      change conj (criticalFlowHistoryWeight j • (B (H x) j).nu (criticalFermiExchange w)) =
        criticalFlowHistoryWeight j • (B (H x) j).nu w
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal, (hjet j).1, Complex.conj_conj]
      rfl
    · intro j
      apply (funext_iff.2 fun wa => ?_)
      change -conj (criticalFlowHistoryWeight j • (B (H x) j).slope
        (criticalFermiExchange wa.1) wa.2) = criticalFlowHistoryWeight j • (B (H x) j).slope wa.1 wa.2
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal, (hjet j).2.1, map_neg, Complex.conj_conj]
      simp only [mul_neg, neg_neg, Complex.real_smul]
      rfl
  let T₀ := fun x : S => criticalBackwardOperator (F x)
  have hTb (x : S) : T₀ x ∈ S := by
    refine ⟨?_, criticalBackwardOperator_preservesReality_of_forcingReality _ _ _ (hFreal x)⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (criticalBackwardOperator_norm_le (F x)).trans
        ((mul_le_mul_of_nonneg_left (hF x) hK).trans (hsize.trans (by linarith)))
  let T : S → S := fun x => ⟨T₀ x, hTb x⟩
  have hTlip (x y : S) : ‖T₀ x - T₀ y‖ ≤ (1 / 2) * ‖x.val - y.val‖ := by
    change ‖criticalBackwardOperator (F x) - criticalBackwardOperator (F y)‖ ≤ _
    rw [← criticalBackwardOperator_sub]
    exact (criticalBackwardOperator_norm_le _).trans
      ((mul_le_mul_of_nonneg_left (hdiff x y) hK).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)))
  have hc : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖T₀ x - T₀ y‖ ≤ (↑(1 / 2 : NNReal) : ℝ) * ‖x.val - y.val‖
    exact_mod_cast hTlip x y
  have h₀ : (0 : SourceCriticalCoordinates) ∈ S := by
    refine ⟨by simpa [Metric.mem_closedBall] using hρ, ?_⟩
    simp [CriticalTailReal]
  let o : S := ⟨0, h₀⟩
  have hclosed : IsClosed S :=
    Metric.isClosed_closedBall.inter (criticalTailReal_isClosed _ _)
  let : CompleteSpace S := hclosed.isComplete.completeSpace_coe
  let : Nonempty S := ⟨o⟩
  let x := hc.fixedPoint T
  have hfix : T₀ x = x.val := congrArg Subtype.val (hc.fixedPoint_isFixedPt).eq
  have hx := (hm x).mp x.property
  refine ⟨F, T, fun _ _ => rfl, fun _ => rfl, hc, x, ⟨x.property, hc.fixedPoint_isFixedPt⟩, hx.1, hx.2, ?_, ?_, ?_⟩
  · exact (sourceCritical_forward_iff_weighted B t x M (hpoint x)).mpr
      ((criticalBackwardOperator_eq_iff_weightedStep _ _).mp hfix)
  · intro y hy hry hyStep
    let y' : S := ⟨y, (hm y).mpr ⟨hy, hry⟩⟩
    have hyfix : T₀ y' = y := (criticalBackwardOperator_eq_iff_weightedStep _ _).mpr
      ((sourceCritical_forward_iff_weighted B t y M (hpoint y')).mp hyStep)
    have hd := hTlip y' x
    rw [hyfix, hfix] at hd
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - x.val)]))
  · intro M' hflat
    have hflat' : ‖F o‖ ≤ M' := by
      have he : F o = sourceCriticalWeightedForce (fun j => jetFlowLocalEncode (B (H 0) j)) M' hflat := by
        apply Prod.ext
        · exact lp.ext rfl
        · exact Prod.ext (lp.ext rfl) (lp.ext rfl)
      rw [he]
      exact sourceCriticalWeightedForce_norm_le _ _ _
    have hd := hTlip x o
    rw [hfix, show o.val = 0 from rfl, sub_zero] at hd
    have htri : ‖x.val‖ ≤ ‖x.val - T₀ o‖ + ‖T₀ o‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x.val - T₀ o) (T₀ o)
    have hforce := (criticalBackwardOperator_norm_le (F o)).trans (mul_le_mul_of_nonneg_left hflat' hK)
    change ‖T₀ o‖ ≤ _ at hforce
    linarith

/-- The physical prescribed-history recursion has a unique real
solution in the source ball when the two-history bounds are available
and the numerical smallness inequalities hold. The sharp norm
estimate is expressed in terms of the actual force on the flat input. -/
theorem sourceCriticalFlow_existsUnique_of_twoHistory
    (D : AdaptedInfraredCutoffData)
    (V₀ : JetKernel D.shell.p) (hV₀ : V₀.PhysicalReal)
    {ε ρ δ C t : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V₀ ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2) :
    let B := sourceSampledCausalCriticalBeta D V₀
    ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      ∀ M : ℝ, (∀ j, criticalFlowHistoryWeight j *
          ‖jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤ M) →
        ‖x‖ ≤ 2 * (criticalTailConstant * M) := by
  obtain ⟨_, _, _, _, _, x, _, hx⟩ :=
    sourceCriticalFlow_backwardTailContraction_of_twoHistory D
      V₀ hV₀ hε hρ hρε hC hδ ht hest hsize hlip
  exact ⟨x, hx⟩

end TiltedIsing.Impl.RG

/-!
## Statements

### `sourceCriticalFlow_backwardTailContraction_of_twoHistory`

```lean
theorem sourceCriticalFlow_backwardTailContraction_of_twoHistory
    (D : AdaptedInfraredCutoffData)
    (V₀ : JetKernel D.shell.p) (hV₀ : V₀.PhysicalReal)
    {ε ρ δ C t : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V₀ ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2) :
    let B := sourceSampledCausalCriticalBeta D V₀
    let S := Metric.closedBall (0 : SourceCriticalCoordinates) ρ ∩
      {x | CriticalTailReal sourceCriticalMassConj sourceCriticalSlopeConj x}
    ∃ (F : S → SourceCriticalCoordinates) (T : S → S),
      (∀ x j, ((F x).1 j, (F x).2.1 j, (F x).2.2 j) =
        criticalFlowHistoryWeight j • sourceCriticalForcingCoordinate
          (jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t x) j))) ∧
      (∀ x, (T x).val = criticalBackwardOperator (F x)) ∧
      ContractingWith (1 / 2) T ∧
    ∃ x : SourceCriticalCoordinates, (∃ hx : x ∈ S, Function.IsFixedPt T ⟨x, hx⟩) ∧
      ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      ∀ M : ℝ, (∀ j, criticalFlowHistoryWeight j *
          ‖jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤ M) →
        ‖x‖ ≤ 2 * (criticalTailConstant * M)
```

* The weighted history space is the closed ball in the real locus S,
  represented by sourceCriticalHistoryOfCoordinates t, with initial quartic t.
* hest is the preceding lemma's size and Lipschitz bounds for the causal beta.
  Positivity and smallness give the admissible ball and the inequalities
  in the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`].
* F gives the weighted forcing at every scale. T applies the backward
  operator of the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] and has codomain the same ball.
* The contraction coefficient is at most one half. The remaining clauses
  give existence and uniqueness for the forward recurrence and the
  flat-history estimate used in the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`].

### `sourceCriticalFlow_existsUnique_of_twoHistory`

```lean
theorem sourceCriticalFlow_existsUnique_of_twoHistory
    (D : AdaptedInfraredCutoffData)
    (V₀ : JetKernel D.shell.p) (hV₀ : V₀.PhysicalReal)
    {ε ρ δ C t : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V₀ ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2) :
    let B := sourceSampledCausalCriticalBeta D V₀
    ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      ∀ M : ℝ, (∀ j, criticalFlowHistoryWeight j *
          ‖jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤ M) →
        ‖x‖ ≤ 2 * (criticalTailConstant * M)
```

Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The two-history statement supplies the bounds on the entire closed real ball. The two numerical premises implement ball invariance and contraction. The quantifier over y gives uniqueness for real histories. The final clause transfers any flat-history force bound to the same solution.

-/

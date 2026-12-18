-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalFixedPoint
import all TiltedIsing.Impl.RG.CriticalFlowPhysicalFixedPoint
import Mathlib.Tactic

/-! # Backward-tail solve on the sampled compensated input -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal ComplexConjugate

/-- The sampled two-history bounds give the real critical history of the
actual compensated input. The estimate at the flat history gives the
sharper weighted norm bound (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem sourceSampledCausalCritical_existsUnique_of_twoHistory
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (hV : V.PhysicalReal)
    {t ε ρ M L : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hSize : criticalTailConstant * M ≤ ρ / 2)
    (hLip : criticalTailConstant * L ≤ 1 / 2) :
    let B := sourceSampledCausalCriticalBeta D V
    (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
      (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖jetFlowLocalEncode (B H j)‖)) ≤
        ENNReal.ofReal M) →
    (∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
      SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
      H.lambda 0 = H'.lambda 0 →
      (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j *
        ‖jetFlowLocalEncode (B H j) - jetFlowLocalEncode (B H' j)‖)) ≤
        ENNReal.ofReal L * sourceCriticalHistoryDistance H H') →
    ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      ∀ M₀ : ℝ, (∀ j, criticalFlowHistoryWeight j *
        ‖jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤ M₀) →
        ‖x‖ ≤ 2 * (criticalTailConstant * M₀) := by
  intro B hBound hDifference
  let H := sourceCriticalHistoryOfCoordinates t
  let S := Metric.closedBall (0 : SourceCriticalCoordinates) ρ ∩
    {x | CriticalTailReal sourceCriticalMassConj sourceCriticalSlopeConj x}
  have hK : 0 ≤ criticalTailConstant :=
    zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm (x : SourceCriticalCoordinates) : x ∈ S ↔ ‖x‖ ≤ ρ ∧ SourceCriticalHistoryReal (H x) := by
    simp only [S, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      H, sourceCriticalHistoryReal_iff_coordinates]
  have hsm (x : S) : SourceCriticalHistorySmall (H x) ε ρ :=
    sourceCriticalHistorySmall_of_coordinates hρ hρε ht x ((hm x).mp x.property).1
  have hpoint (x : S) (j : ℕ) :
      criticalFlowHistoryWeight j * ‖jetFlowLocalEncode (B (H x) j)‖ ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    exact (le_iSup (fun j => ENNReal.ofReal
      (criticalFlowHistoryWeight j * ‖jetFlowLocalEncode (B (H x) j)‖)) j).trans
        (hBound (H x) ((hm x).mp x.property).2 (hsm x))
  let F := fun x : S => sourceCriticalWeightedForce
    (fun j => jetFlowLocalEncode (B (H x) j)) M (hpoint x)
  have hF (x : S) : ‖F x‖ ≤ M := sourceCriticalWeightedForce_norm_le _ _ _
  have hdiff (x y : S) : ‖F x - F y‖ ≤ L * ‖x.val - y.val‖ := by
    apply sourceCriticalWeightedForce_sub_norm_le
    intro j
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (norm_nonneg _))).mp
    rw [ENNReal.ofReal_mul hL]
    have hb := hDifference (H x) (H y) ((hm x).mp x.property).2 ((hm y).mp y.property).2
      (hsm x) (hsm y) (by dsimp [H, sourceCriticalHistoryOfCoordinates]; simp [criticalHistoryQuartic_zero])
    have hj := le_iSup (fun j => ENNReal.ofReal (criticalFlowHistoryWeight j *
      ‖jetFlowLocalEncode (B (H x) j) - jetFlowLocalEncode (B (H y) j)‖)) j
    refine hj.trans (hb.trans ?_)
    gcongr
    exact sourceCriticalHistoryDistance_coordinates_le t x y
  have hFreal (x : S) : CriticalTailReal sourceCriticalMassConj sourceCriticalSlopeConj (F x) := by
    have hjet (j : ℕ) := sourceSampledCausalCriticalBeta_real D V (H x) hV
      ((hm x).mp x.property).2 j
    constructor
    · intro j
      apply funext fun w => ?_
      change conj (criticalFlowHistoryWeight j • (B (H x) j).nu (criticalFermiExchange w)) =
        criticalFlowHistoryWeight j • (B (H x) j).nu w
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal, (hjet j).1, Complex.conj_conj]
      rfl
    · intro j
      apply funext fun wa => ?_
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
        ((mul_le_mul_of_nonneg_left (hF x) hK).trans (hSize.trans (by linarith)))
  let T : S → S := fun x => ⟨T₀ x, hTb x⟩
  have hTlip (x y : S) : ‖T₀ x - T₀ y‖ ≤ (1 / 2) * ‖x.val - y.val‖ := by
    change ‖criticalBackwardOperator (F x) - criticalBackwardOperator (F y)‖ ≤ _
    rw [← criticalBackwardOperator_sub]
    exact (criticalBackwardOperator_norm_le _).trans
      ((mul_le_mul_of_nonneg_left (hdiff x y) hK).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hLip (norm_nonneg _)))
  have hc : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖T₀ x - T₀ y‖ ≤ (↑(1 / 2 : NNReal) : ℝ) * ‖x.val - y.val‖
    exact_mod_cast hTlip x y
  have h₀ : (0 : SourceCriticalCoordinates) ∈ S := by
    refine ⟨by simpa [Metric.mem_closedBall] using hρ, ?_⟩
    simp [CriticalTailReal]
  let o : S := ⟨0, h₀⟩
  have hclosed : IsClosed S := Metric.isClosed_closedBall.inter (criticalTailReal_isClosed _ _)
  let : CompleteSpace S := hclosed.isComplete.completeSpace_coe
  let : Nonempty S := ⟨o⟩
  let x := hc.fixedPoint T
  have hfix : T₀ x = x.val := congrArg Subtype.val (hc.fixedPoint_isFixedPt).eq
  have hx := (hm x).mp x.property
  refine ⟨x, hx.1, hx.2, ?_, ?_, ?_⟩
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

/-- Once the two-history constant is uniform, one positive scale cap
gives the two Banach inequalities of the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. At any smaller
history radius, the ball radius is fixed before the initial quartic and
endpoint norm. -/
theorem exists_sampledHistoryContractionScale {C : ℝ} (hC : 0 ≤ C) :
    ∃ u > 0, ∀ s : ℝ, 0 ≤ s → s ≤ u → ∀ ε : ℝ, 0 < ε → ε ≤ u →
      ∃ ρ > 0, ρ ≤ ε ∧ ∀ t δ : ℝ, |t| ≤ ε / 2 → 0 ≤ δ → δ ≤ ε ^ 2 →
        |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε ∧
        criticalTailConstant * (C * (δ + ε * (ρ + s) + ε ^ 2)) ≤ ρ / 2 ∧
        criticalTailConstant * (C * (ε + s + δ / ε)) ≤ 1 / 2 := by
  have hK : 0 ≤ criticalTailConstant :=
    zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD₀ : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let A := 1 + criticalTailConstant * C
  let D := 1 + criticalFlowHistoryDecayConstant
  have hA : 0 < A := by dsimp [A]; positivity
  have hKA : criticalTailConstant * C ≤ A := le_add_of_nonneg_left zero_le_one
  have hD : 1 ≤ D := le_add_of_nonneg_right hD₀
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let u := (16 * A * D)⁻¹
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨u, hu, ?_⟩
  intro s hs hsu ε hε hεu
  let ρ := ε / (2 * D)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρε : ρ ≤ ε := div_le_self hε.le (by linarith)
  have hρD : ρ * D = ε / 2 := by
    dsimp [ρ]
    field_simp
  refine ⟨ρ, hρ, hρε, ?_⟩
  intro t δ ht hδ hδε
  have hδdiv : δ / ε ≤ ε := (div_le_iff₀ hε).mpr (by simpa [pow_two] using hδε)
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left
      (show criticalFlowHistoryDecayConstant ≤ D from le_add_of_nonneg_left zero_le_one) hρ.le
    rw [hρD] at h
    linarith only [ht, h]
  · have hδ' : δ + ε * (ρ + s) + ε ^ 2 ≤ ε * (4 * u) := calc
      _ ≤ ε * (3 * ε + s) := by
        have hh := mul_le_mul_of_nonneg_left hρε hε.le
        nlinarith only [hδε, hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hεu, hsu]) hε.le
    calc
      _ = (criticalTailConstant * C) * (δ + ε * (ρ + s) + ε ^ 2) := by ring
      _ ≤ A * (ε * (4 * u)) := mul_le_mul hKA hδ' (by positivity) hA.le
      _ = ρ / 2 := by
        dsimp [ρ, u]
        field_simp
        <;> ring
  · calc
      _ = (criticalTailConstant * C) * (ε + s + δ / ε) := by ring
      _ ≤ A * (3 * u) :=
        mul_le_mul hKA (by linarith only [hεu, hsu, hδdiv]) (by positivity) hA.le
      _ = 3 / (16 * D) := by
        dsimp [u]
        field_simp
      _ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)

end TiltedIsing.Impl.RG

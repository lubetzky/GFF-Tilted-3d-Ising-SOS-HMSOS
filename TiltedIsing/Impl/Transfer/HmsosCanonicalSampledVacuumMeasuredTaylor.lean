-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumSignedTable
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedMarkedAllocation
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarReserve
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarFibre
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Taylor evaluation on the measured complete vacuum colour -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG
open scoped Classical ENNReal NNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledVacuum_positiveTaylor_hasSum
    {f : ℂ → ℂ} {R : ℝ≥0} (hR : 1 < R)
    (h : DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ))) (hz : f 0 = 0) :
    HasSum (hmsosSampledVacuum_diagonalTaylor f) (f 1) := by
  have hp := h.hasFPowerSeriesOnBall (zero_lt_one.trans hR)
  have h1 : (1 : ℂ) ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    simpa only [Metric.mem_eball, edist_zero_right, enorm_one, ENNReal.one_lt_coe_iff] using hR
  have hs := hp.hasSum_iteratedFDeriv h1
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    zero_add, smul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_zero, hz, mul_zero, sub_zero] at hs
  exact hs

/-- The measured field-free contraction is a finite sum of products
of complete-word endpoints. An open analytic disc for the marked
endpoint suffices to evaluate its positive diagonal Taylor series. -/
theorem hmsosSampledShell_measuredVacuumColour_hasSum_of_analyticWord
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d r : ℕ}
    (k : Fin (r + 1) → Fin d)
    (b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool)
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (κ ρ s c : ℝ)
    (V : FiniteVolumeJetChart Γ)
    (P : ℂ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    {R : ℝ≥0} (hR : 1 < R)
    (hP : ∀ w, DifferentiableOn ℂ (fun a => P a w) (Metric.closedBall 0 (R : ℝ)))
    (hZero : ∀ w, P 0 w = 0) :
    let coeff (a : ℂ) := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V (P a)
    let measured (a : ℂ) :=
      ∑ M : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
        ∑ y, hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c
          (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i)
            (fun w => coeff a (decide (i ∈ M.val), w))) y
    HasSum (hmsosSampledVacuum_diagonalTaylor measured) (measured 1) := by
  intro coeff measured
  let I := Fin (r + 1)
  let Mset := ((Finset.univ : Finset (Finset I)).filter Finset.Nonempty)
  let Y := (i : I) → Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]
  let child (M : Mset) (y : Y) (i : I) (a : ℂ) :=
    hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i)
      (fun w => coeff a (decide (i ∈ M.val), w)) (y i)
  let wick (y : Y) :=
    hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c (fun _ _ => 1) y
  have hWick (M : Mset) (y : Y) (a : ℂ) :
      hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c
        (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i)
          (fun w => coeff a (decide (i ∈ M.val), w))) y =
      wick y * ∏ i, child M y i a := by
    unfold wick hmsosSampledShell_vacuumColourEngineering
    dsimp only
    split_ifs
    · simp only [Finset.prod_const_one, one_mul, child]
      ac_rfl
    · rw [zero_mul]
  have hMeasured (a : ℂ) : measured a = ∑ M : Mset, ∑ y : Y, wick y * ∏ i, child M y i a :=
    Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun y _ => hWick M y a
  have hChild (M : Mset) (y : Y) (i : I) :
      DifferentiableOn ℂ (child M y i) (Metric.closedBall 0 (R : ℝ)) := by
    unfold child hmsosSampledShell_vacuumColourChild
    by_cases hColour : ∀ t, decide (((y i) t).1.1.val % 2 = 0) = b i t
    · simp only [ite_eq_left hColour, coeff, hmsosSampledShell_completeInputCoefficient]
      by_cases hi : i ∈ M.val
      · simp only [hi, decide_true, ite_true]
        exact (differentiableOn_const _).mul (hP _)
      · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
        exact differentiableOn_const _
    · simp only [hColour, ite_false]
      exact differentiableOn_const _
  have hChildZero (M : Mset) (y : Y) (i : I) (hi : i ∈ M.val) : child M y i 0 = 0 := by
    simp only [child, hmsosSampledShell_vacuumColourChild, coeff,
      hmsosSampledShell_completeInputCoefficient, hi, decide_true, ite_true, hZero, mul_zero, ite_self]
  have hMeasFun : measured = fun a => ∑ M : Mset, ∑ y : Y, wick y * ∏ i, child M y i a :=
    funext hMeasured
  apply sampledVacuum_positiveTaylor_hasSum hR
  · rw [hMeasFun]
    apply DifferentiableOn.fun_sum
    intro M _
    apply DifferentiableOn.fun_sum
    intro y _
    exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => hChild M y i)
  · rw [hMeasured]
    apply Finset.sum_eq_zero
    intro M _
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp M.property).2
    apply Finset.sum_eq_zero
    intro y _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hChildZero M y i hi), mul_zero]

/-- The literal finite marked word is analytic on the certified reserve
disc. Its power series is the position-lift series of the same phase and
complete child factorial. -/
theorem HmsosFiniteSourceCertificate.vacuumPlanarWordSeriesAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (v : LiquidHoneycombWeights) (hv : v ∈ W.weights)
    (j : ℕ) (E : Finset CoefficientRgEdge) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ i x, ‖τ i x‖ = 1)
    (q : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]) :
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V := Q.matched.initialInteraction
    let P (A : CoefficientRgFiniteSource E) :=
      hmsosSampledFiniteMixed_planarWord D g H V Q.kernel j A Γ
        (hmsosSampledFiniteMixed_liftPhase τ) q
    (∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall P p 0 (h.data.reserve.radius E)) ∧ P 0 = 0 := by
  intro Q
  let _ := Q.ord
  intro D g H V P
  let α (i : Fin q.1.val) := (q.2 i).1
  let x (i : Fin q.1.val) := (q.2 i).2
  let X := {z : Fin q.1.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
  let φ (z : X) := hmsosSampledFiniteMixed_liftPhase τ ⟨q.1, fun i => (α i, z.val i)⟩
  have hφ (z : X) : ‖φ z‖ ≤ 1 := (hmsosSampledFiniteMixed_liftPhase_norm τ hτ _).le
  obtain ⟨⟨p, hp⟩, hz, _⟩ :=
    h.markedAllocationAt β hlarge hβ ξ hξ v hv j E Γ q.1 α x φ hφ
  let e := hmsosSampledFiniteMixed_planarFibreEquiv Γ q
  have hEq (A : CoefficientRgFiniteSource E) :
      P A = ∑' z : X, (φ z * (q.1.val.factorial : ℂ)⁻¹) *
        sourceRGSourceFieldDifference D g H V
          (coefficientRgFirstStepSourceField Q.kernel D.shell.p) j A q.1.val α z.val := by
    unfold P hmsosSampledFiniteMixed_planarWord
    rw [← e.tsum_eq]
    apply tsum_congr
    intro z
    exact (mul_assoc _ _ _).symm
  refine ⟨⟨p, hp.congr (fun A _ => (hEq A).symm)⟩, ?_⟩
  rw [hEq]
  exact hz

/-- On the certified closed source disc the literal measured colour
has the positive diagonal Taylor expansion. This step uses the
native marked endpoint and works with any fixed ordinary chart. -/
theorem HmsosFiniteSourceCertificate.vacuumMeasuredColourTaylorAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (v : LiquidHoneycombWeights) (hv : v ∈ W.weights)
    (j : ℕ) {E : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ B.r E)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ i x, ‖τ i x‖ = 1)
    {d r : ℕ} (p : HmsosSampledShellVacuumRetainedIndex d (r + 1))
    (κ ρ c : ℝ) (V : FiniteVolumeJetChart Γ) :
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V₀ := Q.matched.initialInteraction
    let s := infraredScale D.shell j
    let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (c * s)
    let P (a : CoefficientRgFiniteSource E) (w : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledFiniteMixed_planarWord D g H V₀ Q.kernel j a Γ
        (hmsosSampledFiniteMixed_liftPhase τ) (hmsosSampledFiniteMixed_toQuotientWord Γ w)
    let coeff (a : ℂ) := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V (P (a • A))
    let measured (a : ℂ) :=
      ∑ M : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
        ∑ y, hmsosSampledShell_vacuumColourEngineering Γ p.1 p.2.val u ρ c
          (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (p.1 i) (p.2.val i)
            (fun w => coeff a (decide (i ∈ M.val), w))) y
    HasSum (hmsosSampledVacuum_diagonalTaylor measured) (measured 1) := by
  intro Q
  let _ := Q.ord
  intro D g H V₀ s u P coeff measured
  let R₀ : ℝ := h.data.reserve.radius E
  have hRad : B.r E < R₀ := (h.data.point β hlarge hβ ξ hξ v hv).2.2.2.2.1 E
  have hB : 0 < B.r E := B.r_pos E
  have hRatio : 1 < R₀ / B.r E := (lt_div_iff₀ hB).2 (by simpa only [one_mul] using hRad)
  let R : ℝ≥0 := ⟨(1 + R₀ / B.r E) / 2, by positivity⟩
  have hR : 1 < R := by
    apply (show (1 : ℝ) < (R : ℝ) → 1 < R from fun he => by exact_mod_cast he)
    show 1 < (1 + R₀ / B.r E) / 2
    linarith only [hRatio]
  have hR' : (R : ℝ) < R₀ / B.r E := by
    show (1 + R₀ / B.r E) / 2 < R₀ / B.r E
    linarith only [hRatio]
  let line : ℂ →L[ℂ] CoefficientRgFiniteSource E := (ContinuousLinearMap.id ℂ ℂ).smulRight A
  have hP (w : HmsosSampledShellAbsoluteWord Γ d) :=
    h.vacuumPlanarWordSeriesAt β hlarge hβ ξ hξ v hv j E Γ τ hτ
      (hmsosSampledFiniteMixed_toQuotientWord Γ w)
  refine hmsosSampledShell_measuredVacuumColour_hasSum_of_analyticWord Γ τ p.1 p.2.val u κ ρ s c V
    (fun a => P (a • A)) hR ?_ (fun w => by simpa only [zero_smul] using (hP w).2)
  intro w a ha
  obtain ⟨_, hp⟩ := (hP w).1
  have ha' : ‖a‖ ≤ (R : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have hNorm : ‖line a‖ < R₀ := by
    rw [show line a = a • A from rfl, norm_smul]
    exact (mul_le_mul ha' hA (norm_nonneg _) (NNReal.coe_nonneg R)).trans_lt
      ((lt_div_iff₀ hB).1 hR')
  have hEb : line a ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (h.data.reserve.radius E) := by
    rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
    exact hNorm
  exact (((hp.analyticAt_of_mem hEb).comp (line.analyticAt a)).differentiableAt).differentiableWithinAt

end TiltedIsing.Impl.Transfer

end

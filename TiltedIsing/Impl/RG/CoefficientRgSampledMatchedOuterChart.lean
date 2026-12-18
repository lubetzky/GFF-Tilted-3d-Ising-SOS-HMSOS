-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussian
import TiltedIsing.Impl.RG.CoefficientRgCanonicalRunningLogSupport
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # The ultraviolet quadratic replacement on the sampled member's retained modes -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem adaptedOuterCutoff_opposite_zero
    (D : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ)
    (hq : adaptedInfraredCutoff D 0 q ≠ 0) :
    adaptedInfraredCutoff D 0 (physicalTorusChartDifference (D.shell.p w + q)
      (D.shell.p (physicalDispersionOppositeIndex w))) = 0 := by
  by_contra hn
  let w' := physicalDispersionOppositeIndex w
  let r := 2 * infraredScale D.shell 0 * ‖D.A.symm.toContinuousLinearMap‖
  let d := physicalTorusChartDifference (D.shell.p w + q) (D.shell.p w')
  have hq' : ‖q‖ ≤ r := le_of_not_gt fun h => hq (adaptedInfraredCutoff_zero_of_physicalRadius D 0 h)
  have hd : ‖d‖ ≤ r := le_of_not_gt fun h => hn (adaptedInfraredCutoff_zero_of_physicalRadius D 0 h)
  obtain ⟨m, n, hm⟩ := physicalTorusChartDifference_reconstruct_shell (D.shell.p w + q) (D.shell.p w')
  let t : ℝ × ℝ := (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
  change D.shell.p w + q = D.shell.p w' + d + t at hm
  have he : D.shell.p w - D.shell.p w' - t = d - q := by
    calc
      _ = (D.shell.p w + q) - (D.shell.p w' + t) - q := by abel
      _ = _ := by rw [hm]; abel
  have hdist : momentumTorusDistance (D.shell.p w) (D.shell.p w') ≤ momentumNorm (d - q) := by
    unfold momentumTorusDistance
    refine csInf_le ⟨0, ?_⟩ ⟨m, n, ?_⟩
    · rintro _ ⟨a, b, rfl⟩
      exact momentumNorm_nonneg _
    · exact congrArg momentumNorm he.symm
  have hsep : r < momentumTorusDistance (D.shell.p w) (D.shell.p w') / 8 := by
    have h := D.adapted_separation_margin
    fin_cases w
    · simpa [r, infraredScale, w', physicalDispersionOppositeIndex] using h
    · have heq : momentumTorusDistance (D.shell.p 1) (D.shell.p 0) =
          momentumTorusDistance (D.shell.p 0) (D.shell.p 1) := momentumTorusDistance_comm _ _
      simpa [r, infraredScale, w', physicalDispersionOppositeIndex, heq] using h
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  have hbound : momentumNorm (d - q) ≤ 4 * r := calc
    _ ≤ Real.sqrt 2 * ‖d - q‖ := momentumNorm_le_sqrt_two_mul_productNorm _
    _ ≤ 2 * ‖d - q‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ 2 * (‖d‖ + ‖q‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ _ := by linarith
  linarith [norm_nonneg q]

/-- The ultraviolet modes selected by the sampled outer cutoff use the
physical Fermi centers and the very same cutoff profile. Every retained
mode lies in its own physical chart (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem S2PhysicalChart.outerCutoff_eq_and_mem_localChart
    {F : DressedDispersionSourceFastFamily}
    {y : DressedSourceParameter F.s₀.val F.bStar} {D : AdaptedInfraredCutoffData}
    (h : S2PhysicalChart F y D) :
    let P := sourceFastSetup F y
    (∀ w, D.shell.p w = physicalDispersionPointCoordinates P w) ∧
    adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P ∧
    ∀ w q, adaptedInfraredCutoff D 0 q ≠ 0 → q ∈ physicalDispersionLocalChart P w := by
  obtain ⟨hs, hp, _, _, hA, hχ⟩ := h
  let P := sourceFastSetup F y
  have hsP : P.s0.val = D.shell.dStar.val := congrArg Subtype.val hs.symm
  have hp' (w : Fin 2) : D.shell.p w = physicalDispersionPointCoordinates P w :=
    congrFun hp w
  have hcut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P := by
    funext q
    unfold adaptedInfraredCutoff physicalDispersionAdaptedCutoff
    rw [D.A.map_smul, hχ, ← hA, hsP]
    simp [infraredScale, div_eq_mul_inv, mul_comm, Prod.smul_def, smul_eq_mul]
    rfl
  refine ⟨hp', hcut, fun w q hq => ?_⟩
  have hnorm : ‖q‖ ≤ 2 * infraredScale D.shell 0 * ‖D.A.symm.toContinuousLinearMap‖ :=
    le_of_not_gt fun h => hq (adaptedInfraredCutoff_zero_of_physicalRadius D 0 h)
  have hr := coefficientRgRunningCurvatureLog_radius_add_mesh_lt_pi D 0
    (δ := 0) (by linarith [Real.pi_gt_three])
  have hqπ := hnorm.trans_lt (by simpa only [add_zero] using hr)
  have h₁ : |q.1| < Real.pi := (norm_fst_le q).trans_lt hqπ
  have h₂ : |q.2| < Real.pi := (norm_snd_le q).trans_lt hqπ
  change physicalTorusChartDifference _ _ = q ∧ physicalDispersionAdaptedCutoff P _ = 0
  rw [← hp' w, ← hp' (physicalDispersionOppositeIndex w), ← hcut]
  exact ⟨physicalTorusChartDifference_add_interior_shell (D.shell.p w) q
    (abs_lt.mp h₁).1 (abs_lt.mp h₁).2 (abs_lt.mp h₂).1 (abs_lt.mp h₂).2,
    adaptedOuterCutoff_opposite_zero D w q hq⟩

/-- The compensating two-point symbol for either flavor is the actual
quadratic insertion of the physical Gaussian reorganization. Its
mass is in outer-scale units (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCompensatingJet_symbol_eq
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (q : ℝ × ℝ) :
    (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).symbol
      1 (jetQuadraticLabels w) (fun _ => q) = physicalDispersionChartJet P w q := by
  rw [JetKernel.localize_quadratic_symbol]
  fin_cases w
  · simp [coefficientRgCompensatingJet, physicalDispersionChartJet, physicalDispersionJetPlus,
      Fin.sum_univ_two, jetMomentumCoordinate, add_assoc]
  · simp [coefficientRgCompensatingJet, physicalDispersionChartJet, physicalDispersionJetPlus,
      physicalDispersionJetMinus, Fin.sum_univ_two, jetMomentumCoordinate, add_assoc]
    ring

/-- Assemble the finite bare and dressed Berezin weights on any family of
retained modes of the physical outer chart. The insertion is the symbol
of the same localized kernel appearing in the bulk interaction.
The identity of unnormalized weights includes singular momenta
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem S2PhysicalChart.retainedQuadraticWeight_eq
    {F : DressedDispersionSourceFastFamily}
    {y : DressedSourceParameter F.s₀.val F.bStar} {D : AdaptedInfraredCutoffData}
    (h : S2PhysicalChart F y D) {n : ℕ}
    (w : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (hq : ∀ i, adaptedInfraredCutoff D 0 (q i) ≠ 0) :
    let P := sourceFastSetup F y
    let J := JetKernel.localize D.shell.p (infraredScale D.shell 0) (coefficientRgCompensatingJet y.val)
    let χ i := (adaptedInfraredCutoff D 0 (q i) : ℂ)
    let μ i := P.mu (D.shell.p (w i) + q i)
    let d i := D.shell.D (D.shell.p (w i) + q i)
    let j i := J.symbol 1 (jetQuadraticLabels (w i)) (fun _ => q i)
    let K₀ := movingSlowQuadraticKernel μ χ
    let K₁ := movingSlowQuadraticKernel d χ
    bilinearExp n K₀ = bilinearExp n (movingSlowJetKernel j) * bilinearExp n K₁ := by
  obtain ⟨hp, hcut, hchart⟩ := h.outerCutoff_eq_and_mem_localChart
  obtain ⟨hs, _, hD, _, _, _⟩ := h
  intro P J χ μ d j K₀ K₁
  have hs' : infraredScale D.shell 0 = P.s0.val := by
    change infraredScale D.shell 0 = F.s₀.val
    simpa [infraredScale] using congrArg Subtype.val hs
  have hjet (i : Fin n) : j i = physicalDispersionChartJet P (w i) (q i) := by
    change (JetKernel.localize D.shell.p (infraredScale D.shell 0)
      (coefficientRgCompensatingJet P.y)).symbol 1 (jetQuadraticLabels (w i))
        (fun _ => q i) = _
    rw [hs', coefficientRgCompensatingJet_symbol_eq]
  have hμ (i : Fin n) : μ i - d i = χ i * j i := by
    change P.mu (D.shell.p (w i) + q i) - D.shell.D (D.shell.p (w i) + q i) =
      (adaptedInfraredCutoff D 0 (q i) : ℂ) * j i
    rw [hD, hp (w i), hcut, hjet]
    exact physicalDressedDispersion_chartFactorization P (w i) (q i) (hchart _ _ (hq i))
  have hχ (i : Fin n) : χ i ≠ 0 := Complex.ofReal_ne_zero.mpr (hq i)
  rw [show K₀ = movingSlowJetKernel j + K₁ from
    movingSlowQuadraticKernel_eq_jet_add_dressed μ d χ j hχ hμ,
    TiltedIsing.Impl.Dimers.bipartiteBilinearExp_add]

/-- Extract the physical ultraviolet data from one sampled tie. The same
chart parameter supplies the Fermi centers, actual fast covariance, and
compensation in the initial interaction (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.TiedToMatchedMemberAt.exists_physicalFirstStep
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {a c r : {x : ℝ // 0 < x}}
    {C : FirstStepFamilyConstants} {K : FirstStepFamilyData (DressedSourceParameter s.val b) C}
    (h : O.TiedToMatchedMemberAt F β hβ ξ hξ w s b a c r C K) :
    ∃ (hb : 0 < b) (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
      (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
      (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
      (y : DressedSourceParameter s.val b) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching),
      let fast := kasteleynMovingFastFamilyOf w W s b hb hs hbsmall
      S2PhysicalChart fast y D ∧
      (∀ x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement fast y x) ∧
      C.scale = firstStepFamilyMovingSupportConstant fast.source * s.val ∧
      ∃ hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'),
      ∀ (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (sites : ℕ ≃ (ℤ × ℤ)),
        ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤,
          O.initialInteraction =
            coefficientRgCompensatedInitialInteraction
              (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
              (infraredScale D.shell 0) (sourceFastSetup fast y).y := by
  obtain ⟨hb, W, hs, hbsmall, L, T, y, _, hC, _, _, hcov, _, hsD, hpD, hD, hL, hA, hχ, hp,
    hinit⟩ := h
  refine ⟨hb, W, hs, hbsmall, y, L, T,
    ⟨Subtype.ext hsD, hpD.symm, hD, hL, hA, hχ⟩, hcov y, hC, hp, ?_⟩
  intro Q sites
  obtain ⟨hK, hy⟩ := hinit Q sites
  refine ⟨hK, ?_⟩
  change O.initialInteraction = coefficientRgCompensatedInitialInteraction
    (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
    (infraredScale D.shell 0) y.val
  rw [show infraredScale D.shell 0 = s.val by simp [infraredScale, hsD]]
  exact hy

end TiltedIsing.Impl.RG

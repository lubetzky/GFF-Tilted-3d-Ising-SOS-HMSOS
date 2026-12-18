-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import TiltedIsing.Impl.RG.FirstSourcesMixedMultipliers
import Mathlib.Tactic

/-! # Source allocations on the signed outer UV occurrence rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

private theorem outerSourceAmplitude_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (E : Finset CoefficientRgEdge) {J : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T J) (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (fun A => physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E A) p) X := by
  have hproj (edge : RGTorusEdgeOrbit T) :
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
        torusFirstStepProjectSources T E A edge) X := by
    unfold torusFirstStepProjectSources
    apply Finset.analyticAt_fun_sum
    intro e _
    by_cases he : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) = edge
    · simp only [ite_eq_left he]
      change AnalyticAt ℂ (⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) e)) X
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) e).analyticAt X
    · simp only [ite_eq_right he]
      exact analyticAt_const
  have hExp (edge : RGTorusEdgeOrbit T) :
      AnalyticAt ℂ (fun A => Complex.exp (torusFirstStepProjectSources T E A edge)) X :=
    analyticAt_cexp.comp (hproj edge)
  unfold physicalTorusOuterAmplitude
  apply analyticAt_const.fun_mul
  apply analyticAt_const.fun_mul
  cases p with
  | inl P =>
      change AnalyticAt ℂ (fun A => ∏ e ∈ P.val,
        Complex.exp (torusFirstStepProjectSources T E A e)) X
      exact Finset.analyticAt_fun_prod P.val (fun _ _ => hExp _)
  | inr f =>
      exact (hExp f.val).fun_sub analyticAt_const

/-- All source dependence of an actual outer history resides at its
labelled endpoints. Its Fourier assignment and forest integral are
held fixed as the source varies. -/
theorem physicalTorusOuterHistoryRow_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace m)
    (U : Finset (Fin (2*m))) (i : PhysicalTorusOuterHistory J k m)
    (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (fun A => physicalTorusOuterHistoryRow D β ξ hT cut y
      (torusFirstStepProjectSources T E A) C L U i) X := by
  unfold physicalTorusOuterHistoryRow
  dsimp only
  exact (analyticAt_const.fun_mul (Finset.univ.analyticAt_fun_prod
    (fun v _ => outerSourceAmplitude_analyticAt D β ξ hT cut y E (i.1 v) X))).fun_mul analyticAt_const

/-- Read the repeated coefficient of a single original outer history
by assigning its two labelled directions to the original endpoints.
Both directions may hit the same endpoint. The factor 1/2! is outside
the allocation sum and the factor 1/k! is outside the connected tuple.
See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterHistoryRow_repeated_eq_allocations
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace m)
    (U : Finset (Fin (2*m))) (i : PhysicalTorusOuterHistory J k m) (e : E) :
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let contraction := torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label)
      (L ∘ physicalTorusOuterWordVector ∘ label) U i.2
    let endpoint v (A : CoefficientRgFiniteSource E) := physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E A) (i.1 v)
    let direction : Fin 2 → CoefficientRgFiniteSource E := fun _ => Pi.single e 1
    coefficientRgSourceTaylorReadout (fun A => physicalTorusOuterHistoryRow D β ξ hT cut y
        (torusFirstStepProjectSources T E A) C L U i) (fun _ : Fin 2 => e) =
      ((2 : ℕ).factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * contraction *
        ∑ owner : Fin 2 → Fin k, ∏ v,
          sourceDirectionalDerivative (sourceAllocatedDirections owner direction v) (endpoint v) 0 := by
  intro word label contraction endpoint direction
  let f (A : CoefficientRgFiniteSource E) := ∏ v, endpoint v A
  have hf : AnalyticAt ℂ f 0 := Finset.univ.analyticAt_fun_prod (fun v _ =>
    outerSourceAmplitude_analyticAt D β ξ hT cut y E (i.1 v) 0)
  have hrow :
      (fun A => physicalTorusOuterHistoryRow D β ξ hT cut y
        (torusFirstStepProjectSources T E A) C L U i) =
        fun A => ((k.factorial : ℂ)⁻¹ * contraction) • f A := by
    funext A
    change ((k.factorial : ℂ)⁻¹ * f A) * contraction = _
    rw [smul_eq_mul]
    ring
  unfold coefficientRgSourceTaylorReadout
  rw [hrow, iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  change _ * (_ * iteratedFDeriv ℂ 2 (fun A => ∏ v, endpoint v A) 0 direction) = _
  rw [iteratedFDeriv_prod_eq_sourceAllocations endpoint (fun v =>
    outerSourceAmplitude_analyticAt D β ξ hT cut y E (i.1 v) 0)]
  ring

/-- The actual repeated coefficient of the outer logarithm is the
finite signed sum of the repeated coefficients of its original
contraction histories at each connected order, in every channel. -/
theorem physicalTorusOuterLogOrder_repeated_hasSum_history
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (e : E) (n : ℕ) (U : Finset (Fin (2*G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    let L := physicalTorusOuterSiteMap G O cut r out
    let row (i : PhysicalTorusOuterHistory J (n+1) G.modes) (A : CoefficientRgFiniteSource E) :=
      physicalTorusOuterHistoryRow D β ξ hT cut G.twist (torusFirstStepProjectSources T E A) C L U i
    let word : Fin 2 → E := fun _ => e
    HasSum (fun i => coefficientRgSourceTaylorReadout (row i) word)
      (coefficientRgSourceTaylorReadout
        (fun A => (monomialBasis G.modes).coord U
          (physicalTorusOuterLogOrder D β ξ hT G S O cut r out A (n+1))) word) := by
  intro J C L row word
  let I := PhysicalTorusOuterHistory J (n+1) G.modes
  let _ : Fintype I := by
    unfold I PhysicalTorusOuterHistory
    infer_instance
  have hrow (A : CoefficientRgFiniteSource E) :
      (monomialBasis G.modes).coord U (physicalTorusOuterLogOrder D β ξ hT G S O cut r out A (n+1)) =
        ∑ i : I, row i A := by
    rw [← (physicalTorusOuterLogOrder_coord_hasSum_history D β ξ hT G S O cut r out A n U).tsum_eq,
      tsum_fintype]
  have ha (i : I) : ContDiffAt ℂ 2 (row i) 0 :=
    (physicalTorusOuterHistoryRow_analyticAt D β ξ hT cut G.twist C L U i 0).contDiffAt
  convert hasSum_fintype (fun i : I => coefficientRgSourceTaylorReadout (row i) word) using 1
  simp_rw [hrow]
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ha i)]
  simp only [sum_apply, Finset.mul_sum]

private theorem outerSourceFactor_norm_le_saturation
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (A : RGTorusEdgeOrbit T → ℂ) (R : ℝ) (hR : 0 ≤ R) (hA : ∀ e, ‖A e‖ ≤ R)
    (p : TorusFirstTreesInput T J) :
    ‖torusFirstTreesInputSourceFactor A p‖ ≤
      ‖torusFirstTreesInputSourceFactor (fun _ => (R : ℂ)) p‖ := by
  cases p with
  | inl P =>
      simp only [torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, norm_prod,
        Complex.norm_exp, Complex.ofReal_re]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun _ _ => Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hA _)))
  | inr f =>
      simp only [torusFirstTreesInputSourceFactor]
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hR))]
      exact firstSource_norm_exp_sub_one_le (hA f.val)

/-- One source-independent saturation dominates every actual outer
history on the common closed source disc. Free-edge sources keep their
exponential increment and consequently vanish at the disc centre.
The original quotient projection includes coincident source images. -/
theorem physicalTorusOuterHistoryRow_norm_le_saturation_of_sourceDisc
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace m)
    (U : Finset (Fin (2*m))) (i : PhysicalTorusOuterHistory J k m)
    (R : ℝ) (hR : 0 ≤ R) (hX : ‖X‖ ≤ R / (E.card + 1)) :
    ‖physicalTorusOuterHistoryRow D β ξ hT cut y (torusFirstStepProjectSources T E X) C L U i‖ ≤
      ‖physicalTorusOuterHistoryRow D β ξ hT cut y (fun _ => (R : ℂ)) C L U i‖ := by
  let A := torusFirstStepProjectSources T E X
  have hA (j : RGTorusEdgeOrbit T) : ‖A j‖ ≤ R := by
    calc
      _ ≤ ∑ e : E, ‖if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) = j then X e else 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _e : E, ‖X‖ := Finset.sum_le_sum fun e _ => by
        split_ifs
        · exact norm_le_pi_norm X e
        · simp
      _ ≤ R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        have h := (le_div_iff₀ (by positivity : 0 < (E.card : ℝ) + 1)).mp hX
        nlinarith only [h, norm_nonneg X]
  simp only [physicalTorusOuterHistoryRow, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro v _
  simp only [physicalTorusOuterAmplitude, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (outerSourceFactor_norm_le_saturation A R hR hA (i.1 v))
      (norm_nonneg _)) (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3


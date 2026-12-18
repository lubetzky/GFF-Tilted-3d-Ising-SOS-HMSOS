-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastRegularity
public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeGlobalZeros
public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedCovarianceSpatial
public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedRemainderSymbolJets
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellPeriodization
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Tree-shell control for a generic annular shell multiplier

The Gram half of `lem:infrared-covariance` (Lemma 5.18 [`lem:infrared-covariance`]) for an arbitrary
continuous, compactly supported multiplier on the adapted annulus: the jet
Gram vectors are the annular `L²` factors of the multiplier, so their norms
depend only on the annular mass and the adapted chart. Together with the
weighted line bounds this is `JetKernelTreeShellControl`. The private
lemmas are the generic-multiplier versions of those of
`CoefficientRgStatementsFirstIntegrationGramAdapter` (which treats the
dressed family's adapted multiplier).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace TensorProduct
open MeasureTheory

private theorem adaptedAnnulus_jetLegMultiplier_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (α : Fin 4) (m : JetMultiIndex)
    (q : ℝ × ℝ) (hq : q ∈ adaptedInfraredMomentumAnnulus D j) :
    ‖jetLegMultiplier α m q‖ ≤
      (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) ^ m.order := by
  let qC := Complex.equivRealProd.symm q
  have hqC : ‖qC‖ ≤
      2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j := by
    have h := jetShell_norm_le_adaptedMomentumInverse D qC
    have hcoord : (qC.re, qC.im) = q := by
      simp [qC]
    rw [hcoord] at h
    change infraredScale D.shell j / 2 ≤ momentumNorm (D.A q) ∧
      momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j at hq
    calc
      ‖qC‖ ≤ ‖jetAdaptedMomentumInverse D‖ * momentumNorm (D.A q) := h
      _ ≤ ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell j) :=
        mul_le_mul_of_nonneg_left hq.2 (norm_nonneg _)
      _ = 2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j := by ring
  have hsign : |jetLabelSign α| = 1 := by
    unfold jetLabelSign
    split_ifs <;> norm_num
  have hcoord (a : Fin 2) : |jetMomentumCoordinate q a| ≤ ‖qC‖ := by
    fin_cases a
    · change |q.1| ≤ ‖qC‖
      have heq : qC.re = q.1 := by simp [qC]
      rw [← heq]
      exact Complex.abs_re_le_norm qC
    · change |q.2| ≤ ‖qC‖
      have heq : qC.im = q.2 := by simp [qC]
      rw [← heq]
      exact Complex.abs_im_le_norm qC
  have hfactor (a : Fin 2) :
      ‖Complex.I * ((jetLabelSign α * jetMomentumCoordinate q a : ℝ) : ℂ)‖ ≤
        2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, hsign, one_mul]
    exact hcoord a |>.trans hqC
  unfold jetLegMultiplier
  rw [norm_prod]
  calc
    ∏ a : Fin 2,
        ‖(Complex.I * ((jetLabelSign α * jetMomentumCoordinate q a : ℝ) : ℂ)) ^
          m.val a‖ ≤
      ∏ a : Fin 2,
        (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) ^ m.val a := by
      apply Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
      intro a ha
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfactor a) _
    _ = (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) ^ m.order := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp [JetMultiIndex.order, Fin.sum_univ_two]

private noncomputable def adaptedShellGramSymbol
    (G : Fin 2 → ℝ × ℝ → ℂ) (flavor : Fin 2)
    (q : ℝ × ℝ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * G flavor q

private noncomputable def adaptedShellJetLeftCoefficient
    (l : JetLeg) (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  conj (jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x)) *
    conj (jetLegMultiplier l.1 l.2 q)

private noncomputable def adaptedShellJetRightCoefficient
    (l : JetLeg) (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x) *
    jetLegMultiplier l.1 l.2 q

private noncomputable def adaptedShellJetLeftDensity
    (G : Fin 2 → ℝ × ℝ → ℂ) (l : JetLeg) (x : ℤ × ℤ)
    (q : ℝ × ℝ) : ℂ :=
  adaptedShellJetLeftCoefficient l x q *
    infraredGramLeft (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)

private noncomputable def adaptedShellJetRightDensity
    (G : Fin 2 → ℝ × ℝ → ℂ) (l : JetLeg) (x : ℤ × ℤ)
    (q : ℝ × ℝ) : ℂ :=
  adaptedShellJetRightCoefficient l x q *
    infraredGramRight (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)

private theorem jetShellPhase_norm (l : JetLeg) (x : ℤ × ℤ) (q : ℝ × ℝ) :
    ‖jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x)‖ = 1 := by
  unfold jetShellPhase
  rw [show Complex.I * ((jetLabelSign l.1 *
      inner ℝ (Complex.equivRealProd.symm q) (jetShellSite x) : ℝ) : ℂ) =
      ((jetLabelSign l.1 * inner ℝ (Complex.equivRealProd.symm q)
        (jetShellSite x) : ℝ) : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem jetShellPhase_continuous (l : JetLeg) (x : ℤ × ℤ) :
    Continuous (fun q : ℝ × ℝ =>
      jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x)) := by
  have hdot : Continuous (fun q : ℝ × ℝ =>
      q.1 * (x.1 : ℝ) + q.2 * (x.2 : ℝ)) := by
    fun_prop
  have hinner (q : ℝ × ℝ) :
      inner ℝ (Complex.equivRealProd.symm q) (jetShellSite x) =
        q.1 * (x.1 : ℝ) + q.2 * (x.2 : ℝ) := by
    simp [Complex.inner, jetShellSite]
    ring
  have hsignCont : Continuous (fun _ : ℝ × ℝ => jetLabelSign l.1) := continuous_const
  have hrealEq : (fun q : ℝ × ℝ =>
      jetLabelSign l.1 * inner ℝ (Complex.equivRealProd.symm q) (jetShellSite x)) =
      (fun q => jetLabelSign l.1 * (q.1 * (x.1 : ℝ) + q.2 * (x.2 : ℝ))) := by
    funext q
    rw [hinner]
  have hreal : Continuous (fun q : ℝ × ℝ =>
      jetLabelSign l.1 * inner ℝ (Complex.equivRealProd.symm q) (jetShellSite x)) := by
    rw [hrealEq]
    exact hsignCont.mul hdot
  unfold jetShellPhase
  apply Complex.continuous_exp.comp
  exact continuous_const.mul (Complex.continuous_ofReal.comp hreal)

private theorem adaptedInfraredMomentumAnnulus_measurableSet
    (D : AdaptedInfraredCutoffData) (j : ℕ) :
    MeasurableSet (adaptedInfraredMomentumAnnulus D j) := by
  have hcont : Continuous (fun q : ℝ × ℝ => momentumNorm (D.A q)) := by
    fun_prop [momentumNorm]
  change MeasurableSet {q : ℝ × ℝ |
    infraredScale D.shell j / 2 ≤ momentumNorm (D.A q) ∧
      momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j}
  exact (isClosed_le continuous_const hcont).measurableSet.inter
    (isClosed_le hcont continuous_const).measurableSet

private theorem adaptedShellJetLeftDensity_memLp
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (l : JetLeg) (x : ℤ × ℤ)
    (hm : Integrable (adaptedShellGramSymbol G (infraredLabelFlavor l.1))
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    MemLp (adaptedShellJetLeftDensity G l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)) := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hbase : MemLp (fun q => infraredGramLeft
      (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)) 2 μ :=
    (infraredGramFactor_memLp hm).1
  have hcoeffCont : Continuous (adaptedShellJetLeftCoefficient l x) := by
    unfold adaptedShellJetLeftCoefficient
    exact (continuous_star.comp (jetShellPhase_continuous l x)).mul
      (continuous_star.comp (jetLegMultiplier_contDiff l.1 l.2).continuous)
  have hcoeffBound : ∀ᵐ q ∂μ,
      ‖adaptedShellJetLeftCoefficient l x q‖ ≤
        (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) ^ l.2.order := by
    filter_upwards [ae_restrict_mem (adaptedInfraredMomentumAnnulus_measurableSet D j)]
      with q hq
    unfold adaptedShellJetLeftCoefficient
    rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
    have hp : ‖jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x)‖ = 1 :=
      jetShellPhase_norm l x q
    rw [hp, one_mul]
    exact adaptedAnnulus_jetLegMultiplier_norm_le D j l.1 l.2 q hq
  have hcoeff : MemLp (adaptedShellJetLeftCoefficient l x) (⊤ : ENNReal) μ :=
    memLp_top_of_bound hcoeffCont.aestronglyMeasurable _ hcoeffBound
  change MemLp (fun q => adaptedShellJetLeftCoefficient l x q *
    infraredGramLeft (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)) 2 μ
  exact hcoeff.mul hbase

private theorem adaptedShellJetRightDensity_memLp
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (l : JetLeg) (x : ℤ × ℤ)
    (hm : Integrable (adaptedShellGramSymbol G (infraredLabelFlavor l.1))
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    MemLp (adaptedShellJetRightDensity G l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)) := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hbase : MemLp (fun q => infraredGramRight
      (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)) 2 μ :=
    (infraredGramFactor_memLp hm).2
  have hcoeffCont : Continuous (adaptedShellJetRightCoefficient l x) := by
    unfold adaptedShellJetRightCoefficient
    exact (jetShellPhase_continuous l x).mul
      (jetLegMultiplier_contDiff l.1 l.2).continuous
  have hcoeffBound : ∀ᵐ q ∂μ,
      ‖adaptedShellJetRightCoefficient l x q‖ ≤
        (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) ^ l.2.order := by
    filter_upwards [ae_restrict_mem (adaptedInfraredMomentumAnnulus_measurableSet D j)]
      with q hq
    unfold adaptedShellJetRightCoefficient
    rw [norm_mul]
    have hp : ‖jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x)‖ = 1 :=
      jetShellPhase_norm l x q
    rw [hp, one_mul]
    exact adaptedAnnulus_jetLegMultiplier_norm_le D j l.1 l.2 q hq
  have hcoeff : MemLp (adaptedShellJetRightCoefficient l x) (⊤ : ENNReal) μ :=
    memLp_top_of_bound hcoeffCont.aestronglyMeasurable _ hcoeffBound
  change MemLp (fun q => adaptedShellJetRightCoefficient l x q *
    infraredGramRight (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)) 2 μ
  exact hcoeff.mul hbase

private theorem adaptedShellJetLp_norm_sq_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m a : α → ℂ} {b : ℂ → ℂ} {M A : ℝ}
    (hm : Integrable m μ)
    (hLp : MemLp (fun q => a q * b (m q)) 2 μ)
    (hcoef : ∀ᵐ q ∂μ, ‖a q‖ ≤ A) (hA : 0 ≤ A)
    (hfactor : ∀ z, ‖b z‖ ^ 2 = ‖z‖)
    (hmass : ∫ q, ‖m q‖ ∂μ ≤ M) (hM : 0 ≤ M) :
    ‖hLp.toLp (fun q => a q * b (m q))‖ ^ 2 ≤ A ^ 2 * M := by
  have hleftInt : Integrable (fun q => ‖a q * b (m q)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  have hrightInt : Integrable (fun q => A ^ 2 * ‖m q‖) μ := by
    simpa [mul_comm] using hm.norm.const_mul (A ^ 2)
  have hpoint : ∀ᵐ q ∂μ, ‖a q * b (m q)‖ ^ 2 ≤ A ^ 2 * ‖m q‖ := by
    filter_upwards [hcoef] with q hq
    rw [norm_mul, mul_pow, hfactor]
    have hsq : ‖a q‖ ^ 2 ≤ A ^ 2 := by nlinarith [norm_nonneg (a q)]
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg (m q))
  have hmono := integral_mono_ae hleftInt hrightInt hpoint
  rw [infraredGram_toLp_norm_sq hLp]
  calc
    (∫ q, ‖a q * b (m q)‖ ^ 2 ∂μ) ≤ ∫ q, A ^ 2 * ‖m q‖ ∂μ := hmono
    _ = A ^ 2 * ∫ q, ‖m q‖ ∂μ := integral_const_mul _ _
    _ ≤ A ^ 2 * M := mul_le_mul_of_nonneg_left hmass (sq_nonneg _)

private theorem adaptedShellJetLp_inner
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m a b : α → ℂ} {c d : ℂ → ℂ}
    (ha : MemLp (fun q => a q * c (m q)) 2 μ)
    (hb : MemLp (fun q => b q * d (m q)) 2 μ)
    (hfactor : ∀ z, star (c z) * d z = z) :
    ⟪ha.toLp (fun q => a q * c (m q)), hb.toLp (fun q => b q * d (m q))⟫_ℂ =
      ∫ q, star (a q) * b q * m q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with q hqa hqb
  rw [hqa, hqb, RCLike.inner_apply']
  simp only [map_mul]
  calc
    star (a q) * star (c (m q)) * (b q * d (m q)) =
        star (a q) * b q * (star (c (m q)) * d (m q)) := by ring_nf
    _ = star (a q) * b q * m q := by rw [hfactor]

private noncomputable def adaptedShellJetLeftColor (l : JetLeg) :
    EuclideanSpace ℂ (Fin 2) :=
  if l.1.val % 2 = 0 then
    PiLp.single 2 (infraredLabelFlavor l.1) (1 : ℂ)
  else 0

private noncomputable def adaptedShellJetRightColor (l : JetLeg) :
    EuclideanSpace ℂ (Fin 2) :=
  if l.1.val % 2 = 1 then
    PiLp.single 2 (infraredLabelFlavor l.1) (1 : ℂ)
  else 0

private theorem adaptedShellJetColor_inner (l m : JetLeg) :
    ⟪adaptedShellJetLeftColor l, adaptedShellJetRightColor m⟫_ℂ =
      if l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
          infraredLabelFlavor l.1 = infraredLabelFlavor m.1 then 1 else 0 := by
  by_cases hl : l.1.val % 2 = 0 <;> by_cases hm : m.1.val % 2 = 1 <;>
    by_cases hf : infraredLabelFlavor l.1 = infraredLabelFlavor m.1 <;>
    simp [adaptedShellJetLeftColor, adaptedShellJetRightColor, hl, hm, hf,
      PiLp.inner_apply, PiLp.single_apply]

private theorem adaptedShellJetLpPairing_eq_multiplierJets
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ)
    (hzero : ∀ v q, q ∉ adaptedInfraredMomentumAnnulus D j → G v q = 0) (w : Fin 2)
    (m m' : JetMultiIndex) (x y : ℤ × ℤ)
    (hLpL : MemLp (fun q => adaptedShellJetLeftCoefficient (jetBlackLabel w, m) x q *
      infraredGramLeft (adaptedShellGramSymbol G w q)) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)))
    (hLpR : MemLp (fun q => adaptedShellJetRightCoefficient (jetWhiteLabel w, m') y q *
      infraredGramRight (adaptedShellGramSymbol G w q)) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    ⟪hLpL.toLp (fun q => adaptedShellJetLeftCoefficient (jetBlackLabel w, m) x q *
        infraredGramLeft (adaptedShellGramSymbol G w q)),
      hLpR.toLp (fun q => adaptedShellJetRightCoefficient (jetWhiteLabel w, m') y q *
        infraredGramRight (adaptedShellGramSymbol G w q))⟫_ℂ =
      jetShellMultiplierJets
        (fun v => jetShellInverseDensity 1
          (fun q => G v q)) m m' w (x - y) := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  let l : JetLeg := (jetBlackLabel w, m)
  let r : JetLeg := (jetWhiteLabel w, m')
  let ml : ℝ × ℝ → ℂ := adaptedShellGramSymbol G w
  let cl := adaptedShellJetLeftCoefficient l x
  let cr := adaptedShellJetRightCoefficient r y
  have hinner := adaptedShellJetLp_inner (m := ml) (a := cl) (b := cr)
    (c := infraredGramLeft) (d := infraredGramRight) hLpL hLpR infraredGramFactor_inner
  rw [hinner]
  let f (q : ℝ × ℝ) :=
    jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q) (jetShellSite x) *
      (jetLegMultiplier (jetBlackLabel w) m q *
        (jetShellPhase (jetWhiteLabel w) (Complex.equivRealProd.symm q) (jetShellSite y) *
          (jetLegMultiplier (jetWhiteLabel w) m' q * ml q)))
  have hpoint (q : ℝ × ℝ) :
      star (cl q) * cr q * ml q = f q := by
    dsimp [cl, cr, f, l, r]
    simp only [adaptedShellJetLeftCoefficient, adaptedShellJetRightCoefficient,
      map_mul, Complex.conj_conj]
    ring
  have hzero (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) : f q = 0 := by
    have hz := hzero w q hq
    simp [f, ml, adaptedShellGramSymbol, hz]
  have hrestricted : (∫ q, f q ∂μ) = ∫ q, f q := by
    dsimp [μ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  calc
    (∫ q, star (cl q) * cr q * ml q ∂μ) = ∫ q, f q ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with q
      exact hpoint q
    _ = ∫ q, f q := hrestricted
    _ = ∫ q : ℝ × ℝ,
        jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q)
          (jetShellSite (x - y)) *
          (jetLegMultiplier (jetBlackLabel w) m q *
            (jetLegMultiplier (jetWhiteLabel w) m' q *
              jetShellInverseDensity 1
                (G w)
                (Complex.equivRealProd.symm q))) := by
      apply integral_congr_ae
      filter_upwards [] with q
      have hp := jetShellPhase_black_white w (Complex.equivRealProd.symm q) x y
      calc
        f q = (jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q)
            (jetShellSite x) *
          jetShellPhase (jetWhiteLabel w) (Complex.equivRealProd.symm q)
            (jetShellSite y)) *
          (jetLegMultiplier (jetBlackLabel w) m q *
            jetLegMultiplier (jetWhiteLabel w) m' q) *
          (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
            G w q := by
          simp [f, ml, adaptedShellGramSymbol]
          ring
        _ = jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q)
            (jetShellSite (x - y)) *
          (jetLegMultiplier (jetBlackLabel w) m q *
            (jetLegMultiplier (jetWhiteLabel w) m' q *
              (((2 * Real.pi : ℝ) ^ 2)⁻¹ : ℂ) *
                G w q)) := by
          rw [hp]
          field_simp [Real.pi_ne_zero]
          push_cast
          <;> ring
        _ = _ := by
          simp only [jetShellInverseDensity, one_mul]
          have hcoords :
              ((Complex.equivRealProd.symm q).re,
                (Complex.equivRealProd.symm q).im) = q := by
            apply Prod.ext <;> simp [Complex.equivRealProd_symm_apply]
          rw [hcoords]
          field_simp [Real.pi_ne_zero]
          push_cast
          <;> ring
    _ = jetShellMultiplierJets
        (fun v => jetShellInverseDensity 1
          (fun q => G v q)) m m' w (x - y) := by
      unfold jetShellMultiplierJets
      rw [← Complex.volume_preserving_equiv_real_prod.integral_comp'
        (fun q : ℝ × ℝ =>
          jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q)
            (jetShellSite (x - y)) *
            (jetLegMultiplier (jetBlackLabel w) m q *
              (jetLegMultiplier (jetWhiteLabel w) m' q *
                jetShellInverseDensity 1 (G w)
                  (Complex.equivRealProd.symm q))))]
      apply integral_congr_ae
      filter_upwards [] with q
      simp only [Complex.measurableEquivRealProd_apply]
      have hq : Complex.equivRealProd.symm (q.re, q.im) = q := by
        apply Complex.ext <;> simp [Complex.equivRealProd_symm_apply]
      rw [hq]
      simp only [jetShellInverseDensity, one_mul]
      ring

/-- The normalized Fourier symbol is integrable on its adapted annulus. -/
private theorem adaptedShellGramSymbol_integrable
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (flavor : Fin 2)
    (hGcont : Continuous (G flavor)) (hGcompact : HasCompactSupport (G flavor)) :
    Integrable (adaptedShellGramSymbol G flavor)
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)) := by
  have hcont : Continuous (adaptedShellGramSymbol G flavor) := by
    unfold adaptedShellGramSymbol
    exact continuous_const.mul hGcont
  have hcompact : HasCompactSupport (adaptedShellGramSymbol G flavor) := by
    unfold adaptedShellGramSymbol
    exact hGcompact.mul_left
  exact hcont.integrable_of_hasCompactSupport hcompact |>.restrict

/-- Jet-modulated annular Gram vectors have the scale-correct norm. -/
private theorem adaptedShellJetLp_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (l : JetLeg) (x : ℤ × ℤ)
    (hint : Integrable (adaptedShellGramSymbol G (infraredLabelFlavor l.1))
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)))
    (B K cΓ : ℝ) (hB : 0 < B) (hK : 1 ≤ K) (hcΓ : 0 < cΓ)
    (hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K)
    (hΓ : ((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B * K ^ 4 ≤ cΓ)
    (hmass : ∫ q, ‖adaptedShellGramSymbol G (infraredLabelFlavor l.1) q‖ ∂
        volume.restrict (adaptedInfraredMomentumAnnulus D j) ≤
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D.shell j)
    (hleft : MemLp (adaptedShellJetLeftDensity G l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    ‖hleft.toLp (adaptedShellJetLeftDensity G l x)‖ ≤
      Real.sqrt (cΓ * infraredScale D.shell j) *
        infraredScale D.shell j ^ l.2.order := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  let s := infraredScale D.shell j
  let a := 2 * ‖jetAdaptedMomentumInverse D‖ * s
  let n := l.2.order
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcoef : ∀ᵐ q ∂μ,
      ‖adaptedShellJetLeftCoefficient l x q‖ ≤ a ^ n := by
    filter_upwards [ae_restrict_mem (adaptedInfraredMomentumAnnulus_measurableSet D j)]
      with q hq
    unfold adaptedShellJetLeftCoefficient
    rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
    rw [jetShellPhase_norm l x q, one_mul]
    exact adaptedAnnulus_jetLegMultiplier_norm_le D j l.1 l.2 q hq
  have hnormsq := adaptedShellJetLp_norm_sq_le
    hint hleft hcoef
    (pow_nonneg ha n) (fun z => infraredGramFactor_norms z |>.1 ▸ by
      rw [Real.sq_sqrt (norm_nonneg z)]) hmass
    (mul_nonneg (mul_nonneg (by positivity) hB.le) hs.le)
  have hα : 0 ≤ 2 * ‖jetAdaptedMomentumInverse D‖ := by positivity
  have hαK : 2 * ‖jetAdaptedMomentumInverse D‖ ≤ K := by linarith
  have hn : n ≤ 2 := l.2.property
  have hpow : a ^ (2 * n) ≤ K ^ 4 * s ^ (2 * n) := by
    have hpα := pow_le_pow_left₀ hα hαK (2 * n)
    have hpK := pow_le_pow_right₀ hK (by omega : 2 * n ≤ 4)
    calc
      _ = (2 * ‖jetAdaptedMomentumInverse D‖) ^ (2 * n) * s ^ (2 * n) := by
        dsimp [a]
        rw [mul_pow]
      _ ≤ K ^ (2 * n) * s ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hpα (pow_nonneg hs.le _)
      _ ≤ K ^ 4 * s ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hpK (pow_nonneg hs.le _)
  have hnormsq' : ‖hleft.toLp (adaptedShellJetLeftDensity G l x)‖ ^ 2 ≤
      cΓ * s * s ^ (2 * n) := by
    calc
      _ ≤ a ^ (2 * n) *
          ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) := by
        have hpowEq : (a ^ n) ^ 2 = a ^ (2 * n) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hpowEq] at hnormsq
        change ‖hleft.toLp (adaptedShellJetLeftDensity G l x)‖ ^ 2 ≤
          a ^ (2 * n) * ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) at hnormsq
        exact hnormsq
      _ ≤ (K ^ 4 * s ^ (2 * n)) *
          ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ cΓ * s * s ^ (2 * n) := by
        calc
          _ = ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) *
              K ^ 4) *
              (s * s ^ (2 * n)) := by ring
          _ ≤ cΓ * (s * s ^ (2 * n)) :=
            mul_le_mul_of_nonneg_right hΓ
              (mul_nonneg hs.le (pow_nonneg hs.le _))
          _ = cΓ * s * s ^ (2 * n) := by ring
  have htarget : 0 ≤ Real.sqrt (cΓ * s) * s ^ n := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) htarget).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hcΓ.le hs.le)]
  convert hnormsq' using 1 <;> ring

private theorem adaptedShellJetRightLp_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (l : JetLeg) (x : ℤ × ℤ)
    (hint : Integrable (adaptedShellGramSymbol G (infraredLabelFlavor l.1))
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)))
    (B K cΓ : ℝ) (hB : 0 < B) (hK : 1 ≤ K) (hcΓ : 0 < cΓ)
    (hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K)
    (hΓ : ((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B * K ^ 4 ≤ cΓ)
    (hmass : ∫ q, ‖adaptedShellGramSymbol G (infraredLabelFlavor l.1) q‖ ∂
        volume.restrict (adaptedInfraredMomentumAnnulus D j) ≤
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D.shell j)
    (hright : MemLp (adaptedShellJetRightDensity G l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    ‖hright.toLp (adaptedShellJetRightDensity G l x)‖ ≤
      Real.sqrt (cΓ * infraredScale D.shell j) *
        infraredScale D.shell j ^ l.2.order := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  let s := infraredScale D.shell j
  let a := 2 * ‖jetAdaptedMomentumInverse D‖ * s
  let n := l.2.order
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcoef : ∀ᵐ q ∂μ,
      ‖adaptedShellJetRightCoefficient l x q‖ ≤ a ^ n := by
    filter_upwards [ae_restrict_mem (adaptedInfraredMomentumAnnulus_measurableSet D j)]
      with q hq
    unfold adaptedShellJetRightCoefficient
    rw [norm_mul]
    rw [jetShellPhase_norm l x q, one_mul]
    exact adaptedAnnulus_jetLegMultiplier_norm_le D j l.1 l.2 q hq
  have hnormsq := adaptedShellJetLp_norm_sq_le
    hint hright hcoef
    (pow_nonneg ha n) (fun z => infraredGramFactor_norms z |>.2 ▸ by
      rw [Real.sq_sqrt (norm_nonneg z)]) hmass
    (mul_nonneg (mul_nonneg (by positivity) hB.le) hs.le)
  have hα : 0 ≤ 2 * ‖jetAdaptedMomentumInverse D‖ := by positivity
  have hαK : 2 * ‖jetAdaptedMomentumInverse D‖ ≤ K := by linarith
  have hn : n ≤ 2 := l.2.property
  have hpow : a ^ (2 * n) ≤ K ^ 4 * s ^ (2 * n) := by
    have hpα := pow_le_pow_left₀ hα hαK (2 * n)
    have hpK := pow_le_pow_right₀ hK (by omega : 2 * n ≤ 4)
    calc
      _ = (2 * ‖jetAdaptedMomentumInverse D‖) ^ (2 * n) * s ^ (2 * n) := by
        dsimp [a]
        rw [mul_pow]
      _ ≤ K ^ (2 * n) * s ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hpα (pow_nonneg hs.le _)
      _ ≤ K ^ 4 * s ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hpK (pow_nonneg hs.le _)
  have hnormsq' : ‖hright.toLp (adaptedShellJetRightDensity G l x)‖ ^ 2 ≤
      cΓ * s * s ^ (2 * n) := by
    calc
      _ ≤ a ^ (2 * n) * ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) := by
        have hpowEq : (a ^ n) ^ 2 = a ^ (2 * n) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hpowEq] at hnormsq
        change ‖hright.toLp (adaptedShellJetRightDensity G l x)‖ ^ 2 ≤
          a ^ (2 * n) * ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) at hnormsq
        exact hnormsq
      _ ≤ (K ^ 4 * s ^ (2 * n)) * ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ cΓ * s * s ^ (2 * n) := by
        calc
          _ = ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * K ^ 4) *
              (s * s ^ (2 * n)) := by ring
          _ ≤ cΓ * (s * s ^ (2 * n)) :=
            mul_le_mul_of_nonneg_right hΓ
              (mul_nonneg hs.le (pow_nonneg hs.le _))
          _ = cΓ * s * s ^ (2 * n) := by ring
  have htarget : 0 ≤ Real.sqrt (cΓ * s) * s ^ n := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) htarget).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hcΓ.le hs.le)]
  convert hnormsq' using 1 <;> ring

private theorem jetLabel_even_eq_black (α : Fin 4) (h : α.val % 2 = 0) :
    α = jetBlackLabel (infraredLabelFlavor α) := by
  fin_cases α <;> simp [infraredLabelFlavor, jetBlackLabel] at h ⊢

private theorem jetLabel_odd_eq_white (α : Fin 4) (h : α.val % 2 = 1) :
    α = jetWhiteLabel (infraredLabelFlavor α) := by
  fin_cases α <;> simp [infraredLabelFlavor, jetWhiteLabel] at h ⊢

private theorem infraredLabelFlavor_jetBlackLabel (w : Fin 2) :
    infraredLabelFlavor (jetBlackLabel w) = w := by
  apply Fin.ext
  simp [infraredLabelFlavor, jetBlackLabel] <;> omega

private theorem infraredLabelFlavor_jetWhiteLabel (w : Fin 2) :
    infraredLabelFlavor (jetWhiteLabel w) = w := by
  apply Fin.ext
  simp [infraredLabelFlavor, jetWhiteLabel] <;> omega

private theorem adaptedShellGramSymbol_mass_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ)
    (hzero : ∀ v q, q ∉ adaptedInfraredMomentumAnnulus D j → G v q = 0)
    (flavor : Fin 2) (B : ℝ)
    (hB : 0 ≤ B)
    (hMass : ∫ q, ‖G flavor q‖ ≤
      B * infraredScale D.shell j) :
    ∫ q, ‖adaptedShellGramSymbol G flavor q‖ ∂
        volume.restrict (adaptedInfraredMomentumAnnulus D j) ≤
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D.shell j := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hN : 0 < N := by dsimp [N]; positivity
  have hrestrict : ∫ q, ‖G flavor q‖ ∂μ =
      ∫ q, ‖G flavor q‖ := by
    dsimp [μ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => by
        rw [hzero flavor q hq]
        simp)
  have hnorm (q : ℝ × ℝ) :
      ‖adaptedShellGramSymbol G flavor q‖ = N *
        ‖G flavor q‖ := by
    simp [adaptedShellGramSymbol, N, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = ∫ q, N * ‖G flavor q‖ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hnorm
    _ = N * ∫ q, ‖G flavor q‖ ∂μ := by
      rw [integral_const_mul]
    _ = N * ∫ q, ‖G flavor q‖ := by
      rw [hrestrict]
    _ ≤ N * (B * infraredScale D.shell j) :=
      mul_le_mul_of_nonneg_left hMass hN.le
    _ = _ := by ring

private theorem adaptedShellPhase_sub_le (D : AdaptedInfraredCutoffData) (j : ℕ)
    (α : Fin 4) (x y : ℤ × ℤ) (q : ℝ × ℝ)
    (hq : q ∈ adaptedInfraredMomentumAnnulus D j) :
    ‖jetShellPhase α (Complex.equivRealProd.symm q) (jetShellSite x) -
      jetShellPhase α (Complex.equivRealProd.symm q) (jetShellSite y)‖ ≤
      (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) *
        ‖jetShellSite x - jetShellSite y‖ := by
  let p := Complex.equivRealProd.symm q
  let a : ℝ := jetLabelSign α * inner ℝ p (jetShellSite x)
  let b : ℝ := jetLabelSign α * inner ℝ p (jetShellSite y)
  have hsign : ‖jetLabelSign α‖ = 1 := by
    rw [Real.norm_eq_abs]
    unfold jetLabelSign
    split_ifs <;> norm_num
  have hp : ‖p‖ ≤ 2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j := by
    have h := jetShell_norm_le_adaptedMomentumInverse D p
    have hcoord : (p.re, p.im) = q := by simp [p]
    rw [hcoord] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hq.2 (norm_nonneg _)).trans_eq (by ring))
  change ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ _
  have hfactor :
      Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) *
          Complex.exp (Complex.I * (b : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  change ‖jetLabelSign α * inner ℝ p (jetShellSite x) -
    jetLabelSign α * inner ℝ p (jetShellSite y)‖ ≤ _
  rw [← mul_sub, norm_mul, hsign, one_mul, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

private theorem adaptedShellLp_sub_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b f : α → ℂ} {R : ℝ}
    (ha : MemLp (fun q => a q * f q) 2 μ) (hb : MemLp (fun q => b q * f q) 2 μ)
    (hphase : ∀ᵐ q ∂μ, ‖a q - b q‖ ≤ R) (hbunit : ∀ q, ‖b q‖ = 1) :
    ‖ha.toLp (fun q => a q * f q) - hb.toLp (fun q => b q * f q)‖ ≤
      R * ‖hb.toLp (fun q => b q * f q)‖ := by
  rw [← ha.toLp_sub hb]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(ha.sub hb).coeFn_toLp, hb.coeFn_toLp, hphase] with q hq hbq hp
  rw [hq, hbq]
  change ‖a q * f q - b q * f q‖ ≤ R * ‖b q * f q‖
  rw [← sub_mul, norm_mul, norm_mul, hbunit, one_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

/-- Moving either residual Gram vector costs at most the momentum radius
times the displacement and the original vector norm. -/
def JetKernelTreeShellControl.HasDisplacementBound
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (R : ℝ) : Prop :=
  letI := S.normedGroup
  (∀ (l : JetLeg) (x y : ℤ × ℤ),
    ‖S.left (l, x) - S.left (l, y)‖ ≤
      R * ‖jetShellSite x - jetShellSite y‖ * ‖S.left (l, y)‖) ∧
  ∀ (l : JetLeg) (x y : ℤ × ℤ),
    ‖S.right (l, x) - S.right (l, y)‖ ≤
      R * ‖jetShellSite x - jetShellSite y‖ * ‖S.right (l, y)‖

/-- The annular Gram realization also bounds each displaced residual vector.
The same vectors pair to the original shell, and the displacement costs one
annular momentum radius and one spatial moment (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGShellPairing_treeControlWithDisplacement_of_massLine
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ)
    (hGcont : ∀ w, Continuous (G w)) (hGcompact : ∀ w, HasCompactSupport (G w))
    (hzero : ∀ w q, q ∉ adaptedInfraredMomentumAnnulus D j → G w q = 0)
    (B K κ C : ℝ) (hB : 0 < B) (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hC : 0 < C)
    (hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K)
    (hmass : ∀ w, ∫ q, ‖G w q‖ ≤ B * infraredScale D.shell j)
    (line : ∀ l m : JetLeg,
      Summable (fun x : ℤ × ℤ =>
          ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight κ (infraredScale D.shell j) x) ∧
        (∑' x : ℤ × ℤ,
          ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight κ (infraredScale D.shell j) x) ≤
          C * infraredScale D.shell j ^ (l.2.order + m.2.order) /
            infraredScale D.shell j) :
    ∃ S : JetKernelTreeShellControl (sourceRGShellPairing D G) κ
        (infraredScale D.shell j) C (((2 * Real.pi) ^ 2)⁻¹ * B * K ^ 4),
      S.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) := by
  let D' := D
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let cΓ := N * B * K ^ 4
  have hN : 0 < N := by dsimp [N]; positivity
  have hcΓ : 0 < cΓ := by dsimp [cΓ]; positivity
  have hΓ : N * B * K ^ 4 ≤ cΓ := le_rfl
  let s := infraredScale D'.shell j
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D' j)
  let H := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] AdaptedInfraredMomentumL2 D' j
  have hint (flavor : Fin 2) := adaptedShellGramSymbol_integrable D' j G flavor
    (hGcont flavor) (hGcompact flavor)
  let leftVec : JetLeg × (ℤ × ℤ) → H := fun t =>
    adaptedShellJetLeftColor t.1 ⊗ₜ[ℂ]
      ((adaptedShellJetLeftDensity_memLp D' j G
        (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
        (hint (infraredLabelFlavor (jetBlackLabel (infraredLabelFlavor t.1.1))))).toLp
          (adaptedShellJetLeftDensity G
            (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2))
  let rightVec : JetLeg × (ℤ × ℤ) → H := fun t =>
    adaptedShellJetRightColor t.1 ⊗ₜ[ℂ]
      ((adaptedShellJetRightDensity_memLp D' j G
        (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
        (hint (infraredLabelFlavor (jetWhiteLabel (infraredLabelFlavor t.1.1))))).toLp
          (adaptedShellJetRightDensity G
            (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2))
  have hs : 0 < s := by dsimp [s]; simp [infraredScale, D'.shell.dStar.property]
  have hmassSymbol (flavor : Fin 2) :
      ∫ q, ‖adaptedShellGramSymbol G flavor q‖ ∂μ ≤ (N * B) * s := by
    have h := adaptedShellGramSymbol_mass_le D' j G hzero flavor B hB.le (hmass flavor)
    simpa [N, μ, s, mul_assoc] using h
  letI : NormedAddCommGroup H := inferInstance
  letI : InnerProductSpace ℂ H := inferInstance
  let S : JetKernelTreeShellControl (sourceRGShellPairing D G) κ s C cΓ := by
    refine {
      gramSpace := H
      normedGroup := inferInstance
      innerSpace := inferInstance
      left := leftVec
      right := rightVec
      kappa_nonneg := hκ
      scale_pos := hs
      line_pos := hC
      gram_pos := hcΓ
      gram := ?_
      left_bound := ?_
      right_bound := ?_
      line_summable := ?_
      line_bound := ?_ }
    · intro l m
      rw [TensorProduct.inner_tmul ℂ]
      rw [adaptedShellJetColor_inner]
      by_cases hactive : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
          infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
      · have hl := jetLabel_even_eq_black l.1.1 hactive.1
        have hm := jetLabel_odd_eq_white m.1.1 hactive.2.1
        let w := infraredLabelFlavor l.1.1
        have hfb := infraredLabelFlavor_jetBlackLabel w
        have hfw := infraredLabelFlavor_jetWhiteLabel w
        have hLpL : MemLp (fun q => adaptedShellJetLeftCoefficient
            (jetBlackLabel w, l.1.2) l.2 q *
              infraredGramLeft (adaptedShellGramSymbol G w q)) 2 μ := by
          have h := adaptedShellJetLeftDensity_memLp D' j G
            (jetBlackLabel w, l.1.2) l.2
            (hint (infraredLabelFlavor (jetBlackLabel w)))
          change MemLp (fun q => adaptedShellJetLeftCoefficient
            (jetBlackLabel w, l.1.2) l.2 q * infraredGramLeft
              (adaptedShellGramSymbol G
                (infraredLabelFlavor (jetBlackLabel w)) q)) 2 μ at h
          rw [infraredLabelFlavor_jetBlackLabel] at h
          exact h
        have hLpR : MemLp (fun q => adaptedShellJetRightCoefficient
            (jetWhiteLabel w, m.1.2) m.2 q *
              infraredGramRight (adaptedShellGramSymbol G w q)) 2 μ := by
          have h := adaptedShellJetRightDensity_memLp D' j G
            (jetWhiteLabel w, m.1.2) m.2
            (hint (infraredLabelFlavor (jetWhiteLabel w)))
          change MemLp (fun q => adaptedShellJetRightCoefficient
            (jetWhiteLabel w, m.1.2) m.2 q * infraredGramRight
              (adaptedShellGramSymbol G
                (infraredLabelFlavor (jetWhiteLabel w)) q)) 2 μ at h
          rw [infraredLabelFlavor_jetWhiteLabel] at h
          exact h
        have hpair := adaptedShellJetLpPairing_eq_multiplierJets D' j G hzero w
          l.1.2 m.1.2 l.2 m.2 hLpL hLpR
        have hsource : (sourceRGShellPairing D'
            G).value
            (l.1, l.2) (m.1, m.2) =
            jetShellMultiplierJets (fun v => jetShellInverseDensity 1
              (fun q => G v q))
              l.1.2 m.1.2 w (l.2 - m.2) := by
          change jetKernelOneStepShellPairing
            (jetShellMultiplierJets (fun v => jetShellInverseDensity 1
              (fun q => G v q)))
            (l.1, l.2) (m.1, m.2) = _
          rw [jetKernelOneStepShellPairing, if_pos hactive]

        simp only [if_pos hactive, one_mul]
        rw [hsource, ← hpair]
        have hLeftMem := adaptedShellJetLeftDensity_memLp D' j G
          (jetBlackLabel w, l.1.2) l.2
          (hint (infraredLabelFlavor (jetBlackLabel w)))
        have hRightMem := adaptedShellJetRightDensity_memLp D' j G
          (jetWhiteLabel w, m.1.2) m.2
          (hint (infraredLabelFlavor (jetWhiteLabel w)))
        have hLeftTo : hLpL.toLp _ = hLeftMem.toLp _ := by
          apply MemLp.toLp_congr hLpL hLeftMem
          filter_upwards [] with q
          simp [adaptedShellJetLeftDensity, infraredLabelFlavor_jetBlackLabel]
        have hRightTo : hLpR.toLp _ = hRightMem.toLp _ := by
          apply MemLp.toLp_congr hLpR hRightMem
          filter_upwards [] with q
          simp [adaptedShellJetRightDensity, infraredLabelFlavor_jetWhiteLabel]
        rw [hLeftTo, hRightTo]
        rw [← hactive.2.2]
      · change jetKernelOneStepShellPairing
          (jetShellMultiplierJets (fun v => jetShellInverseDensity 1
            (fun q => G v q))) l m = _
        simp [jetKernelOneStepShellPairing, adaptedShellJetColor_inner,
          hactive, TensorProduct.inner_tmul]
    · intro t
      dsimp [leftVec]
      rw [TensorProduct.norm_tmul]
      have hmassCanonical :
          ∫ q, ‖adaptedShellGramSymbol G
              (infraredLabelFlavor (jetBlackLabel (infraredLabelFlavor t.1.1))) q‖ ∂μ ≤
            (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D'.shell j := by
        simpa [μ, s, infraredLabelFlavor_jetBlackLabel, mul_assoc] using
          hmassSymbol (infraredLabelFlavor t.1.1)
      have hcolor : ‖adaptedShellJetLeftColor t.1‖ ≤ 1 := by
        by_cases h : t.1.1.val % 2 = 0 <;>
          simp [adaptedShellJetLeftColor, h, PiLp.norm_single]
      have hnorm := adaptedShellJetLp_norm_le D' j G
        (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2 (hint _) B K cΓ hB hK hcΓ
        (by simpa [D'] using hKinv) (by simpa [N, cΓ] using hΓ)
        hmassCanonical
        (adaptedShellJetLeftDensity_memLp D' j G
          (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
          (hint (infraredLabelFlavor (jetBlackLabel (infraredLabelFlavor t.1.1)))))
      calc
        _ ≤ 1 * (Real.sqrt (cΓ * s) * s ^ t.1.2.order) :=
          mul_le_mul hcolor hnorm (norm_nonneg _) (by positivity)
        _ = Real.sqrt (cΓ * s) * s ^ t.1.2.order := by ring
    · intro t
      dsimp [rightVec]
      rw [TensorProduct.norm_tmul]
      have hmassCanonical :
          ∫ q, ‖adaptedShellGramSymbol G
              (infraredLabelFlavor (jetWhiteLabel (infraredLabelFlavor t.1.1))) q‖ ∂μ ≤
            (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D'.shell j := by
        simpa [μ, s, infraredLabelFlavor_jetWhiteLabel, mul_assoc] using
          hmassSymbol (infraredLabelFlavor t.1.1)
      have hcolor : ‖adaptedShellJetRightColor t.1‖ ≤ 1 := by
        by_cases h : t.1.1.val % 2 = 1 <;>
          simp [adaptedShellJetRightColor, h, PiLp.norm_single]
      have hnorm := adaptedShellJetRightLp_norm_le D' j G
        (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2 (hint _) B K cΓ hB hK hcΓ
        (by simpa [D'] using hKinv) (by simpa [N, cΓ] using hΓ)
        hmassCanonical
        (adaptedShellJetRightDensity_memLp D' j G
          (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
          (hint (infraredLabelFlavor (jetWhiteLabel (infraredLabelFlavor t.1.1)))))
      calc
        _ ≤ 1 * (Real.sqrt (cΓ * s) * s ^ t.1.2.order) :=
          mul_le_mul hcolor hnorm (norm_nonneg _) (by positivity)
        _ = Real.sqrt (cΓ * s) * s ^ t.1.2.order := by ring
    · intro l m
      have h := (line l m).1
      simpa [s] using h
    · intro l m
      have h := (line l m).2
      simpa [s] using h

  refine ⟨S, ?_⟩
  refine And.intro ?_ ?_
  · intro l x y
    change ‖leftVec (l, x) - leftVec (l, y)‖ ≤
      (2 * ‖jetAdaptedMomentumInverse D‖ * s) * ‖jetShellSite x - jetShellSite y‖ *
        ‖leftVec (l, y)‖
    dsimp [leftVec]
    rw [← TensorProduct.tmul_sub, TensorProduct.norm_tmul, TensorProduct.norm_tmul]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let b : JetLeg := (jetBlackLabel (infraredLabelFlavor l.1), l.2)
    let phase (v : ℤ × ℤ) (q : ℝ × ℝ) :=
      conj (jetShellPhase b.1 (Complex.equivRealProd.symm q) (jetShellSite v))
    let f (q : ℝ × ℝ) := conj (jetLegMultiplier b.1 b.2 q) *
      infraredGramLeft (adaptedShellGramSymbol G (infraredLabelFlavor b.1) q)
    have hDensity (v : ℤ × ℤ) :
        (fun q => phase v q * f q) = adaptedShellJetLeftDensity G b v := by
      funext q
      simp [phase, f, adaptedShellJetLeftDensity, adaptedShellJetLeftCoefficient, mul_assoc]
    have hLp (v : ℤ × ℤ) : MemLp (fun q => phase v q * f q) 2 μ := by
      rw [hDensity]
      exact adaptedShellJetLeftDensity_memLp D' j G b v (hint _)
    have hTo (v : ℤ × ℤ) : (hLp v).toLp _ =
        (adaptedShellJetLeftDensity_memLp D' j G b v (hint _)).toLp _ :=
      MemLp.toLp_congr (hLp v) _ (Filter.EventuallyEq.of_eq (hDensity v))
    rw [← hTo x, ← hTo y]
    apply adaptedShellLp_sub_le (hLp x) (hLp y)
    · filter_upwards [ae_restrict_mem (adaptedInfraredMomentumAnnulus_measurableSet D j)]
        with q hq
      simp only [phase, ← map_sub, Complex.norm_conj]
      exact adaptedShellPhase_sub_le D j b.1 x y q hq
    · intro q
      simp only [phase, Complex.norm_conj]
      exact jetShellPhase_norm b y q
  · intro l x y
    change ‖rightVec (l, x) - rightVec (l, y)‖ ≤
      (2 * ‖jetAdaptedMomentumInverse D‖ * s) * ‖jetShellSite x - jetShellSite y‖ *
        ‖rightVec (l, y)‖
    dsimp [rightVec]
    rw [← TensorProduct.tmul_sub, TensorProduct.norm_tmul, TensorProduct.norm_tmul]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let b : JetLeg := (jetWhiteLabel (infraredLabelFlavor l.1), l.2)
    let phase (v : ℤ × ℤ) (q : ℝ × ℝ) :=
      jetShellPhase b.1 (Complex.equivRealProd.symm q) (jetShellSite v)
    let f (q : ℝ × ℝ) := jetLegMultiplier b.1 b.2 q *
      infraredGramRight (adaptedShellGramSymbol G (infraredLabelFlavor b.1) q)
    have hDensity (v : ℤ × ℤ) :
        (fun q => phase v q * f q) = adaptedShellJetRightDensity G b v := by
      funext q
      simp [phase, f, adaptedShellJetRightDensity, adaptedShellJetRightCoefficient, mul_assoc]
    have hLp (v : ℤ × ℤ) : MemLp (fun q => phase v q * f q) 2 μ := by
      rw [hDensity]
      exact adaptedShellJetRightDensity_memLp D' j G b v (hint _)
    have hTo (v : ℤ × ℤ) : (hLp v).toLp _ =
        (adaptedShellJetRightDensity_memLp D' j G b v (hint _)).toLp _ :=
      MemLp.toLp_congr (hLp v) _ (Filter.EventuallyEq.of_eq (hDensity v))
    rw [← hTo x, ← hTo y]
    apply adaptedShellLp_sub_le (hLp x) (hLp y)
    · filter_upwards [ae_restrict_mem (adaptedInfraredMomentumAnnulus_measurableSet D j)]
        with q hq
      exact adaptedShellPhase_sub_le D j b.1 x y q hq
    · exact jetShellPhase_norm b y

/-- A shell multiplier supported in the adapted annulus, with annular mass
`≤ B s` and weighted line bounds `≤ C s^(orders)/s`, has the primitive
tree-shell control: the Gram vectors are the jet-modulated annular factors
of the multiplier, so the Gram constant depends only on `B` and on the
adapted chart through `K` (Lemma 5.18 [`lem:infrared-covariance`], the Gram half of
`lem:infrared-covariance`). -/
theorem sourceRGShellPairing_treeControl_of_massLine
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ)
    (hGcont : ∀ w, Continuous (G w)) (hGcompact : ∀ w, HasCompactSupport (G w))
    (hzero : ∀ w q, q ∉ adaptedInfraredMomentumAnnulus D j → G w q = 0)
    (B K κ C : ℝ) (hB : 0 < B) (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hC : 0 < C)
    (hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K)
    (hmass : ∀ w, ∫ q, ‖G w q‖ ≤ B * infraredScale D.shell j)
    (line : ∀ l m : JetLeg,
      Summable (fun x : ℤ × ℤ =>
          ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight κ (infraredScale D.shell j) x) ∧
        (∑' x : ℤ × ℤ,
          ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight κ (infraredScale D.shell j) x) ≤
          C * infraredScale D.shell j ^ (l.2.order + m.2.order) /
            infraredScale D.shell j) :
    Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D G) κ
      (infraredScale D.shell j) C (((2 * Real.pi) ^ 2)⁻¹ * B * K ^ 4)) := by
  obtain ⟨S, _, _⟩ := sourceRGShellPairing_treeControlWithDisplacement_of_massLine
    D j G hGcont hGcompact hzero B K κ C hB hK hκ hC hKinv hmass line
  exact ⟨S⟩

end TiltedIsing.Impl.RG

end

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
import Mathlib.Tactic

/-!
# Dressed shell Gram and spatial estimates for the adapter

The adapted family supplies a uniform annular Gram mass and the spatial
Fourier estimates. These are assembled here into primitive tree-shell data.
Sources: Lemma 5.18 [`lem:infrared-covariance`]; §5.4.2 [`sec:critical-flow`]; Lemma 5.26 [`lem:dressed-dispersion-family`].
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
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * adaptedInfraredShellMultiplier D j flavor q

private noncomputable def adaptedShellJetLeftCoefficient
    (l : JetLeg) (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  conj (jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x)) *
    conj (jetLegMultiplier l.1 l.2 q)

private noncomputable def adaptedShellJetRightCoefficient
    (l : JetLeg) (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite x) *
    jetLegMultiplier l.1 l.2 q

private noncomputable def adaptedShellJetLeftDensity
    (D : AdaptedInfraredCutoffData) (j : ℕ) (l : JetLeg) (x : ℤ × ℤ)
    (q : ℝ × ℝ) : ℂ :=
  adaptedShellJetLeftCoefficient l x q *
    infraredGramLeft (adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q)

private noncomputable def adaptedShellJetRightDensity
    (D : AdaptedInfraredCutoffData) (j : ℕ) (l : JetLeg) (x : ℤ × ℤ)
    (q : ℝ × ℝ) : ℂ :=
  adaptedShellJetRightCoefficient l x q *
    infraredGramRight (adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q)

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
    (D : AdaptedInfraredCutoffData) (j : ℕ) (l : JetLeg) (x : ℤ × ℤ)
    (hm : Integrable (adaptedShellGramSymbol D j (infraredLabelFlavor l.1))
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    MemLp (adaptedShellJetLeftDensity D j l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)) := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hbase : MemLp (fun q => infraredGramLeft
      (adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q)) 2 μ :=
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
    infraredGramLeft (adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q)) 2 μ
  exact hcoeff.mul hbase

private theorem adaptedShellJetRightDensity_memLp
    (D : AdaptedInfraredCutoffData) (j : ℕ) (l : JetLeg) (x : ℤ × ℤ)
    (hm : Integrable (adaptedShellGramSymbol D j (infraredLabelFlavor l.1))
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    MemLp (adaptedShellJetRightDensity D j l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)) := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hbase : MemLp (fun q => infraredGramRight
      (adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q)) 2 μ :=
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
    infraredGramRight (adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q)) 2 μ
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
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2)
    (m m' : JetMultiIndex) (x y : ℤ × ℤ)
    (hLpL : MemLp (fun q => adaptedShellJetLeftCoefficient (jetBlackLabel w, m) x q *
      infraredGramLeft (adaptedShellGramSymbol D j w q)) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)))
    (hLpR : MemLp (fun q => adaptedShellJetRightCoefficient (jetWhiteLabel w, m') y q *
      infraredGramRight (adaptedShellGramSymbol D j w q)) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    ⟪hLpL.toLp (fun q => adaptedShellJetLeftCoefficient (jetBlackLabel w, m) x q *
        infraredGramLeft (adaptedShellGramSymbol D j w q)),
      hLpR.toLp (fun q => adaptedShellJetRightCoefficient (jetWhiteLabel w, m') y q *
        infraredGramRight (adaptedShellGramSymbol D j w q))⟫_ℂ =
      jetShellMultiplierJets
        (fun v => jetShellInverseDensity 1
          (fun q => adaptedInfraredShellMultiplier D j v q)) m m' w (x - y) := by
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  let l : JetLeg := (jetBlackLabel w, m)
  let r : JetLeg := (jetWhiteLabel w, m')
  let ml : ℝ × ℝ → ℂ := adaptedShellGramSymbol D j w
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
    have hz := adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus D j w q hq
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
                (adaptedInfraredShellMultiplier D j w)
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
            adaptedInfraredShellMultiplier D j w q := by
          simp [f, ml, adaptedShellGramSymbol]
          ring
        _ = jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q)
            (jetShellSite (x - y)) *
          (jetLegMultiplier (jetBlackLabel w) m q *
            (jetLegMultiplier (jetWhiteLabel w) m' q *
              (((2 * Real.pi : ℝ) ^ 2)⁻¹ : ℂ) *
                adaptedInfraredShellMultiplier D j w q)) := by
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
          (fun q => adaptedInfraredShellMultiplier D j v q)) m m' w (x - y) := by
      unfold jetShellMultiplierJets
      rw [← Complex.volume_preserving_equiv_real_prod.integral_comp'
        (fun q : ℝ × ℝ =>
          jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q)
            (jetShellSite (x - y)) *
            (jetLegMultiplier (jetBlackLabel w) m q *
              (jetLegMultiplier (jetWhiteLabel w) m' q *
                jetShellInverseDensity 1 (adaptedInfraredShellMultiplier D j w)
                  (Complex.equivRealProd.symm q))))]
      apply integral_congr_ae
      filter_upwards [] with q
      simp only [Complex.measurableEquivRealProd_apply]
      have hq : Complex.equivRealProd.symm (q.re, q.im) = q := by
        apply Complex.ext <;> simp [Complex.equivRealProd_symm_apply]
      rw [hq]
      simp only [jetShellInverseDensity, one_mul]
      ring

/-- Uniform annular mass for the dressed family's adapted shell multipliers.
This is the L¹ input to the explicit annular Gram factorization used for
jet-modulated source vectors. -/
private theorem DressedDispersionSourceFamilySmall.adaptedShellMultiplier_uniform_mass
    (F : DressedDispersionSourceFamilySmall) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor,
      ∫ q, ‖adaptedInfraredShellMultiplier (F.adaptedShellData y) j flavor q‖ ≤
        B * infraredScale (F.adaptedShellData y).shell j := by
  obtain ⟨A, _, hA, _, hjet⟩ := F.adaptedRescaledShellMultiplier_uniform_jets
  let R := F.adaptedMultiplierSupportRadius
  let K := Metric.closedBall (0 : ℝ × ℝ) R
  let B₀ := A * ((volume K).toReal + 1)
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hmass : ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor,
      ∫ q, ‖adaptedRescaledShellMultiplier (F.adaptedShellData y) j flavor q‖ ≤ B₀ := by
    intro y j flavor
    let D := F.adaptedShellData y
    have hsm : ContDiff ℝ ∞ (adaptedRescaledShellMultiplier D j flavor) :=
      adaptedRescaledShellMultiplier_contDiff D j flavor
    have hsup : Function.support (adaptedRescaledShellMultiplier D j flavor) ⊆ K := by
      simpa [K, R] using F.adaptedRescaledShellMultiplier_common_support y j flavor
    have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
      (isCompact_closedBall (0 : ℝ × ℝ) R) hsup A (le_of_lt hA) (fun q => by
        simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
          shellPartialYIterate] using hjet y j flavor q 0 0)
    change (∫ q, ‖adaptedRescaledShellMultiplier D j flavor q‖) ≤
      A * (volume K).toReal at hbound
    dsimp [B₀]
    calc
      _ ≤ A * (volume K).toReal := hbound
      _ ≤ A * ((volume K).toReal + 1) := by
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by norm_num)) hA.le
  let B := B₀
  refine ⟨B, hB₀, ?_⟩
  intro y j flavor
  let D := F.adaptedShellData y
  have hs : 0 < infraredScale D.shell j := by
    simp [infraredScale, D.shell.dStar.property]
  rw [adaptedInfraredShellMultiplier_integral_norm_rescale]
  calc
    _ ≤ infraredScale D.shell j * B₀ :=
      mul_le_mul_of_nonneg_left (hmass y j flavor) hs.le
    _ = B * infraredScale D.shell j := by dsimp [B]; ring

/-- The normalized Fourier symbol is integrable on its adapted annulus. -/
private theorem adaptedShellGramSymbol_integrable
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    Integrable (adaptedShellGramSymbol D j flavor)
      (volume.restrict (adaptedInfraredMomentumAnnulus D j)) := by
  have hcont : ContDiff ℝ ∞ (adaptedShellGramSymbol D j flavor) := by
    unfold adaptedShellGramSymbol
    exact contDiff_const.mul (adaptedInfraredShellMultiplier_contDiff D j flavor)
  have hcompact : HasCompactSupport (adaptedShellGramSymbol D j flavor) := by
    unfold adaptedShellGramSymbol
    exact (adaptedInfraredShellMultiplier_hasCompactSupport D j flavor).mul_left
  exact hcont.continuous.integrable_of_hasCompactSupport hcompact |>.restrict

/-- Jet-modulated annular Gram vectors have the scale-correct norm. -/
private theorem adaptedShellJetLp_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (l : JetLeg) (x : ℤ × ℤ)
    (B K cΓ : ℝ) (hB : 0 < B) (hK : 1 ≤ K) (hcΓ : 0 < cΓ)
    (hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K)
    (hΓ : ((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B * K ^ 4 ≤ cΓ)
    (hmass : ∫ q, ‖adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q‖ ∂
        volume.restrict (adaptedInfraredMomentumAnnulus D j) ≤
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D.shell j)
    (hleft : MemLp (adaptedShellJetLeftDensity D j l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    ‖hleft.toLp (adaptedShellJetLeftDensity D j l x)‖ ≤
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
    (adaptedShellGramSymbol_integrable D j (infraredLabelFlavor l.1)) hleft hcoef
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
  have hnormsq' : ‖hleft.toLp (adaptedShellJetLeftDensity D j l x)‖ ^ 2 ≤
      cΓ * s * s ^ (2 * n) := by
    calc
      _ ≤ a ^ (2 * n) *
          ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) := by
        have hpowEq : (a ^ n) ^ 2 = a ^ (2 * n) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hpowEq] at hnormsq
        change ‖hleft.toLp (adaptedShellJetLeftDensity D j l x)‖ ^ 2 ≤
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
    (D : AdaptedInfraredCutoffData) (j : ℕ) (l : JetLeg) (x : ℤ × ℤ)
    (B K cΓ : ℝ) (hB : 0 < B) (hK : 1 ≤ K) (hcΓ : 0 < cΓ)
    (hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K)
    (hΓ : ((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B * K ^ 4 ≤ cΓ)
    (hmass : ∫ q, ‖adaptedShellGramSymbol D j (infraredLabelFlavor l.1) q‖ ∂
        volume.restrict (adaptedInfraredMomentumAnnulus D j) ≤
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D.shell j)
    (hright : MemLp (adaptedShellJetRightDensity D j l x) 2
      (volume.restrict (adaptedInfraredMomentumAnnulus D j))) :
    ‖hright.toLp (adaptedShellJetRightDensity D j l x)‖ ≤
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
    (adaptedShellGramSymbol_integrable D j (infraredLabelFlavor l.1)) hright hcoef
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
  have hnormsq' : ‖hright.toLp (adaptedShellJetRightDensity D j l x)‖ ^ 2 ≤
      cΓ * s * s ^ (2 * n) := by
    calc
      _ ≤ a ^ (2 * n) * ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * s) := by
        have hpowEq : (a ^ n) ^ 2 = a ^ (2 * n) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hpowEq] at hnormsq
        change ‖hright.toLp (adaptedShellJetRightDensity D j l x)‖ ^ 2 ≤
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
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (B : ℝ)
    (hB : 0 ≤ B)
    (hMass : ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ ≤
      B * infraredScale D.shell j) :
    ∫ q, ‖adaptedShellGramSymbol D j flavor q‖ ∂
        volume.restrict (adaptedInfraredMomentumAnnulus D j) ≤
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D.shell j := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hN : 0 < N := by dsimp [N]; positivity
  have hrestrict : ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ ∂μ =
      ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ := by
    dsimp [μ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => by
        rw [adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq]
        simp)
  have hnorm (q : ℝ × ℝ) :
      ‖adaptedShellGramSymbol D j flavor q‖ = N *
        ‖adaptedInfraredShellMultiplier D j flavor q‖ := by
    simp [adaptedShellGramSymbol, N, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = ∫ q, N * ‖adaptedInfraredShellMultiplier D j flavor q‖ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hnorm
    _ = N * ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ ∂μ := by
      rw [integral_const_mul]
    _ = N * ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q‖ := by
      rw [hrestrict]
    _ ≤ N * (B * infraredScale D.shell j) :=
      mul_le_mul_of_nonneg_left hMass hN.le
    _ = _ := by ring

/-- The orderwise estimates from `lem:infrared-covariance` have common
constants through the four derivatives that occur in a two-leg quadratic
jet.  This is the finite uniformization needed when the two leg orders vary.
Source: Lemma 5.18 [`lem:infrared-covariance`]; Lemma 5.26 [`lem:dressed-dispersion-family`]. -/
theorem DressedDispersionSourceFamilySmall.adaptedCovariance_spatial_through_four
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ m, m ≤ 4 → DressedFamilyAdaptedCovarianceSpatialEstimates F m C c := by
  classical
  choose C₀ c₀ hC₀ hc₀ hest using
    fun i : Fin 5 => F.adaptedCovariance_uniform_spatial_order i.val
  let C := 1 + ∑ i : Fin 5, C₀ i
  let c := Finset.univ.inf' Finset.univ_nonempty c₀
  have hC : 0 < C := by
    dsimp [C]
    have hsum := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => (hC₀ i).le)
    linarith
  have hc : 0 < c := by
    dsimp [c]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hc₀ i
  have hci (i : Fin 5) : c ≤ c₀ i :=
    Finset.inf'_le c₀ (Finset.mem_univ i)
  have hCi (i : Fin 5) : C₀ i ≤ C := by
    have h := Finset.single_le_sum (f := C₀)
      (fun k _ => (hC₀ k).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  refine ⟨C, c, hC, hc, ?_⟩
  intro m hm
  let i : Fin 5 := ⟨m, by omega⟩
  have hraw := hest i
  have hci' : c ≤ c₀ i := hci i
  have hCi' : C₀ i ≤ C := hCi i
  intro a b hab y j flavor
  have hs : 0 < infraredScale (F.adaptedShellData y).shell j := by
    simp [infraredScale, (F.adaptedShellData y).shell.dStar.property]
  obtain ⟨hpoint, hsum, hL1⟩ :=
    hraw a b (by simpa [i] using hab) y j flavor
  let s := infraredScale (F.adaptedShellData y).shell j
  let g := fun x : ℤ × ℤ => shellMultiPartial
    (adaptedInfraredShellCovarianceInterpolation
      (F.adaptedShellData y) j flavor) (a, b) (x.1, x.2)
  have hpoint' (x : ℝ × ℝ) :
      ‖shellMultiPartial
          (adaptedInfraredShellCovarianceInterpolation
            (F.adaptedShellData y) j flavor) (a, b) x‖ ≤
        C * s ^ (1 + m) * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    have h := hpoint x
    have hrate : Real.exp (-c₀ i * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
      apply Real.exp_le_exp.mpr
      have hroot := Real.sqrt_nonneg (s * momentumNorm x)
      have hd : 0 ≤ c₀ i - c := sub_nonneg.mpr hci'
      nlinarith
    calc
      _ ≤ C₀ i * s ^ (1 + m) *
          Real.exp (-c₀ i * Real.sqrt (s * momentumNorm x)) := h
      _ ≤ C₀ i * s ^ (1 + m) *
          Real.exp (-c * Real.sqrt (s * momentumNorm x)) :=
        mul_le_mul_of_nonneg_left hrate
          (mul_nonneg (hC₀ i).le (pow_nonneg hs.le _))
      _ ≤ C * s ^ (1 + m) *
          Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCi' (pow_nonneg hs.le _))
          (Real.exp_nonneg _)
  have hterm (x : ℤ × ℤ) :
      Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ ≤
        Real.exp ((c₀ i / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ := by
    have hrate : Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) ≤
        Real.exp ((c₀ i / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
      apply Real.exp_le_exp.mpr
      have hroot := Real.sqrt_nonneg (s * momentumNorm (x.1, x.2))
      nlinarith [hci']
    exact mul_le_mul_of_nonneg_right hrate (norm_nonneg _)
  have hsum' : Summable (fun x : ℤ × ℤ =>
      Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖) :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hterm
  have hL1' : infraredWeightedL1 s c g ≤
      C * s ^ m / s := by
    calc
      infraredWeightedL1 s c g ≤ infraredWeightedL1 s (c₀ i) g := by
        unfold infraredWeightedL1
        exact hsum'.tsum_le_tsum hterm hsum
      _ ≤ C₀ i * s ^ m / s := hL1
      _ ≤ C * s ^ m / s := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hs)
        exact mul_le_mul_of_nonneg_right hCi' (pow_nonneg hs.le _)
  refine ⟨?_, ?_⟩
  · intro x
    simpa [g, s] using hpoint' x
  · simpa [g, s] using ⟨hsum', hL1'⟩

/-- The dressed-family spatial estimate gives the weighted line summability
and line norm bound for every two-leg source pairing. The multiplier
identity is used at the level of the whole derivative, so the shell
index is unchanged. Source: Lemma 5.18 [`lem:infrared-covariance`]; §5.4.2 [`sec:critical-flow`]; Lemma 5.26 [`lem:dressed-dispersion-family`]. -/
theorem dressedSourceRGShellPairing_lineControl
    (D : AdaptedInfraredCutoffData) (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ)
    (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hspatial : ∀ m, m ≤ 4 →
      DressedFamilyAdaptedCovarianceSpatialEstimates F m C c) :
    ∀ l m : JetLeg,
      let s := infraredScale (F.adaptedShellData y).shell j
      (Summable (fun x : ℤ × ℤ =>
          ‖(sourceRGShellPairing D
            (fun w => adaptedInfraredShellMultiplier
              (F.adaptedShellData y) j w)).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (c / 2) s x) ∧
        (∑' x : ℤ × ℤ,
          ‖(sourceRGShellPairing D
            (fun w => adaptedInfraredShellMultiplier
              (F.adaptedShellData y) j w)).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (c / 2) s x) ≤
          C * s ^ (l.2.order + m.2.order) / s) := by
  intro l m s
  let D' := F.adaptedShellData y
  let a := l.2.val 0 + m.2.val 0
  let b := l.2.val 1 + m.2.val 1
  let n := l.2.order + m.2.order
  have hs : 0 < s := by
    dsimp [s]
    exact div_pos D'.shell.dStar.property (by positivity)
  have hl : l.2.order ≤ 2 := l.2.property
  have hm : m.2.order ≤ 2 := m.2.property
  have hn : n ≤ 4 := by dsimp [n]; omega
  have hab : a + b = n := by
    simp [a, b, n, JetMultiIndex.order, Fin.sum_univ_two]
    omega
  have hpair (x : ℤ × ℤ)
      (hactive : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1 = infraredLabelFlavor m.1) :
      (sourceRGShellPairing D
        (fun w => adaptedInfraredShellMultiplier D' j w)).value
          (l, x) (m, 0) =
        (-1 : ℂ) ^ m.2.order *
          shellMultiPartial
            (adaptedInfraredShellCovarianceInterpolation D' j
              (infraredLabelFlavor l.1)) (a, b) (x.1, x.2) := by
    have hfd : ContDiff ℝ ∞ (adaptedInfraredShellMultiplier D' j
        (infraredLabelFlavor l.1)) :=
      adaptedInfraredShellMultiplier_contDiff D' j (infraredLabelFlavor l.1)
    have hfc : HasCompactSupport (adaptedInfraredShellMultiplier D' j
        (infraredLabelFlavor l.1)) :=
      adaptedInfraredShellMultiplier_hasCompactSupport D' j (infraredLabelFlavor l.1)
    change jetKernelOneStepShellPairing
        (jetShellMultiplierJets
          (fun w : Fin 2 => jetShellInverseDensity 1
            (fun q : ℝ × ℝ => adaptedInfraredShellMultiplier D' j w q)))
        ((l.1, l.2), x) ((m.1, m.2), 0) = _
    simp only [jetKernelOneStepShellPairing, hactive.1, hactive.2.1,
      hactive.2.2, and_self, if_true]
    simp only [sub_zero]
    rw [← hactive.2.2]
    rw [jetShellMultiplierJets_eq_multiPartial
      (fun (v : Fin 2) (q : ℝ × ℝ) => adaptedInfraredShellMultiplier D' j v q) 1
      (infraredLabelFlavor l.1) hfd hfc l.2 m.2 x]
    simp only [one_mul, rgIntegerDisplacement]
    rfl
  by_cases hactive : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · have hsp := hspatial n hn a b hab y j (infraredLabelFlavor l.1)
    obtain ⟨_, ⟨hsum, hL1⟩⟩ := hsp
    let g := fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellCovarianceInterpolation D' j
        (infraredLabelFlavor l.1)) (a, b) (x.1, x.2)
    have hvalue (x : ℤ × ℤ) :
        ‖(sourceRGShellPairing D
          (fun w => adaptedInfraredShellMultiplier D' j w)).value
            (l, x) (m, 0)‖ = ‖g x‖ := by
      rw [hpair x hactive]
      simp [g]
    have hweight (x : ℤ × ℤ) :
        jetKernelOneStepLineWeight (c / 2) s x ≤
          Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
      unfold jetKernelOneStepLineWeight
      apply Real.exp_le_exp.mpr
      have hdist : ‖rgIntegerDisplacement x‖ ≤ momentumNorm (x.1, x.2) := by
        simpa [rgIntegerDisplacement] using momentumProductNorm_le (x.1, x.2)
      have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist hs.le)
      exact mul_le_mul_of_nonneg_left hroot
        (div_nonneg (le_of_lt hc) (by norm_num))
    have hterm (x : ℤ × ℤ) :
        ‖(sourceRGShellPairing D
          (fun w => adaptedInfraredShellMultiplier D' j w)).value
            (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (c / 2) s x ≤
          Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ := by
      rw [hvalue x]
      calc
        ‖g x‖ * jetKernelOneStepLineWeight (c / 2) s x =
            jetKernelOneStepLineWeight (c / 2) s x * ‖g x‖ := by ring
        _ ≤ Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right (hweight x) (norm_nonneg _)
    have hline : Summable (fun x : ℤ × ℤ =>
        ‖(sourceRGShellPairing D
          (fun w => adaptedInfraredShellMultiplier D' j w)).value
            (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (c / 2) s x) :=
      hsum.of_nonneg_of_le
        (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hterm
    refine ⟨hline, ?_⟩
    calc
      _ ≤ ∑' x : ℤ × ℤ,
          Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ :=
        hline.tsum_le_tsum hterm hsum
      _ = infraredWeightedL1 s c g := by rfl
      _ ≤ C * s ^ n / s := hL1
  · constructor
    · simpa [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, hactive] using
          (summable_zero : Summable (fun _ : ℤ × ℤ => (0 : ℝ)))
    · simp only [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, if_neg hactive, norm_zero, zero_mul, tsum_zero]
      exact div_nonneg (mul_nonneg hC (pow_nonneg hs.le _)) hs.le

/-- The family Gram mass and the order-four spatial estimate produce a
primitive tree-shell control with constants uniform over the full dressed
parameter ball. -/
theorem dressedSourceRGShellPairing_treeControl
    (F : DressedDispersionSourceFamilySmall)
    :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j : ℕ,
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (F.adaptedShellData y) (fun w =>
            adaptedInfraredShellMultiplier (F.adaptedShellData y) j w))
          κ (infraredScale (F.adaptedShellData y).shell j) c₁ cΓ) := by
  obtain ⟨B, hB, hmass⟩ := F.adaptedShellMultiplier_uniform_mass
  obtain ⟨C, c, hC, hc, hspatial⟩ :=
    DressedDispersionSourceFamilySmall.adaptedCovariance_spatial_through_four F
  let K := 8 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ + 1
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let cΓ := N * B * K ^ 4
  have hlin : 0 < dressedSourceAdaptedLinearLowerConstant F :=
    dressedSourceAdaptedLinearLowerConstant_pos F
  have hK : 1 ≤ K := by
    dsimp [K]
    have hinvpos : 0 < (dressedSourceAdaptedLinearLowerConstant F)⁻¹ :=
      inv_pos.mpr hlin
    linarith
  have hN : 0 < N := by dsimp [N]; positivity
  have hcΓ : 0 < cΓ := by dsimp [cΓ]; positivity
  have hΓ : N * B * K ^ 4 ≤ cΓ := le_rfl
  refine ⟨c / 2, C, cΓ, div_pos hc (by norm_num), hC, hcΓ, ?_⟩
  intro y j
  let D' := F.adaptedShellData y
  have hKinv : 2 * ‖jetAdaptedMomentumInverse D'‖ + 1 ≤ K := by
    have hnorm := jetAdaptedMomentumInverse_norm_le D'
    have hinv := dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F y
    have hA : D'.A = dressedSourceAdaptedCoordinateEquiv F y := by rfl
    dsimp [K]
    rw [hA] at hnorm
    nlinarith [hnorm, hinv]
  let s := infraredScale D'.shell j
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D' j)
  let H := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] AdaptedInfraredMomentumL2 D' j
  let leftVec : JetLeg × (ℤ × ℤ) → H := fun t =>
    adaptedShellJetLeftColor t.1 ⊗ₜ[ℂ]
      ((adaptedShellJetLeftDensity_memLp D' j
        (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
        (adaptedShellGramSymbol_integrable D' j
          (infraredLabelFlavor (jetBlackLabel (infraredLabelFlavor t.1.1))))).toLp
          (adaptedShellJetLeftDensity D' j
            (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2))
  let rightVec : JetLeg × (ℤ × ℤ) → H := fun t =>
    adaptedShellJetRightColor t.1 ⊗ₜ[ℂ]
      ((adaptedShellJetRightDensity_memLp D' j
        (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
        (adaptedShellGramSymbol_integrable D' j
          (infraredLabelFlavor (jetWhiteLabel (infraredLabelFlavor t.1.1))))).toLp
          (adaptedShellJetRightDensity D' j
            (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2))
  let line := dressedSourceRGShellPairing_lineControl D' F y j C c hC.le hc hspatial
  have hs : 0 < s := by dsimp [s]; simp [infraredScale, D'.shell.dStar.property]
  have hmassSymbol (flavor : Fin 2) :
      ∫ q, ‖adaptedShellGramSymbol D' j flavor q‖ ∂μ ≤ (N * B) * s := by
    have h := adaptedShellGramSymbol_mass_le D' j flavor B hB.le (hmass y j flavor)
    simpa [N, μ, s, mul_assoc] using h
  letI : NormedAddCommGroup H := inferInstance
  letI : InnerProductSpace ℂ H := inferInstance
  refine ⟨?_⟩
  refine {
    gramSpace := H
    normedGroup := inferInstance
    innerSpace := inferInstance
    left := leftVec
    right := rightVec
    kappa_nonneg := (div_pos hc (by norm_num)).le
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
            infraredGramLeft (adaptedShellGramSymbol D' j w q)) 2 μ := by
        have h := adaptedShellJetLeftDensity_memLp D' j
          (jetBlackLabel w, l.1.2) l.2
          (adaptedShellGramSymbol_integrable D' j
            (infraredLabelFlavor (jetBlackLabel w)))
        change MemLp (fun q => adaptedShellJetLeftCoefficient
          (jetBlackLabel w, l.1.2) l.2 q * infraredGramLeft
            (adaptedShellGramSymbol D' j
              (infraredLabelFlavor (jetBlackLabel w)) q)) 2 μ at h
        rw [infraredLabelFlavor_jetBlackLabel] at h
        exact h
      have hLpR : MemLp (fun q => adaptedShellJetRightCoefficient
          (jetWhiteLabel w, m.1.2) m.2 q *
            infraredGramRight (adaptedShellGramSymbol D' j w q)) 2 μ := by
        have h := adaptedShellJetRightDensity_memLp D' j
          (jetWhiteLabel w, m.1.2) m.2
          (adaptedShellGramSymbol_integrable D' j
            (infraredLabelFlavor (jetWhiteLabel w)))
        change MemLp (fun q => adaptedShellJetRightCoefficient
          (jetWhiteLabel w, m.1.2) m.2 q * infraredGramRight
            (adaptedShellGramSymbol D' j
              (infraredLabelFlavor (jetWhiteLabel w)) q)) 2 μ at h
        rw [infraredLabelFlavor_jetWhiteLabel] at h
        exact h
      have hpair := adaptedShellJetLpPairing_eq_multiplierJets D' j w
        l.1.2 m.1.2 l.2 m.2 hLpL hLpR
      have hsource : (sourceRGShellPairing D'
          (fun v => adaptedInfraredShellMultiplier D' j v)).value
          (l.1, l.2) (m.1, m.2) =
          jetShellMultiplierJets (fun v => jetShellInverseDensity 1
            (fun q => adaptedInfraredShellMultiplier D' j v q))
            l.1.2 m.1.2 w (l.2 - m.2) := by
        change jetKernelOneStepShellPairing
          (jetShellMultiplierJets (fun v => jetShellInverseDensity 1
            (fun q => adaptedInfraredShellMultiplier D' j v q)))
          (l.1, l.2) (m.1, m.2) = _
        rw [jetKernelOneStepShellPairing, if_pos hactive]
        
      simp only [if_pos hactive, one_mul]
      rw [hsource, ← hpair]
      have hLeftMem := adaptedShellJetLeftDensity_memLp D' j
        (jetBlackLabel w, l.1.2) l.2
        (adaptedShellGramSymbol_integrable D' j
          (infraredLabelFlavor (jetBlackLabel w)))
      have hRightMem := adaptedShellJetRightDensity_memLp D' j
        (jetWhiteLabel w, m.1.2) m.2
        (adaptedShellGramSymbol_integrable D' j
          (infraredLabelFlavor (jetWhiteLabel w)))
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
          (fun q => adaptedInfraredShellMultiplier D' j v q))) l m = _
      simp [jetKernelOneStepShellPairing, adaptedShellJetColor_inner,
        hactive, TensorProduct.inner_tmul]
  · intro t
    dsimp [leftVec]
    rw [TensorProduct.norm_tmul]
    have hmassCanonical :
        ∫ q, ‖adaptedShellGramSymbol D' j
            (infraredLabelFlavor (jetBlackLabel (infraredLabelFlavor t.1.1))) q‖ ∂μ ≤
          (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D'.shell j := by
      simpa [μ, s, infraredLabelFlavor_jetBlackLabel, mul_assoc] using
        hmassSymbol (infraredLabelFlavor t.1.1)
    have hcolor : ‖adaptedShellJetLeftColor t.1‖ ≤ 1 := by
      by_cases h : t.1.1.val % 2 = 0 <;>
        simp [adaptedShellJetLeftColor, h, PiLp.norm_single]
    have hnorm := adaptedShellJetLp_norm_le D' j
      (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2 B K cΓ hB hK hcΓ
      (by simpa [D'] using hKinv) (by simpa [N, K, cΓ] using hΓ)
      hmassCanonical
      (adaptedShellJetLeftDensity_memLp D' j
        (jetBlackLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
        (adaptedShellGramSymbol_integrable D' j
          (infraredLabelFlavor (jetBlackLabel (infraredLabelFlavor t.1.1)))))
    calc
      _ ≤ 1 * (Real.sqrt (cΓ * s) * s ^ t.1.2.order) :=
        mul_le_mul hcolor hnorm (norm_nonneg _) (by positivity)
      _ = Real.sqrt (cΓ * s) * s ^ t.1.2.order := by ring
  · intro t
    dsimp [rightVec]
    rw [TensorProduct.norm_tmul]
    have hmassCanonical :
        ∫ q, ‖adaptedShellGramSymbol D' j
            (infraredLabelFlavor (jetWhiteLabel (infraredLabelFlavor t.1.1))) q‖ ∂μ ≤
          (((2 * Real.pi) ^ 2 : ℝ)⁻¹ * B) * infraredScale D'.shell j := by
      simpa [μ, s, infraredLabelFlavor_jetWhiteLabel, mul_assoc] using
        hmassSymbol (infraredLabelFlavor t.1.1)
    have hcolor : ‖adaptedShellJetRightColor t.1‖ ≤ 1 := by
      by_cases h : t.1.1.val % 2 = 1 <;>
        simp [adaptedShellJetRightColor, h, PiLp.norm_single]
    have hnorm := adaptedShellJetRightLp_norm_le D' j
      (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2 B K cΓ hB hK hcΓ
      (by simpa [D'] using hKinv) (by simpa [N, K, cΓ] using hΓ)
      hmassCanonical
      (adaptedShellJetRightDensity_memLp D' j
        (jetWhiteLabel (infraredLabelFlavor t.1.1), t.1.2) t.2
        (adaptedShellGramSymbol_integrable D' j
          (infraredLabelFlavor (jetWhiteLabel (infraredLabelFlavor t.1.1)))))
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

end TiltedIsing.Impl.RG


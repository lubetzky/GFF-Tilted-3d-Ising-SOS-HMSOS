-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualDiagonalImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Absolute plane chains for the shell-zero diagonal trace -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Lozenge MeasureTheory Transfer Weak51
open scoped BigOperators

private theorem traceInverse_hasSum_chains {X : Type} [Countable X]
    (a : X → ℂ) (d : X → Pt) (A B : ℝ × ℝ → ℂ)
    (ha : Summable (fun x => ‖a x‖)) (hr : (∑' x, ‖a x‖) ≤ 1/2)
    (hB : Integrable B (volume.prod volume))
    (hFourier : ∀ q, B q ≠ 0 → HasSum (fun x => a x *
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement (d x)) : ℂ))) (A q))
    (z : Pt) :
    let I := Σ n : ℕ, Fin n → X
    let row (i : I) := (∏ j, a (i.2 j)) *
      shellInverseFourierInterpolation B (rgIntegerDisplacement (z - ∑ j, d (i.2 j)))
    Summable (fun i => ‖row i‖) ∧
      HasSum row (shellInverseFourierInterpolation (fun q => B q / (1 - A q))
        (rgIntegerDisplacement z)) ∧
      (∑' i, ‖row i‖) ≤ 2 * (((2*Real.pi)^2)⁻¹ * ∫ q, ‖B q‖ ∂(volume.prod volume)) := by
  intro I row
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let C : ℝ := ((2 * Real.pi)^2)⁻¹
  let phase (q : ℝ × ℝ) (x : Pt) :=
    Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
  let wt (i : I) := ∏ j, ‖a (i.2 j)‖
  let f (i : I) (q : ℝ × ℝ) := (∏ j, a (i.2 j)) *
    (B q * phase q (z - ∑ j, d (i.2 j)))
  let r := ∑' x, ‖a x‖
  have hr₀ : 0 ≤ r := tsum_nonneg fun _ => norm_nonneg _
  have hw (n : ℕ) := Interface.interfaceGas_tsum_finPi_prod n (fun _ => X)
    (fun _ x => ‖a x‖) (fun _ => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using ha)
  have hwp (n : ℕ) : (∑' x : Fin n → X, wt ⟨n,x⟩) = r^n := by
    rw [(hw n).2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs : Summable wt := by
    apply (summable_sigma_of_nonneg (fun i => Finset.prod_nonneg fun _ _ => norm_nonneg _)).mpr
    refine ⟨fun n => ?_, ?_⟩
    · refine (hw n).1.congr fun x => ?_
      exact Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    · change Summable (fun n => ∑' x : Fin n → X, wt ⟨n,x⟩)
      simp_rw [hwp]
      exact summable_geometric_of_lt_one hr₀ (hr.trans_lt (by norm_num))
  have hwSum : (∑' i, wt i) ≤ 2 := by
    rw [hs.tsum_sigma]
    simp_rw [hwp]
    rw [tsum_geometric_of_lt_one hr₀ (hr.trans_lt (by norm_num))]
    rw [← one_div]
    apply (div_le_iff₀ (sub_pos.mpr (hr.trans_lt (by norm_num)))).2
    linarith
  have hphase (q : ℝ × ℝ) (x : Pt) : ‖phase q x‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have hpcont (x : Pt) : Continuous (fun q => phase q x) := by
    unfold phase
    fun_prop [momentumPairing]
  have hfn (i : I) (q : ℝ × ℝ) : ‖f i q‖ = wt i * ‖B q‖ := by
    simp [f, wt, norm_prod, hphase]
  have hfi (i : I) : Integrable (f i) μ :=
    (hB.mul_bdd (hpcont _).aestronglyMeasurable
      (Eventually.of_forall fun q => (hphase q _).le)).const_mul _
  have hint (i : I) : row i = C • ∫ q, f i q ∂μ := by
    simp only [row, shellInverseFourierInterpolation, f, integral_const_mul, C, μ, phase, Complex.real_smul]
    ring
  have hintMass (i : I) : (∫ q, ‖f i q‖ ∂μ) = wt i * ∫ q, ‖B q‖ ∂μ := by
    simp_rw [hfn, integral_const_mul]
  have hrow (i : I) : ‖row i‖ ≤ (C * ∫ q, ‖B q‖ ∂μ) * wt i := by
    rw [hint, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ C)]
    exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq (by
      rw [hintMass]
      ring)
  have hdom := hs.mul_left (C * ∫ q, ‖B q‖ ∂μ)
  have hnorm := hdom.of_nonneg_of_le (fun i => norm_nonneg (row i)) hrow
  refine ⟨hnorm, ?_, ?_⟩
  · have hfp (q : ℝ × ℝ) : HasSum (fun i => f i q) (B q / (1-A q) * phase q z) := by
      by_cases hq : B q = 0
      · simp [hq, f]
      let b (x : X) := a x *
        Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement (d x)) : ℂ))
      have hb (x : X) : ‖b x‖ = ‖a x‖ := by
        rw [show b x = a x * Complex.exp (Complex.I *
          (-((momentumPairing q (rgIntegerDisplacement (d x))) : ℂ))) by dsimp [b]; ring_nf,
          norm_mul]
        simp [Complex.norm_exp, Complex.mul_re]
      have hAn : ‖A q‖ < 1 := calc
        _ ≤ ∑' x, ‖b x‖ := by rw [← (hFourier q hq).tsum_eq]; exact norm_tsum_le_tsum_norm (ha.congr (fun x => (hb x).symm))
        _ = r := tsum_congr hb
        _ < 1 := hr.trans_lt (by norm_num)
      have hsplit (i : I) : f i q = (B q * phase q z) * ∏ j, b (i.2 j) := by
        have hqadd (x y : Pt) :
            momentumPairing q (rgIntegerDisplacement (x + y)) =
              momentumPairing q (rgIntegerDisplacement x) + momentumPairing q (rgIntegerDisplacement y) := by
          simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_add, Prod.snd_add, Int.cast_add]
          ring
        let p : Pt →+ ℂ :=
          { toFun := fun x => Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)
            map_zero' := by simp [momentumPairing, rgIntegerDisplacement]
            map_add' := fun x y => by rw [hqadd]; push_cast; ring }
        have hph : phase q (z - ∑ j, d (i.2 j)) =
            phase q z * ∏ j, Complex.exp (-p (d (i.2 j))) := by
          change Complex.exp (p (z - ∑ j, d (i.2 j))) = _
          rw [map_sub, map_sum, sub_eq_add_neg, Complex.exp_add, ← Finset.sum_neg_distrib, Complex.exp_sum]
          rfl
        simp only [f, b, hph, Finset.prod_mul_distrib]
        have he (x : X) : -p (d x) =
            -Complex.I * (momentumPairing q (rgIntegerDisplacement (d x)) : ℂ) := by
          change -(Complex.I * _) = _
          rw [neg_mul]
        simp_rw [he]
        ring
      have hfabs : Summable (fun i => ‖f i q‖) := by
        simp_rw [hfn]
        exact hs.mul_right _
      refine hfabs.of_norm.hasSum_iff.mpr ?_
      rw [hfabs.of_norm.tsum_sigma]
      have horder (n : ℕ) : (∑' u : Fin n → X, f ⟨n,u⟩ q) =
          (B q * phase q z) * A q ^ n := by
        simp_rw [hsplit, tsum_mul_left]
        have h := (jetWick_split_product_hasSum (fun _ : Fin n => b) (fun _ => A q)
          (fun _ => ha.congr (fun x => (hb x).symm)) (fun _ => hFourier q hq)).tsum_eq
        rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [horder, tsum_mul_left]
      rw [(hasSum_geometric_of_norm_lt_one hAn).tsum_eq, div_eq_mul_inv]
      ring
    have hfnSum : Summable (fun i => ∫ q, ‖f i q‖ ∂μ) := by
      simp_rw [hintMass]
      exact hs.mul_right _
    have hi := hasSum_integral_of_summable_integral_norm hfi hfnSum
    have he : (fun q => ∑' i, f i q) = fun q => B q / (1 - A q) * phase q z :=
      funext fun q => (hfp q).tsum_eq
    rw [he] at hi
    exact (hi.const_smul C).congr_fun hint
  · refine (hnorm.tsum_le_tsum hrow hdom).trans ?_
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hwSum (by positivity)).trans_eq (mul_comm _ _)

/-- One signed cutoff-zero correction insertion on the plane. The
white derivative choice and its actual displacement are separate
coordinates of the address. -/
@[expose] noncomputable def uvResidualDiagonalPlaneLink
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (w : Fin 2) (x : Option (Fin 2) × Pt) : ℂ :=
  -(lastMode_compensatingJetCoefficient P w x.1 *
    (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
      ((jetBlackLabel w, JetMultiIndex.zero), x.2)
      ((jetWhiteLabel w, x.1.elim JetMultiIndex.zero JetMultiIndex.unit), 0))

/-- The cutoff-zero link reserve pays absolute norms before summing the
three local jet choices. The bound uses the unabsorbed line at the same
member's half-scale. -/
theorem uvResidualDiagonalPlaneLink_mass_le_of_control
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Ci Cg : ℝ}
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : P.s0.val = 2*s) (hpar : ‖P.y‖ ≤ P.s0.val) (w : Fin 2) :
    let a := uvResidualDiagonalPlaneLink P O w
    Summable (fun x => ‖a x‖) ∧ (∑' x, ‖a x‖) ≤ 4*Ci*P.s0.val := by
  intro a
  let J (b : Option (Fin 2)) := lastMode_compensatingJetCoefficient P w b
  let m (b : Option (Fin 2)) := b.elim JetMultiIndex.zero JetMultiIndex.unit
  let L (b : Option (Fin 2)) (x : Pt) :=
    (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
      ((jetBlackLabel w, JetMultiIndex.zero), x) ((jetWhiteLabel w, m b), 0)
  have hweight (b : Option (Fin 2)) (x : Pt) :
      ‖L b x‖ ≤ ‖L b x‖ * jetKernelOneStepLineWeight κ s x :=
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _)))
  have hL (b : Option (Fin 2)) : Summable (fun x => ‖L b x‖) :=
    (G.line_summable (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m b)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (hweight b)
  have hLsum (b : Option (Fin 2)) : (∑' x, ‖L b x‖) ≤ Ci * s ^ (m b).order / s := by
    refine ((hL b).tsum_le_tsum (hweight b) (G.line_summable _ _)).trans ?_
    simpa only [show JetMultiIndex.zero.order = 0 from rfl, zero_add] using
      G.line_bound (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m b)
  have hn (x : Option (Fin 2) × Pt) : ‖a x‖ = ‖J x.1‖ * ‖L x.1 x.2‖ := by
    simp only [a, uvResidualDiagonalPlaneLink, norm_neg, norm_mul, J, L, m]
  have hs : Summable (fun x => ‖a x‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun b => ?_, Summable.of_finite⟩
    simpa only [hn] using (hL b).mul_left ‖J b‖
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, tsum_fintype]
  simp_rw [hn, tsum_mul_left]
  refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hLsum b) (norm_nonneg _)).trans ?_
  have hy : ‖P.y.1‖ ≤ P.s0.val ∧ ‖P.y.2.1‖ ≤ P.s0.val ∧ ‖P.y.2.2‖ ≤ P.s0.val := by
    simpa only [Prod.norm_def, max_le_iff] using hpar
  have h₀ : ‖J none‖ ≤ P.s0.val * P.s0.val := by
    have h := mul_le_mul_of_nonneg_left hy.1 P.s0.property.le
    fin_cases w <;> simpa [J, lastMode_compensatingJetCoefficient, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg P.s0.property.le] using h
  have h₁ : ‖J (some 0)‖ ≤ P.s0.val := by
    fin_cases w <;> simpa [J, lastMode_compensatingJetCoefficient, norm_mul] using hy.2.1
  have h₂ : ‖J (some 1)‖ ≤ P.s0.val := by
    fin_cases w <;> simpa [J, lastMode_compensatingJetCoefficient, norm_mul] using hy.2.2
  have hzero : JetMultiIndex.zero.order = 0 := rfl
  have hone (b : Fin 2) : (JetMultiIndex.unit b).order = 1 := by fin_cases b <;> rfl
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [m, Option.elim_none, Option.elim_some, hzero, hone, pow_zero, pow_one,
    mul_one, mul_div_cancel_right₀ _ G.scale_pos.ne']
  have h := mul_le_mul_of_nonneg_right h₀ (div_nonneg G.line_pos.le G.scale_pos.le)
  have h' := mul_le_mul_of_nonneg_right h₁ G.line_pos.le
  have h'' := mul_le_mul_of_nonneg_right h₂ G.line_pos.le
  have hsc : P.s0.val * P.s0.val * (Ci / s) = 2 * (P.s0.val * Ci) := by
    nth_rw 2 [hscale]
    field_simp [G.scale_pos.ne']
  linarith

private theorem traceLink_hasSum_fourier
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (w : Fin 2)
    (hs : Summable (fun x => ‖uvResidualDiagonalPlaneLink P O w x‖))
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) :
    HasSum (fun x : Option (Fin 2) × Pt => uvResidualDiagonalPlaneLink P O w x *
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x.2) : ℂ)))
      (-(vacuumPlanarSectionDiagonal O 0 w q * vacuumPlanarSectionJet P w q)) := by
  let A (k : ℝ × ℝ) := vacuumPlanarSectionDiagonal O 0 w k * vacuumPlanarSectionJet P w k
  let a (x : Pt) := shellInverseFourierInterpolation A (rgIntegerDisplacement x)
  let phase (x : Pt) := Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
  let f (x : Option (Fin 2) × Pt) := uvResidualDiagonalPlaneLink P O w x * phase x.2
  have hA : Continuous A := (vacuumPlanarSpatial_sectionDiagonal_continuous O 0 w).mul
    (vacuumPlanarSpatial_sectionJet_continuous P w)
  have hz (x : Fin 2 → ℝ) (hx : ∃ i, 1/2 ≤ |x i|) : infraredUnitChart A x = 0 := by
    obtain ⟨i, hi⟩ := hx
    let k := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hπ : Real.pi ≤ |2 * Real.pi * x i| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have hk : Real.pi ≤ ‖k‖ := by
      fin_cases i
      · exact hπ.trans (norm_fst_le k)
      · exact hπ.trans (norm_snd_le k)
    have hc : vacuumPlanarSectionDiagonal O 0 w k = 0 := by
      by_contra h
      exact hk.not_gt (vacuumPlanarSpatial_sectionDiagonal_active P O hM 0 w k h)
    change A k = 0
    simp only [A, hc, zero_mul]
  have hf : Summable f := by
    apply Summable.of_norm
    exact hs.congr (fun x => by simp [f, phase, Complex.norm_exp, Complex.mul_re])
  have hsum : (∑' x, f x) = -(A q) := by
    calc
      _ = ∑' x : Pt × Option (Fin 2), f x.swap := ((Equiv.prodComm Pt (Option (Fin 2))).tsum_eq f).symm
      _ = _ := ?_
    rw [hf.prod_symm.tsum_prod]
    have hpart (x : Pt) : (∑' b : Option (Fin 2), f (b,x)) = -(a x * phase x) := by
      rw [tsum_fintype]
      simp only [f, uvResidualDiagonalPlaneLink, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      rw [vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O 0) P w x
        (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 0 w)]
      rfl
    change (∑' x : Pt, ∑' b : Option (Fin 2), f (b,x)) = _
    simp_rw [hpart]
    rw [tsum_neg]
    congr 1
    exact infraredSymbol_lattice_fourier A hA hz (hM 0 w).2.2.1.of_norm q hq
  exact hf.hasSum_iff.mpr hsum

/-- The plane trace is the absolutely convergent sum of signed cutoff-zero
correction paths, anchored at the point paired with the native shell.
Each path retains every intermediate displacement and white derivative
choice, including the empty path for the direct compensator. -/
theorem uvResidualDiagonalTrace_hasSum_planeChains_of_memberReserves
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hist : ConditionalRenormalizedTreesHistoryCoordinates 0) {M κ s Ci Cg κ' Ci' Cg' : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : P.s0.val = 2*s) (hpar : ‖P.y‖ ≤ P.s0.val) (hr : 4*Ci*P.s0.val ≤ 1/2)
    (w : Fin 2) (z : Pt) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let g := criticalComplexShells D (physicalShellRatio hist) false 0
    let B (q : ℝ × ℝ) := vacuumPlanarSectionJet P w q * g w q
    let K := Σ n : ℕ, Fin n → Option (Fin 2) × Pt
    let row (i : K) := (∏ j, uvResidualDiagonalPlaneLink P O w (i.2 j)) *
      shellInverseFourierInterpolation B (rgIntegerDisplacement (z - ∑ j, (i.2 j).2))
    jetWickAdaptedRadius D 0 < Real.pi → SourceRGShellBounds D 0 κ' Ci' Cg' g →
    Summable (fun i => ‖row i‖) ∧ HasSum row (uvResidualDiagonalTraceRow P O hist w z) ∧
      (∑' i, ‖row i‖) ≤ 2 * (((2*Real.pi)^2)⁻¹ * ∫ q, ‖B q‖ ∂(volume.prod volume)) := by
  intro D g B K row hR hg
  have hs := uvResidualDiagonalPlaneLink_mass_le_of_control P O G hscale hpar w
  have hgcompact : HasCompactSupport (g w) :=
    hasCompactSupport_of_support_adaptedAnnulus D 0 (hg.1.1 w)
  have hBc : Continuous B :=
    (vacuumPlanarSpatial_sectionJet_continuous P w).mul (hg.2 w 0).continuous
  have hB : Integrable B (volume.prod volume) :=
    hBc.integrable_of_hasCompactSupport hgcompact.mul_left
  let A (q : ℝ × ℝ) := -(vacuumPlanarSectionDiagonal O 0 w q * vacuumPlanarSectionJet P w q)
  have hFourier (q : ℝ × ℝ) (hq : B q ≠ 0) := by
    have hq' : g w q ≠ 0 := right_ne_zero_of_mul hq
    have hn : momentumNorm q < Real.pi := by
      have hb := jetShell_adaptedAnnulus_le_lowRadius D (le_refl 0)
        (⟨q.1,q.2⟩ : ℂ) (hg.1.1 w hq')
      rw [← jetKernelOneStep_momentumNorm] at hb
      exact hb.trans_lt hR
    have hband : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi :=
      ⟨((norm_fst_le q).trans (momentumProductNorm_le q)).trans hn.le,
       ((norm_snd_le q).trans (momentumProductNorm_le q)).trans hn.le⟩
    exact traceLink_hasSum_fourier P O hM w hs.1 q hband
  have h := traceInverse_hasSum_chains (uvResidualDiagonalPlaneLink P O w) Prod.snd A B
    hs.1 (hs.2.trans hr) hB hFourier z
  have hm : (fun q => B q / (1 - A q)) = uvResidualDiagonalTraceSymbol P O hist w := by
    funext q
    let J := vacuumPlanarSectionJet P w q
    let C := vacuumPlanarSectionDiagonal O 0 w q
    have hne : 1 + C*J ≠ 0 := (hM 0 w).1 q
    rw [uvResidualDiagonalTraceSymbol, ← vacuumPlanarSectionDiagonal_absorb]
    change (J * g w q) / (1 - -(C*J)) = J * (1 - C/(1+C*J)*J) * g w q
    rw [sub_neg_eq_add]
    have hcj : 1 + J*C ≠ 0 := by simpa only [mul_comm J C] using hne
    field_simp [hne, hcj]
    ring
  rw [hm] at h
  exact h

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

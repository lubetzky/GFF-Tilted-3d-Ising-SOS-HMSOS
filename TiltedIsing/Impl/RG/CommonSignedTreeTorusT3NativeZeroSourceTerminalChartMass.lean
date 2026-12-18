-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalRowMass
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridPeriodization
import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Terminal row mass from the weighted quotient chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable section

/-- Decode one ordered degree of the weighted quotient chart. The
factorial in the signed site-word evaluation and the derivative
powers are already present in the chart weight. Summing all origins
then costs exactly one quotient volume. -/
theorem physicalT3_nativeTerminalDecodedDegree_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (k : ℕ) :
    let n := 2 * k
    let R := finiteVolumeJetChartDecode Γ κ ρ s U
    let coef (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :=
      ((n + 2).factorial : ℂ)⁻¹ * R n a x *
        ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j)
    (∑ a, ∑ x, ∑ _ : (ℤ × ℤ) ⧸ Γ, s ^ jetWordOrder a * ‖coef a x‖) ≤
      (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) * ‖U‖ * s ^ (1 - (k : ℝ)) := by
  classical
  intro n R coef
  let Q := (ℤ × ℤ) ⧸ Γ
  let i (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Q) : FiniteVolumeJetIndex Γ := ⟨n, a, x⟩
  have hWeight (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Q) :
      s ^ ((k : ℝ) - 1) * (s ^ jetWordOrder a / ((n+2).factorial : ℝ)) ≤
        finiteVolumeJetChartWeight Γ κ ρ s (i a x) := by
    have hExp : 1 ≤ Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 x))) :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    have hρpow : 1 ≤ ρ ^ (n + 2) := one_le_pow₀ hρ
    have he : ((n : ℝ) + 2) / 2 - 2 = (k : ℝ) - 1 := by dsimp [n]; push_cast; ring
    unfold finiteVolumeJetChartWeight
    dsimp only [i]
    rw [he]
    calc
      _ = (1 * s ^ ((k : ℝ) - 1) / ((n+2).factorial : ℝ)) * (s ^ jetWordOrder a * 1) := by ring
      _ ≤ _ := by gcongr
  have hpoint (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Q) :
      s ^ jetWordOrder a * ‖coef a x‖ ≤ s ^ (1 - (k : ℝ)) * ‖U (i a x)‖ := by
    let w := finiteVolumeJetChartWeight Γ κ ρ s (i a x)
    have hw : 0 < w := finiteVolumeJetChartWeight_pos Γ κ ρ s
      (zero_lt_one.trans_le hρ) hs (i a x)
    have hcancel : s ^ (1 - (k : ℝ)) * s ^ ((k : ℝ) - 1) = 1 := by
      rw [← Real.rpow_add hs, show (1 - (k : ℝ)) + ((k : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    have hbase := mul_le_mul_of_nonneg_left (hWeight a x)
      (Real.rpow_nonneg hs.le (1 - (k : ℝ)))
    rw [← mul_assoc, hcancel, one_mul] at hbase
    have hcoef : coef a x = ((n + 2).factorial : ℂ)⁻¹ * (U (i a x) / (w : ℂ)) *
        ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j) := rfl
    rw [hcoef]
    simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod,
      finiteVolumeBBFLegGauge_norm Γ τ hτ, Finset.prod_const_one, mul_one,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le]
    calc
      _ = (s ^ jetWordOrder a / ((n+2).factorial : ℝ)) * (‖U (i a x)‖ / w) := by ring
      _ ≤ (s ^ (1 - (k : ℝ)) * w) * (‖U (i a x)‖ / w) := by
        exact mul_le_mul_of_nonneg_right hbase (div_nonneg (norm_nonneg _) hw.le)
      _ = _ := by field_simp
  let e : ((Fin (n+2) → JetLeg) × (Fin (n+1) → Q)) ↪ FiniteVolumeJetIndex Γ :=
    ⟨fun v => ⟨n, v⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have hUsum : Summable (fun j => ‖U j‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp U.property
  have hU : (∑ a, ∑ x, ‖U (i a x)‖) ≤ ‖U‖ := by
    let mass (j : FiniteVolumeJetIndex Γ) := ‖U j‖
    change (∑ a, ∑ x, mass (i a x)) ≤ _
    calc
      _ = ∑ j ∈ Finset.univ.map e, mass j := by
        rw [Finset.sum_map]
        exact (Fintype.sum_prod_type (fun v => mass (e v))).symm
      _ ≤ ∑' j, mass j := hUsum.sum_le_tsum _ (fun j _ => norm_nonneg (U j))
      _ = ‖U‖ := by
        symm
        simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
          lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) U
  calc
    _ ≤ ∑ a, ∑ x, ∑ _ : Q, s ^ (1 - (k : ℝ)) * ‖U (i a x)‖ :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun _ _ => hpoint a x
    _ = ((Fintype.card Q : ℝ) * s ^ (1 - (k : ℝ))) * (∑ a, ∑ x, ‖U (i a x)‖) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    _ ≤ ((Fintype.card Q : ℝ) * s ^ (1 - (k : ℝ))) * ‖U‖ :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by ring

/-- The balanced incoming quotient chart controls the actual terminal
interaction after the one field division and the last scaling. Only
equality on the active array is required. The chart contains the
terminal kinetic subtraction in the incoming units. -/
theorem physicalT3_nativeTerminalPrepared_le_of_chart
    (b : ℕ) (H lo hi I : ℝ) (hlo : 0 < lo) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (UV : Algebra G.modes) {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes),
      m ≤ b → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (E i)) ≠ 0) →
      let D := physicalNativeShellChart A
      let s := infraredScale D.shell J
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      ∀ (κ ρ : ℝ), 0 ≤ κ → 1 ≤ ρ →
      ∀ (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      WitnessGridChartBalanced U →
      let Y := physicalT3RegularMoment G A u UV J
      let K := Matrix.diagonal fun i => -KernelChart.z (u J).1 *
        linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
      let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image E))
      project (finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y) +
        bilinearForm G.modes K) = project (G.read D κ ρ J U) →
      ‖physicalT3NativeTerminalPrepared G A u J UV E‖ ≤ B * ‖U‖ := by
  classical
  let L := 2 * ((b + 2 : ℕ) : ℝ) * max 1 (2 * I) ^ 2
  obtain ⟨B, hB, hbound⟩ := lastMode_terminalReadout_le_of_anchoredRows (b+2) H lo hi L hlo
    (by dsimp only [L]; positivity)
  refine ⟨B, hB, ?_⟩
  intro T G A u J UV m E hm hShape hInv hz hSupport D s hLo hHi κ ρ hκ hρ U hBalanced
    Y K project hRead
  let Γ := torusFirstStepModePeriodLattice T
  let Q := (ℤ × ℤ) ⧸ Γ
  let θ := physicalTorusBoundary G
  let τ := G.flavorTwist D
  have hθ x : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖τ w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  let R := finiteVolumeJetChartDecode Γ κ ρ s U
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hdec (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Q)
      (ha : ¬ InfraredBalancedLabels (fun j => (a j).1)) : R n a x = 0 := by
    simp only [R, finiteVolumeJetChartDecode, hBalanced n a ha x, zero_div]
  let coef (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Q) :=
    ((n + 2).factorial : ℂ)⁻¹ * R n a x * ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j)
  let word (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Q) (t : Q) i :=
    (a i, (Fin.cons 0 x : Fin (n+2) → Q) i + t)
  let v (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Q) (t : Q) :=
    ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ G.grid) (a j).1 (a j).2 (word n a x t j).2)
  let P := (diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
    ((lastModeGridRestriction E).comp
      (diracScalarGeneratorMap ((1 + KernelChart.z (u J).1)^(-(1/2 : ℂ))) id id))
  let φ := ExteriorAlgebra.map P
  have hP : P.comp (finiteVolumeActiveModeProjection (Finset.univ.image E)) = P := by
    have hscale : P = ((Real.sqrt (T.scale : ℝ) : ℂ) *
        (1 + KernelChart.z (u J).1)^(-(1/2 : ℂ))) • lastModeGridRestriction E := by
      simp only [P, diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.comp_id, LinearMap.id_comp, smul_smul, mul_comm]
    rw [hscale, LinearMap.smul_comp, gridRestriction_comp_active E _
      (fun i => Finset.mem_image_of_mem E (Finset.mem_univ i))]
  have hPrepared : physicalT3NativeTerminalPrepared G A u J UV E = φ (G.read D κ ρ J U) := by
    have h := congrArg φ hRead
    change φ (project _) = φ (project _) at h
    simp only [φ, project, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hP] at h
    exact h
  have hSite : G.read D κ ρ J U =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ a, ∑ x, ∑ t, coef n a x • v n a x t := by
    let weight (n : ℕ) : ℂ := (Fintype.card Q : ℂ) / ((n + 2).factorial : ℂ)
    change finiteVolumeJetRowPolynomial Γ D.shell.p (M := Fin 4 × AddChar Q ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ)
        (infraredLabelFlavor a.1, a.2))
      (fun a => finiteVolumeBBFGridField Γ G.grid a.1 a.2) weight R = _
    rw [finiteVolumeJetRowPolynomial_eq_siteWords Γ D.shell.p θ hθ
      (finiteVolumeBBFGridField Γ G.grid) weight R (fun n a ha m x => hdec n _ x ha)]
    apply Finset.sum_congr rfl
    intro n _
    let e := Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => Fin 4) (fun _ => JetMultiIndex)
    rw [← e.symm.sum_comp (fun a => ∑ x, ∑ t, coef n a x • v n a x t), Fintype.sum_prod_type]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_smul]
    congr 1
    dsimp only [coef, weight]
    have hc : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hc]
    rfl
  let term (n : ℕ) : Algebra (m + 2) := ∑ a, ∑ x, ∑ t, coef n a x • φ (v n a x t)
  have hZero (n : ℕ) (hn : ¬ ∃ k : Fin (m + 2), 2*k.val = n) : term n = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro t _
    by_cases ha : InfraredBalancedLabels (fun j => (a j).1)
    · obtain ⟨d, hd⟩ := infraredBalancedLabels_even (fun j => (a j).1) ha
      change n + 2 = 2 * d at hd
      have hlarge : 2 * (m + 2) < n + 2 := by
        by_contra! hle
        have hlt : d - 1 < m + 2 := by omega
        exact hn ⟨⟨d-1, hlt⟩, show 2 * (d - 1) = n from by omega⟩
      rw [show φ (v n a x t) = 0 from by
        dsimp only [φ, v]
        rw [ExteriorAlgebra.map_apply_ιMulti, retainedWedge_eq_zero_of_dimension_lt hlarge], smul_zero]
    · simp only [coef, hdec n a x ha, mul_zero, zero_mul, zero_smul]
  have hDegree : (∑ n ∈ Finset.range (2 * G.modes), term n) =
      ∑ k : Fin (m + 2), term (2*k.val) := by
    let e : Fin (m + 2) ↪ ℕ := ⟨fun k => 2*k.val, fun k l h => by
      change 2 * k.val = 2 * l.val at h
      exact Fin.ext (by omega)⟩
    change _ = ∑ k, term (e k)
    rw [← Finset.sum_map Finset.univ e term]
    symm
    apply Finset.sum_subset
    · intro n hn
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hn
      have hd : m + 2 ≤ G.modes := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective E E.injective
      exact Finset.mem_range.mpr (by change 2*k.val < 2*G.modes; omega)
    · intro n _ hn
      exact hZero n fun ⟨k, hk⟩ => hn (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩)
  let rows (k : Fin (m+2)) :=
    {a : Fin (2*k.val+2) → JetLeg // InfraredBalancedLabels (fun j => (a j).1)} ×
      (Fin (2*k.val+1) → Q) × Q
  let W (k : Fin (m+2)) (i : rows k) := word (2*k.val) i.1.val i.2.1 i.2.2
  let coeff (k : Fin (m+2)) (i : rows k) :=
    (s : ℂ) ^ jetWordOrder (fun j => (W k i j).1) * coef (2*k.val) i.1.val i.2.1
  let field (k : Fin (m+2)) (i : rows k) (j : Fin (2 * (k.val + 1))) :=
    physicalT3NativeTerminalRowField G A J (u J).1 E (W k i j).1 (W k i j).2
  have hTerm (k : Fin (m + 2)) : term (2*k.val) =
      ∑ i : rows k, coeff k i • ExteriorAlgebra.ιMulti ℂ (2*(k.val+1)) (field k i) := by
    simp only [rows, Fintype.sum_prod_type]
    have he (a : {a : Fin (2*k.val+2) → JetLeg // InfraredBalancedLabels (fun j => (a j).1)})
        (x : Fin (2*k.val+1) → Q) (t : Q) :
        coef (2*k.val) a.val x • φ (v (2*k.val) a.val x t) =
          coeff k (a,x,t) • ExteriorAlgebra.ιMulti ℂ (2*(k.val+1)) (field k (a,x,t)) := by
      rw [← map_smul φ]
      exact physicalT3_nativeTerminalSiteWord_eq_normalized G A J (u J).1 E
        (W k (a,x,t)) a.property (coef (2*k.val) a.val x)
    simp_rw [← he]
    let p (a : Fin (2*k.val+2) → JetLeg) := InfraredBalancedLabels (fun j => (a j).1)
    let F a := ∑ x, ∑ t, coef (2*k.val) a x • φ (v (2*k.val) a x t)
    change (∑ a, F a) = ∑ a : {a // p a}, F a.val
    rw [← Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun a => by simp) F]
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro a _ ha
    have hna : ¬ p a := by simpa using ha
    dsimp only [F]
    apply Finset.sum_eq_zero
    intro x _
    simp only [coef, hdec (2*k.val) a x hna, mul_zero, zero_mul, zero_smul, Finset.sum_const_zero]
  have hCoeff (k : Fin (m+2)) :
      (∑ i, ‖coeff k i‖) ≤ (rgTorusVolume T : ℝ) * (‖U‖ * 1) * s ^ (1 - (k.val : ℝ)) := by
    have hDegreeMass := physicalT3_nativeTerminalDecodedDegree_le Γ τ hτ κ ρ s hκ hρ hs U k.val
    rw [witnessLastMode_card_modeQuotient T] at hDegreeMass
    refine le_trans ?_ (by simpa only [mul_one] using hDegreeMass)
    conv_lhs =>
      simp only [rows, Fintype.sum_prod_type, coeff, W, word, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
    let p (a : Fin (2*k.val+2) → JetLeg) := InfraredBalancedLabels (fun j => (a j).1)
    let F (a : Fin (2*k.val+2) → JetLeg) := ∑ x, ∑ _ : Q, s ^ jetWordOrder a * ‖coef (2*k.val) a x‖
    change (∑ a : {a // p a}, F a.val) ≤ ∑ a, F a
    rw [← Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun a => by simp) F]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun a _ _ => by
      dsimp only [F]
      positivity)
  rw [hPrepared, hSite]
  simp only [map_sum, map_smul]
  change ‖∑ n ∈ Finset.range (2 * G.modes), term n‖ ≤ _
  rw [hDegree]
  simp_rw [hTerm]
  simpa only [mul_one] using hbound T s 1 ‖U‖ hShape hLo hHi zero_le_one (norm_nonneg U)
    (m+2) (Nat.add_le_add_right hm 2) rows coeff field
    (fun k i j => physicalT3_nativeTerminalRowField_mass_le_of_support G A J (u J).1 E
      (Nat.add_le_add_right hm 2) hInv hz hSupport (W k i j).1 (W k i j).2)
    hCoeff

end

end TiltedIsing.Impl.RG.Packet3

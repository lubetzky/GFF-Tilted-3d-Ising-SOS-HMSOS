-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedSampledLinks
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualDiagonalChains
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Weighted absolute mass for the physical compensator links -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51

/-- The unabsorbed zeroth-shell line pays a spatial weight on each
individual compensator link, including its white derivative choice.
All positions are displacements from the preceding site. -/
theorem uvResidualDiagonalPlaneLink_weightedMass_le_of_control
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Ci Cg : ℝ}
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : P.s0.val = 2*s) (hpar : ‖P.y‖ ≤ P.s0.val) (w : Fin 2) :
    let a := uvResidualDiagonalPlaneLink P O w
    Summable (fun x => ‖a x‖ * jetKernelOneStepLineWeight κ s x.2) ∧
      (∑' x, ‖a x‖ * jetKernelOneStepLineWeight κ s x.2) ≤ 4*Ci*P.s0.val := by
  intro a
  let J (b : Option (Fin 2)) := lastMode_compensatingJetCoefficient P w b
  let m (b : Option (Fin 2)) := b.elim JetMultiIndex.zero JetMultiIndex.unit
  let L (b : Option (Fin 2)) (x : Pt) :=
    (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
      ((jetBlackLabel w, JetMultiIndex.zero), x) ((jetWhiteLabel w, m b), 0)
  have hL (b : Option (Fin 2)) :
      Summable (fun x => ‖L b x‖ * jetKernelOneStepLineWeight κ s x) :=
    G.line_summable _ _
  have hLsum (b : Option (Fin 2)) :
      (∑' x, ‖L b x‖ * jetKernelOneStepLineWeight κ s x) ≤ Ci * s ^ (m b).order / s := by
    simpa only [show JetMultiIndex.zero.order = 0 from rfl, zero_add] using
      G.line_bound (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m b)
  have hn (x : Option (Fin 2) × Pt) :
      ‖a x‖ * jetKernelOneStepLineWeight κ s x.2 =
        ‖J x.1‖ * (‖L x.1 x.2‖ * jetKernelOneStepLineWeight κ s x.2) := by
    simp only [a, uvResidualDiagonalPlaneLink, norm_neg, norm_mul, J, L, m, mul_assoc]
  have hs : Summable (fun x => ‖a x‖ * jetKernelOneStepLineWeight κ s x.2) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).mpr
    refine ⟨fun b => ?_, Summable.of_finite⟩
    exact ((hL b).mul_left ‖J b‖).congr fun x => (hn (b,x)).symm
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

/-- The signed relative link used in the native receiving and covariance
jets inherits the same weighted bound before summing over displacements.
The sampled momentum contributes only a unit-modulus phase. -/
theorem uvTaggedPlaneLink_weightedMass_le_of_control
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {κ s Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = 2*s)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (i : Fin G.modes) :
    let P := sourceFastSetup S.family S.member
    let f (x : Pt) := ‖uvTaggedPlaneLink G S O i x‖ * jetKernelOneStepLineWeight κ s x
    Summable f ∧ (∑' x, f x) ≤ 4*Ci*P.s0.val := by
  intro P f
  let w := (G.grid i).1
  let a := uvResidualDiagonalPlaneLink P O w
  let mass (z : Option (Fin 2) × Pt) := ‖a z‖ * jetKernelOneStepLineWeight κ s z.2
  obtain ⟨hm, hB⟩ := uvResidualDiagonalPlaneLink_weightedMass_le_of_control P O C hscale hpar w
  change Summable mass at hm
  change (∑' z, mass z) ≤ _ at hB
  have hmass (x : Pt) : f x ≤ ∑ b : Option (Fin 2), mass (b,x) := by
    unfold f uvTaggedPlaneLink
    simp only [norm_neg, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, mul_zero,
      sub_zero, Real.exp_zero, mul_one, mass, a, uvResidualDiagonalPlaneLink]
    rw [← Finset.sum_mul, vacuumPlanarSpatial_sectionDiagonal_zero]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    simpa only [norm_mul, P, w] using
      (norm_sum_le Finset.univ fun b : Option (Fin 2) =>
        lastMode_compensatingJetCoefficient P w b *
          (sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value
            ((jetBlackLabel w, JetMultiIndex.zero), x)
            ((jetWhiteLabel w, b.elim JetMultiIndex.zero JetMultiIndex.unit), 0))
  let m (x : Pt) := ∑ b : Option (Fin 2), mass (b,x)
  have hms : Summable m := by
    have h := ((summable_prod_of_nonneg
      (f := fun z : Pt × Option (Fin 2) => mass z.swap)
      (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).mp hm.prod_symm).2
    exact h.congr fun x => tsum_fintype (f := fun b : Option (Fin 2) => mass (b,x))
  have hf := hms.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hmass
  refine ⟨hf, (hf.tsum_le_tsum hmass hms).trans ?_⟩
  have he : (∑' x, m x) = ∑' z, mass z := by
    calc
      _ = ∑' z : Pt × Option (Fin 2), mass z.swap := by
        rw [hm.prod_symm.tsum_prod]
        apply tsum_congr
        intro x
        exact (tsum_fintype (f := fun b : Option (Fin 2) => mass (b,x))).symm
      _ = _ := (Equiv.prodComm Pt (Option (Fin 2))).tsum_eq mass
  exact he.le.trans hB

/-- The sampled reciprocal on the compensator disc is an absolutely
convergent sum of the original relative paths. Each link retains the
spatial weight of its displacement. The same bound covers all modes. -/
theorem uvTaggedImageDenominator_hasSum_weightedPaths_of_control
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = 2*s)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4*Ci*(sourceFastSetup S.family S.member).s0.val ≤ 1/2)
    (i : Fin G.modes) (z : ℂ) (hz : ‖z‖ ≤ 3/2) :
    let I := Σ n : ℕ, Fin n → Pt
    let row (a : I) := z^a.1 * ∏ j, uvTaggedPlaneLink G S O i (a.2 j)
    let mass (a : I) := ‖row a‖ * ∏ j, jetKernelOneStepLineWeight κ s (a.2 j)
    Summable mass ∧ (∑' a, mass a) ≤ 4 ∧
      HasSum row (uvTaggedImageDenominator G S O z i)⁻¹ := by
  intro I row mass
  let f (x : Pt) := ‖z‖ * (‖uvTaggedPlaneLink G S O i x‖ * jetKernelOneStepLineWeight κ s x)
  have hweight (x : Pt) : 0 ≤ ‖uvTaggedPlaneLink G S O i x‖ * jetKernelOneStepLineWeight κ s x :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hf₀ (x : Pt) : 0 ≤ f x := mul_nonneg (norm_nonneg _) (hweight x)
  obtain ⟨hs, hB⟩ := uvTaggedPlaneLink_weightedMass_le_of_control G S O C hscale hpar i
  have hf : Summable f := hs.mul_left _
  let q := ∑' x, f x
  have hq₀ : 0 ≤ q := tsum_nonneg hf₀
  have hq : q ≤ 3/4 := by
    dsimp only [q, f]
    rw [tsum_mul_left]
    exact (mul_le_mul hz (hB.trans hsmall) (tsum_nonneg hweight)
      (by norm_num)).trans (by norm_num)
  have hq₁ : q < 1 := hq.trans_lt (by norm_num)
  have hprod (n : ℕ) (x : Fin n → Pt) : mass ⟨n,x⟩ = ∏ j, f (x j) := by
    simp only [mass, row, f, norm_mul, norm_pow, norm_prod, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have hfin n := Interface.interfaceGas_tsum_finPi_prod n (fun _ => Pt)
    (fun _ => f) (fun _ => hf.congr fun x => (Real.norm_of_nonneg (hf₀ x)).symm)
  have hm (a : I) : 0 ≤ mass a := by
    rw [hprod a.1 a.2]
    exact Finset.prod_nonneg fun _ _ => hf₀ _
  have hsum (n : ℕ) : (∑' x : Fin n → Pt, mass ⟨n,x⟩) = q^n := by
    simp_rw [hprod]
    rw [(hfin n).2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hms : Summable mass := by
    apply (summable_sigma_of_nonneg hm).mpr
    refine ⟨fun n => (hfin n).1.congr fun x => ?_, ?_⟩
    · rw [hprod, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => hf₀ _)]
    · simpa only [hsum] using summable_geometric_of_lt_one hq₀ hq₁
  refine ⟨hms, ?_, ?_⟩
  · rw [hms.tsum_sigma]
    simp_rw [hsum]
    rw [tsum_geometric_of_lt_one hq₀ hq₁, ← one_div]
    exact (div_le_iff₀ (sub_pos.mpr hq₁)).mpr (by linarith)
  · let a := physicalTorusUVIntegratedDiagonal G O 0 i *
        witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
          (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    have hw (x : Pt) : 1 ≤ jetKernelOneStepLineWeight κ s x :=
      Real.one_le_exp (mul_nonneg C.kappa_nonneg (Real.sqrt_nonneg _))
    have hdom (b : I) : ‖row b‖ ≤ mass b :=
      le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun _ _ => hw _)
    have habs := hms.of_nonneg_of_le (fun b => norm_nonneg (row b)) hdom
    have hlink : HasSum (uvTaggedPlaneLink G S O i) (-a) := by
      obtain ⟨_, hsum⟩ := physicalT3_uvCorrectionLine_hasSum_sampled G S O hO hM i
      have hf : physicalTorusUVJetFactor G S O 0 i - 1 = a := by
        simp only [physicalTorusUVJetFactor, a, add_sub_cancel_left]
      rw [← hf]
      exact hsum.neg.congr_fun fun _ => rfl
    have ht : ‖z * (-a)‖ ≤ q := by
      rw [norm_mul]
      dsimp only [q, f]
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
      have hnorm := hs.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun x => le_mul_of_one_le_right (norm_nonneg _) (hw x))
      rw [← hlink.tsum_eq]
      exact (norm_tsum_le_tsum_norm hnorm).trans
        (hnorm.tsum_le_tsum (fun x => le_mul_of_one_le_right (norm_nonneg _) (hw x)) hs)
    have horders (n : ℕ) := (uvTaggedImagePower_hasSum_planeLinks_of_memberReserves G S O hO hM i n).2.mul_left (z^n)
    apply habs.of_norm.hasSum_iff.mpr
    rw [habs.of_norm.tsum_sigma]
    have he (n : ℕ) : (∑' x : Fin n → Pt, row ⟨n,x⟩) = (z * (-a))^n := by
      rw [mul_pow]
      exact (horders n).tsum_eq
    simp_rw [he]
    rw [(hasSum_geometric_of_norm_lt_one (ht.trans_lt hq₁)).tsum_eq]
    congr 1
    unfold a uvTaggedImageDenominator
    ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

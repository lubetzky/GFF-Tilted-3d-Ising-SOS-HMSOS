-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPair
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquetteClass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Quartic preparation on the mixed unary contour address -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- In the mixed two-pair sector with quadratic output, the top-generated
quartic is prepared on its actual address. On the receiving shell's
active tests its local subtraction has zero fast response. The divisor
is the incoming quartic divisor, as in (6.46). -/
theorem printedPreparedContour_mixedTwoPair_normalize_quadratic (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (j : PrintedPreparedBareUnarySector e 1)
        (i : PrintedPreparedContourReceivingOnePair 0) (q : Probe 2 2),
        let R := printedPreparedShellOneSeed D a z
        let K := (printedPreparedTopOutput D a).term (.inr (.inl (j.val, e)))
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let φ := preparedParentCellProbe D q
        (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inr (.inl (j.val, e))))).lowForm 0 φ =
          rescaleEven z 1 * (JetKernel.oneStepCanonicalSelf g i.val K).lowForm 0 φ := by
  obtain ⟨cap₁, bMin, hcap₁, hbMin, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨_, cap₂, _, hcap₂, hJ⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, cap₃, _, _, hcap₃, hShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  let b := max bMin (32 * Real.sqrt (2 * cΓ) + 1)
  have hb : 1 ≤ b := hbMin.trans (le_max_left _ _)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 := by
    rw [norm_one, mul_one]
    have ha : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7 / 8 := by
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow, ← one_div,
        div_le_iff₀ (by positivity)]
      have h : (8 / 7 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
      linarith
    have hx : 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hb₀]
      have h : 32 * Real.sqrt (2 * cΓ) + 1 ≤ b := le_max_right _ _
      linarith
    linarith
  let κ := min (cap₁ / 2) (min cap₂ cap₃)
  let k := Real.sqrt 2 * κ
  have hκ : 0 < κ := lt_min (by positivity) (lt_min hcap₂ hcap₃)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkk : k ≤ κ * 2 := by
    exact (mul_le_mul_of_nonneg_right (show Real.sqrt 2 ≤ 2 by norm_num) hκ.le).trans_eq (mul_comm _ _)
  have hκk : κ ≤ k := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ Real.sqrt 2 by norm_num) hκ.le
  have hk₁ : k ≤ cap₁ := by
    have h : κ ≤ cap₁ / 2 := min_le_left _ _
    linarith
  obtain ⟨A, r, _, hr, hseed⟩ := hseed k b hk hk₁ (le_max_left _ _)
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz e j i q R K s g φ
  let U := R.term (.inr (.inl (j.val, e)))
  let V := K.normalize (1 + (z : ℂ))
  let t := infraredScale D 1
  let h := preparedParentCellFiniteHistory s
  let wJ := -(2 * (V.localReadout t).quartic)
  let J := preparedParentPrintedQuarticKernel D 1 wJ
  let C := chartTwoStartUnitCandidate D
  let ζ : ℂ := 1 + KernelChart.z h
  have hZ : KernelChart.z h = (z : ℂ) := rfl
  have hguard : ‖KernelChart.z h‖ ≤ 1 / 2 := by
    rw [hZ, Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans (by norm_num)
  have hζ : ζ ≠ 0 := GMT17NativeShell.one_add_ne_zero_of_small hguard
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  obtain ⟨S⟩ := hShell hκ.le ((min_le_right _ _).trans (min_le_right _ _))
    (by decide : 1 ≤ 1) h hguard
  have G := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [C.rescale_oldUnitPair h hζ] at G
  have hrate : κ ≤ κ * Real.sqrt (Real.sqrt 2) := by
    have hs : 1 ≤ Real.sqrt (Real.sqrt 2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hκ.le
  let G' := G.lowerRate hκ.le hrate
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have htop : 0 < infraredScale D 0 := div_pos D.dStar.property (by positivity)
  have hhalf : infraredScale D 0 / 2 = t := by simp [infraredScale, t]
  have hseed' := hseed a z ha hz
  have hV : V.FiniteAt k b t := by
    have hh := wickJoinedNormAt_half_le_reweight_pretrim V k b (infraredScale D 0) hk.le htop
    rw [hhalf] at hh
    exact (wickNormAt_le_joinedNormAt V k b t hk.le ht.le).trans_lt
      (hh.trans_lt (hseed'.1 (.inr (.inl (j.val, e)))))
  have hN : (∑' i, wickJoinedNormAt (R.term i) k b t) < ⊤ :=
    hseed'.2.2.trans_lt ENNReal.ofReal_lt_top
  have hU : U.FiniteAt κ b t :=
    (U.normAt_le_of_spatialWeight_le (ρ := b) ht.le hκk).trans_lt
      ((wickNormAt_le_joinedNormAt U k b t hk.le ht.le).trans_lt
        ((ENNReal.le_tsum (f := fun i => wickJoinedNormAt (R.term i) k b t)
          (.inr (.inl (j.val, e)))).trans_lt hN))
  have hV' : V.FiniteAt κ b t :=
    (V.normAt_le_of_spatialWeight_le (ρ := b) ht.le hκk).trans_lt hV
  have hJ' : J.FiniteAt κ b t :=
    (hJ D 1 le_rfl κ b ((min_le_right _ _).trans (min_le_left _ _)) _).trans_lt ENNReal.ofReal_lt_top
  have hL : (V.add J).FiniteAt κ b t :=
    (JetKernel.add_normAt_le V J κ b t ht.le).trans_lt (ENNReal.add_lt_top.mpr ⟨hV', hJ'⟩)
  have hClass : (quarticPart U).LowEquivalent (chartCellSamplingRadius D 1)
      (quarticPart (V.add J)) := inheritedPlaquette_prepared_quartic_class D hκ hb V hV hJ'
  let i' : PrintedPreparedPlaquetteOnePair := i
  have hreplace := chartInner_onePair_quarticClass D le_rfl h (hguard.trans_lt (by norm_num))
    hb₀ G' U (V.add J) hU hL hClass i' q
  have hdrop := chartInner_self_dropLocal D le_rfl h hguard hb₀ G' hreserve V hV' wJ hJ' i.val q
  exact hreplace.trans (hdrop.trans (onePair_normalize_lowForm g K z i' φ))

/-- The exact mixed-path comparison reduces to the raw
composition of the actual top and positive-shell pairings. The receiving
subtraction has already been accounted for in this reduction. -/
theorem printedPreparedContour_mixedTwoPairComparison_iff_raw (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ) (q : Probe 2 (2 * (d + 1))),
        let O := printedPreparedTopOutput D a
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
        let M := contractFastChildren 1 z
          (fun _ : Fin 1 => (P.filter (fun N => N.1 == d + 1)).flatMap (prepareWord z))
        PrintedPreparedContourMixedTwoPairComparison D a w z e d q ↔
          rescaleEven z (d + 1) *
            (∑ j : PrintedPreparedBareUnarySector e (d + 1),
              ∑ i : PrintedPreparedContourReceivingOnePair d,
                (JetKernel.oneStepCanonicalSelf g i.val (O.term (.inr (.inl (j.val, e))))).lowForm
                  (2 * d) (preparedParentCellProbe D q)) =
            printedPreparedFibreFactor (2 * (d + 1)) *
              ∑ γ : Fin (2 * (d + 1)) → Fin 4,
                torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ) := by
  obtain ⟨r, hr, HQ⟩ := printedPreparedContour_mixedTwoPair_normalize_quadratic D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz e d q O s g P M
  have h (j : PrintedPreparedBareUnarySector e (d + 1))
      (i : PrintedPreparedContourReceivingOnePair d) :
      (JetKernel.oneStepCanonicalSelf g i.val
        ((printedPreparedShellOneSeed D a z).term (.inr (.inl (j.val, e))))).lowForm
          (2 * d) (preparedParentCellProbe D q) =
        rescaleEven z (d + 1) *
          (JetKernel.oneStepCanonicalSelf g i.val (O.term (.inr (.inl (j.val, e))))).lowForm
            (2 * d) (preparedParentCellProbe D q) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact HQ a w z ha hz e j i q
    · exact printedPreparedContour_mixedTwoPair_normalize_of_pos D a z e d hd g q j i
  let A (j : PrintedPreparedBareUnarySector e (d + 1)) (i : PrintedPreparedContourReceivingOnePair d) :=
    (JetKernel.oneStepCanonicalSelf g i.val
      ((printedPreparedShellOneSeed D a z).term (.inr (.inl (j.val, e))))).lowForm
      (2 * d) (preparedParentCellProbe D q)
  let B (j : PrintedPreparedBareUnarySector e (d + 1)) (i : PrintedPreparedContourReceivingOnePair d) :=
    (JetKernel.oneStepCanonicalSelf g i.val (O.term (.inr (.inl (j.val, e))))).lowForm
      (2 * d) (preparedParentCellProbe D q)
  let W := printedPreparedFibreFactor (2 * (d + 1)) *
    ∑ γ : Fin (2 * (d + 1)) → Fin 4, torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ)
  change (∑ j, ∑ i, A j i) = W ↔ rescaleEven z (d + 1) * (∑ j, ∑ i, B j i) = W
  have hsum : (∑ j, ∑ i, A j i) = rescaleEven z (d + 1) * (∑ j, ∑ i, B j i) := by
    calc
      _ = ∑ j, ∑ i, rescaleEven z (d + 1) * B j i :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h j i
      _ = _ := by simp only [← Finset.mul_sum]
  rw [hsum]

end TiltedIsing.Impl.Reference.GMT17Printed

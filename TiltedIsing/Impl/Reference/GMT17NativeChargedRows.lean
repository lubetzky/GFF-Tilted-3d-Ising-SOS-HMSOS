-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeLineMajorant
public import TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import TiltedIsing.Impl.Reference.GMT17NativeTwoBlockSites
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic

/-! # Charged site rows of the native covariance

A row on the antiperiodic torus has the same absolute entries after
translation to the origin and selection of one centered lift per site.
The first spatial moment is measured with those centered displacements.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG SiteCluster
open scoped ENNReal

/-- The coordinates of a native fast generator are its site and Majorana flavor. -/
noncomputable def nativeFastSiteEquiv (n : ℕ) : Site n × Fin 4 ≃ Fin (2 * pairCount n) :=
  Equiv.ofBijective (fun a => ⟨(fieldIndex a.1 a.2).val, inPhi_fieldIndex n a.1 a.2⟩) (by
    constructor
    · intro a b h
      have h' : internalIndex n a.1 a.2 = internalIndex n b.1 b.2 := by
        apply Fin.ext
        exact congrArg (· + 2 * pairCount n) (congrArg (fun i : Fin (2 * pairCount n) => i.val) h)
      have hleg := congrArg (internalLeg n) h'
      rw [internalLeg_internalIndex, internalLeg_internalIndex] at hleg
      have hs := congrArg (fun x : Leg => reduceSite n x.1) hleg
      simp only [reduceSite_lift] at hs
      exact Prod.ext hs (congrArg (fun x : Leg => x.2) hleg)
    · intro i
      obtain ⟨x, γ, h⟩ := exists_fieldIndex_of_inPhi n (slowIndex (pairCount n) i)
        (slowIndex_phi _ _)
      exact ⟨(x, γ), Fin.ext (congrArg (fun i : Fin (4 * pairCount n) => i.val) h)⟩)

theorem nativeFastSiteEquiv_val (n : ℕ) (x : Site n) (a : Fin 4) :
    (nativeFastSiteEquiv n (x, a)).val = (fieldIndex x a).val := by
  unfold nativeFastSiteEquiv
  rfl

/-- The charged matrix in its position and flavor coordinates. -/
theorem nativeChargedCovariance_site (n : ℕ) (C : Leg → Leg → ℂ) (x y : Site n × Fin 4) :
    nativeChargedCovariance n C (nativeFastSiteEquiv n x) (nativeFastSiteEquiv n y) =
      C (liftSite x.1, x.2) (liftSite y.1, y.2) / 2 := by
  change C (internalLeg n (internalIndex n x.1 x.2))
    (internalLeg n (internalIndex n y.1 y.2)) / 2 = _
  rw [internalLeg_internalIndex, internalLeg_internalIndex]

/-- A unique centered lift used to sum absolute covariance rows. -/
@[expose] def centeredSiteLift {n : ℕ} (x : Site n) : Position := (x.1.valMinAbs, x.2.valMinAbs)

theorem reduceSite_centeredSiteLift (n : ℕ) (x : Site n) :
    reduceSite n (centeredSiteLift x) = x :=
  Prod.ext (ZMod.coe_valMinAbs x.1) (ZMod.coe_valMinAbs x.2)

theorem centeredSiteLift_mem_relativePositions (n : ℕ) (x : Site n) :
    centeredSiteLift x ∈ relativePositions n := by
  have hL : ((side n : ℕ) : ℤ) = 2 * ((n : ℤ) + 2) := by simp [side]
  have hb (a : ZMod (side n)) : a.valMinAbs ∈ Finset.Icc (-((n : ℤ) + 2)) (n + 2) := by
    have h := ZMod.valMinAbs_mem_Ioc a
    rw [hL] at h
    exact Finset.mem_Icc.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  exact Finset.mem_product.mpr ⟨hb x.1, hb x.2⟩

private theorem norm_covariance_reduce_right (n j : ℕ) (z : ℂ) (a b : Leg) :
    ‖finiteCovariance n j z a b‖ =
      ‖finiteCovariance n j z a (liftSite (reduceSite n b.1), b.2)‖ := by
  obtain ⟨x, c⟩ := b
  conv_lhs => rw [← liftSite_reduce_add_period n x]
  rw [finiteCovariance_add_period_right n j z a (liftSite (reduceSite n x), c), norm_mul]
  have hs (q : Position) : ‖windingSign q‖ = 1 := by
    unfold windingSign
    split_ifs <;> simp
  rw [hs, one_mul]

private theorem norm_covariance_centered (n j : ℕ) (z : ℂ) (x y : Site n) (a b : Fin 4) :
    ‖finiteCovariance n j z (liftSite x, a) (liftSite y, b)‖ =
      ‖finiteCovariance n j z (0, a) (-centeredSiteLift (x - y), b)‖ := by
  rw [← finiteCovariance_translate n j z (liftSite x, a) (liftSite y, b) (-liftSite x)]
  simp only [add_neg_cancel]
  rw [norm_covariance_reduce_right, norm_covariance_reduce_right n j z
    (0, a) (-centeredSiteLift (x - y), b)]
  have hr : reduceSite n (liftSite y + -liftSite x) =
      reduceSite n (-centeredSiteLift (x - y)) := by
    have hadd (s t : Position) : reduceSite n (s + t) = reduceSite n s + reduceSite n t := by
      apply Prod.ext <;> simp [reduceSite]
    have hneg (t : Position) : reduceSite n (-t) = -reduceSite n t := by
      apply Prod.ext <;> simp [reduceSite]
    rw [hadd, hneg, hneg, reduceSite_lift, reduceSite_lift, reduceSite_centeredSiteLift, neg_sub]
    exact (sub_eq_add_neg y x).symm
  rw [hr]

/-- A first-moment bound for the actual charged covariance, uniformly in
the period and the compact ratio disc at a fixed scale. -/
theorem nativeChargedCovariance_firstMoment_bound (j : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ → ∀ (x : Site n) (a : Fin 4),
      (∑ y : Site n, ∑ b : Fin 4,
        (1 + ‖realPosition (centeredSiteLift (x - y))‖) *
          ‖nativeChargedCovariance n (finiteCovariance n j z)
            (nativeFastSiteEquiv n (x, a)) (nativeFastSiteEquiv n (y, b))‖) ≤ B := by
  classical
  obtain ⟨M, hM, hM₀, hbound⟩ := covariance_firstMoment_common_majorant j hρ₀ hρ₁
  refine ⟨4 * (∑' r, M r), mul_nonneg (by norm_num) (tsum_nonneg hM₀), ?_⟩
  intro n z hz x a
  let f (y : Site n) := centeredSiteLift (x - y)
  have hf : Function.Injective f := by
    intro y y' h
    have h' := congrArg (reduceSite n) h
    simp only [f, reduceSite_centeredSiteLift] at h'
    exact sub_right_injective h'
  have hmass : (∑ y : Site n, M (f y)) ≤ ∑' r, M r := by
    calc
      _ = ∑ r ∈ Finset.univ.image f, M r := (Finset.sum_image (f := M) hf.injOn).symm
      _ ≤ _ := hM.sum_le_tsum _ fun r _ => hM₀ r
  calc
    _ ≤ ∑ y : Site n, ∑ _b : Fin 4, M (f y) := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ => ?_
      rw [nativeChargedCovariance_site, norm_div, norm_covariance_centered]
      have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [htwo]
      refine (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by norm_num))
        (by positivity)).trans ?_
      exact (hbound z hz a b (f y)).2 n (centeredSiteLift_mem_relativePositions n _)
    _ = 4 * ∑ y : Site n, M (f y) := by simp [Finset.mul_sum, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by norm_num)

private theorem sum_genSite {d : ℕ} (f : Fin d → ℝ≥0∞) :
    (∑ g : Fin (2 * d), f (genSite g)) = 2 * ∑ s : Fin d, f s := by
  let e := finCongr (two_mul d)
  calc
    _ = ∑ g : Fin (d + d), f (genSite (e.symm g)) := Fintype.sum_equiv e _ _ (by simp)
    _ = _ := by
      rw [Fin.sum_univ_add]
      have hl (s : Fin d) : genSite (e.symm (Fin.castAdd d s)) = s := by
        simp [e, genSite, s.isLt]
      have hr (s : Fin d) : genSite (e.symm (Fin.natAdd d s)) = s := by
        apply Fin.ext
        simp [e, genSite]
      simp only [hl, hr, two_mul]

/-- The first displacement moment on two charged generator labels. -/
@[expose] noncomputable def nativeCenteredEdgeMoment (n : ℕ) (g h : Fin (2 * (2 * pairCount n))) : ℝ :=
  1 + ‖realPosition (centeredSiteLift (((nativeFastSiteEquiv n).symm (genSite g)).1 -
    ((nativeFastSiteEquiv n).symm (genSite h)).1))‖

/-- The symmetrized first-moment tree-line row used by the native connected sum. -/
theorem nativeChargedCovariance_genMoment_bound (j : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ →
      ∀ g : Fin (2 * (2 * pairCount n)),
        (∑' g', 2 * genKernel (nativeChargedCovariance n (finiteCovariance n j z)) g g' *
          ENNReal.ofReal (nativeCenteredEdgeMoment n g g')) ≤ ENNReal.ofReal G := by
  classical
  obtain ⟨B, hB, hrow⟩ := nativeChargedCovariance_firstMoment_bound j hρ₀ hρ₁
  refine ⟨8 * B, by positivity, ?_⟩
  intro n z hz g
  let C := nativeChargedCovariance n (finiteCovariance n j z)
  let e := nativeFastSiteEquiv n
  let x := e.symm (genSite g)
  let w (s : Fin (2 * pairCount n)) :=
    1 + ‖realPosition (centeredSiteLift (x.1 - (e.symm s).1))‖
  have hw (s) : 0 ≤ w s := by dsimp only [w]; positivity
  have hskew (s t) : C t s = -C s t := by
    simp only [C, nativeChargedCovariance, Matrix.of_apply, finiteCovariance_skew n j z
      (internalLeg n (fastIndex (pairCount n) s)) (internalLeg n (fastIndex (pairCount n) t)), neg_div]
  let f (s : Fin (2 * pairCount n)) := w s * ‖C (genSite g) s‖
  have hf (s) : 0 ≤ f s := mul_nonneg (hw s) (norm_nonneg _)
  have hmass : (∑ s, f s) ≤ B := by
    calc
      _ = ∑ a : Site n × Fin 4, f (e a) :=
        (Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)).symm
      _ = ∑ y : Site n, ∑ b : Fin 4,
          (1 + ‖realPosition (centeredSiteLift (x.1 - y))‖) * ‖C (e x) (e (y, b))‖ := by
        rw [Fintype.sum_prod_type]
        simp only [f, w, Equiv.symm_apply_apply, show e x = genSite g from e.apply_symm_apply _]
      _ ≤ B := hrow n z hz x.1 x.2
  rw [tsum_fintype]
  have hterm (g' : Fin (2 * (2 * pairCount n))) :
      2 * genKernel C g g' * ENNReal.ofReal (w (genSite g')) =
        4 * ENNReal.ofReal (f (genSite g')) := by
    simp only [genKernel, hskew (genSite g) (genSite g'), norm_neg, f]
    rw [← two_mul ‖C (genSite g) (genSite g')‖, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, mul_assoc,
      mul_comm (ENNReal.ofReal ‖C _ _‖), ← ENNReal.ofReal_mul (hw _)]
  change (∑ g', 2 * genKernel C g g' * ENNReal.ofReal (w (genSite g'))) ≤ _
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_genSite (fun s => ENNReal.ofReal (f s)), ← mul_assoc,
    ← ENNReal.ofReal_sum_of_nonneg (fun s _ => hf s)]
  have h8 : (4 : ℝ≥0∞) * 2 = 8 := by exact_mod_cast (show (4 : ℕ) * 2 = 8 by decide)
  rw [h8]
  exact (mul_le_mul' (le_refl (8 : ℝ≥0∞)) (ENNReal.ofReal_le_ofReal hmass)).trans_eq (by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)])

/-- The unweighted row bound for the vacuum series. -/
theorem nativeChargedCovariance_row_bound (j : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ →
      ∀ g : Fin (2 * (2 * pairCount n)), (∑' g', 2 * genKernel
        (nativeChargedCovariance n (finiteCovariance n j z)) g g') ≤ ENNReal.ofReal G := by
  obtain ⟨G, hG, h⟩ := nativeChargedCovariance_genMoment_bound j hρ₀ hρ₁
  refine ⟨G, hG, fun n z hz g => ?_⟩
  refine (ENNReal.tsum_le_tsum fun g' => ?_).trans (h n z hz g)
  apply le_mul_of_one_le_right'
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))

end TiltedIsing.Impl.Reference.GMT17Native

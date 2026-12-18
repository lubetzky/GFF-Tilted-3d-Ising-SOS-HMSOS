-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTreeMoment
import TiltedIsing.Impl.Reference.GMT17NativeLinePower
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import TiltedIsing.Impl.Reference.GMT17NativeChargedGram
import all TiltedIsing.Impl.Reference.GMT17NativeFixedWordLimit
import Mathlib.Tactic

/-! # Uniform spatial moments for the support trees of a native shell

The Gram bound is taken before the period limit at fixed words. The
spatial moment is charged only to the vertex supports and the selected
tree edges. In particular the reserve in the degree is independent of
the insertion count and the incoming ratio in the half-disc.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical Filter TiltedIsing.Impl.RG
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

private theorem finiteCovariance_lifted_gram (j : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ →
      ∃ u v : Leg → CorrectGramSpace,
        (∀ a b, finiteCovariance n j z a b / 2 = ⟪u a, v b⟫_ℂ) ∧
        (∀ a, ‖u a‖ ≤ γ) ∧ (∀ b, ‖v b‖ ≤ γ) := by
  obtain ⟨γ, hγ, hgram⟩ := nativeChargedCovariance_gram j hρ
  refine ⟨γ, hγ, fun n z hz => ?_⟩
  obtain ⟨u, v, hg, hu, hv⟩ := hgram n z hz
  let f (a : Leg) := nativeFastSiteEquiv n (reduceSite n a.1, a.2)
  have hn (x : Position) : ‖seamSign n x‖ = 1 := by unfold seamSign; split <;> simp
  have hc (x : Position) : conj (seamSign n x) = seamSign n x := by
    unfold seamSign
    split <;> simp
  refine ⟨fun a => seamSign n a.1 • u (f a), fun b => seamSign n b.1 • v (f b),
    ?_, fun a => ?_, fun b => ?_⟩
  · intro a b
    rw [inner_smul_left, inner_smul_right, hc, ← hg, show f a =
      nativeFastSiteEquiv n (reduceSite n a.1, a.2) from rfl,
      show f b = nativeFastSiteEquiv n (reduceSite n b.1, b.2) from rfl,
      nativeChargedCovariance_site, ← finiteCovariance_restore_lifts n j z a b]
    ring
  · rw [norm_smul, hn, one_mul]
    exact hu (f a)
  · rw [norm_smul, hn, one_mul]
    exact hv (f b)

private theorem planeConnectedPfaffian_tendsto {s m : ℕ} (j : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg) :
    Tendsto (fun n : ℕ => planeConnectedPfaffian (finiteCovariance n j z) D w) atTop
      (𝓝 (planeConnectedPfaffian (planeCovariance j z) D w)) := by
  simp only [planeConnectedPfaffian]
  apply tendsto_finsetSum
  intro P _
  apply Tendsto.const_mul
  apply planePfaffian_tendsto
  intro b _ c _
  by_cases h : P.part b.1 = P.part c.1
  · simp only [ite_eq_left h]
    exact finiteCovariance_tendsto_plane j hz _ _
  · simp only [ite_eq_right h]
    exact tendsto_const_nhds

/-- Divide the symmetric line envelope by the spatial moment spent
on that edge. The factor two compensates for the half-line Gram representation. -/
private noncomputable def momentLine (p : ℕ) (M : Position → ℝ) (a b : Leg) : ℝ≥0∞ :=
  ENNReal.ofReal ((M (a.1 - b.1) + M (b.1 - a.1)) /
    (2 * (1 + ‖realPosition (a.1 - b.1)‖) ^ p))

private theorem momentLine_symm (p : ℕ) (M : Position → ℝ) (a b : Leg) :
    momentLine p M a b = momentLine p M b a := by
  rw [momentLine, momentLine, add_comm]
  have h : dist (realPosition a.1) (realPosition b.1) =
      dist (realPosition b.1) (realPosition a.1) := dist_comm _ _
  rw [planeTopDist_eq a b, planeTopDist_eq b a] at h
  rw [h]

private theorem momentLine_mul_weight (p : ℕ) (M : Position → ℝ)
    (hM : ∀ x, 0 ≤ M x) (a b : Leg) :
    2 * momentLine p M a b * ENNReal.ofReal ((1 + ‖realPosition (a.1 - b.1)‖) ^ p) =
      ENNReal.ofReal (M (a.1 - b.1) + M (b.1 - a.1)) := by
  let W := (1 + ‖realPosition (a.1 - b.1)‖) ^ p
  let L := M (a.1 - b.1) + M (b.1 - a.1)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hL : 0 ≤ L := add_nonneg (hM _) (hM _)
  change 2 * ENNReal.ofReal (L / (2 * W)) * ENNReal.ofReal W = ENNReal.ofReal L
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (div_nonneg hL (by positivity)))]
  congr 1
  field_simp [hW.ne']

/-- The connected Pfaffian at any fixed native shell, including the
dressed first inner shell, has a uniform degree reserve and a summable
line envelope after the full support moment of order `p` is paid.
The input point words are injective within each insertion. This is the
support-tree bound used on distinct ordered legs. -/
theorem planeConnectedPfaffian_powerMoment_tree_bound (j p : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ (z : ℂ), ‖z‖ ≤ ρ →
      ∀ {s m : ℕ} (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg),
        Function.Injective (fun a : PlaneSlot D.degree => (a.1, planeDatumLeg D w a)) →
        let S (i : Fin (s + 1)) :=
          Finset.univ.image fun k : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, k⟩
        ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance j z) D w‖ *
            ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S) ^ p) ≤
          ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
            (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i) ^ p)) *
            ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
              ∏ k : Fin s, firstTreeSupportEdge
                (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
                (S (firstTreeLabelledParent T k)) (S k.succ) := by
  obtain ⟨γ, _, hgram⟩ := finiteCovariance_lifted_gram j hρ₁
  obtain ⟨M, hM, hM₀, hline⟩ := covariance_powerMoment_common_majorant j p hρ₀ hρ₁
  refine ⟨2 * max 1 γ, by linarith [le_max_left (1 : ℝ) γ], M, hM, hM₀,
    fun z hz {s m} D w hinj => ?_⟩
  let S (i : Fin (s + 1)) :=
    Finset.univ.image fun k : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, k⟩
  let L := planeDatumLeg D w
  let N := Fintype.card (PlaneSlot D.degree)
  let index : PlaneSlot D.degree ≃ Fin N := Fintype.equivFin _
  let k (x y : Leg) := 2 * momentLine p M x y
  let ω (x y : Leg) := ENNReal.ofReal ((1 + ‖realPosition (x.1 - y.1)‖) ^ p)
  let A := ∏ i, ENNReal.ofReal (planeTopSupportMoment (S i) ^ p)
  let B := ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S) ^ p)
  let R := ENNReal.ofReal ((2 * max 1 γ) ^ N)
  have hclose : ∀ᶠ n : ℕ in atTop, ∀ b c : PlaneSlot D.degree,
      (L b).1 - (L c).1 ∈ relativePositions n := by
    exact eventually_all.mpr fun b => eventually_all.mpr fun c =>
      (relativePositions_eventually_interior ((L b).1 - (L c).1)).mono fun _ h => h.1
  have hp : ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance j z) D w‖ ≤
      R * ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
        ∏ i : Fin s, firstTreeSupportEdge k (S (firstTreeLabelledParent T i)) (S i.succ) := by
    apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (planeConnectedPfaffian_tendsto j (hz.trans_lt hρ₁) D w).norm)
    filter_upwards [hclose] with n hn
    obtain ⟨u, v, huv, hu, hv⟩ := hgram n z hz
    refine planeConnectedPfaffian_norm_le_tree_of_gram D w index _
      (fun a b => finiteCovariance_skew n j z b a) u v γ huv hu hv
      (momentLine p M) (momentLine_symm p M) ?_ hinj
    intro b c
    let x := (L b).1 - (L c).1
    have he : finiteCovariance n j z (0, (L b).2) (-x, (L c).2) =
        finiteCovariance n j z (L b) (L c) := by
      simp only [finiteCovariance, sub_neg_eq_add, zero_add, x]
    have hc := (hline z hz (L b).2 (L c).2 x).2 n (hn b c)
    rw [he] at hc
    unfold momentLine
    apply ENNReal.ofReal_le_ofReal
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (le_div_iff₀ (by positivity)).mpr (calc
      _ = (1 + ‖realPosition x‖) ^ p * ‖finiteCovariance n j z (L b) (L c)‖ := by
        dsimp only [x, L]
        ring
      _ ≤ _ := hc.trans (le_add_of_nonneg_right (hM₀ _)))
  have hg (T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin s → Leg) (hx : ∀ i, x i ∈ S (firstTreeLabelledParent T i))
      (hy : ∀ i, y i ∈ S i.succ) : B ≤ A * ∏ i, ω (x i) (y i) := by
    unfold B A ω
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold planeTopSupportMoment; positivity),
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), ← ENNReal.ofReal_mul (by
        exact Finset.prod_nonneg fun _ _ => pow_nonneg (by unfold planeTopSupportMoment; positivity) _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by unfold planeTopSupportMoment; positivity)
      (planeTopSupportMoment_glue S T x y hx hy) _
  have hm := SiteCluster.treeSum_mul_le_of_glue S k ω B A hg
  change _ * B ≤ R * A * _
  calc
    _ ≤ (R * ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
        ∏ i : Fin s, firstTreeSupportEdge k (S (firstTreeLabelledParent T i)) (S i.succ)) * B :=
      mul_le_mul' hp le_rfl
    _ = R * (B * ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
        ∏ i : Fin s, firstTreeSupportEdge k (S (firstTreeLabelledParent T i)) (S i.succ)) := by
      ac_rfl
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (by simpa only [k, ω, momentLine_mul_weight p M hM₀] using hm)

end TiltedIsing.Impl.Reference.GMT17Native

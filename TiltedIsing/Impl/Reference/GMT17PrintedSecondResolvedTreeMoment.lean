-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondFastTreeBound
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeMoment
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeMoment
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.Tactic

/-! # Moment bounds on complete resolved second-shell contractions -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical Filter TiltedIsing.Impl.RG
open scoped ENNReal Topology InnerProductSpace

/-- The connected Pfaffian at any fixed native shell, including the
dressed first inner shell, has a uniform degree reserve and a summable
line envelope after the full support moment of order `p` is paid.
The prepared words can have repeated retained legs. A repeated fast
leg in the same insertion makes the entire signed Pfaffian vanish. -/
theorem planeConnectedPfaffian_powerMoment_tree_bound_resolved (j p : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ (z : ℂ), ‖z‖ ≤ ρ →
      ∀ {s m : ℕ} (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg),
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
    fun z hz {s m} D w => ?_⟩
  by_cases hinj : Set.InjOn (fun a : PlaneSlot D.degree => (a.1, planeDatumLeg D w a))
      ((Set.range D.external)ᶜ)
  swap
  · unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨⟨i, b⟩, hb, ⟨v, c⟩, hc, he, hne⟩ := hinj
    have hij : i = v := congrArg Prod.fst he
    subst v
    have hbc : b ≠ c := fun h => hne (congrArg (Sigma.mk i) h)
    have hSame := congrArg Prod.snd he
    rw [planeConnectedPfaffian_eq_zero_of_repeated_fast D w _
      (planeCovariance_skew_of_norm_lt_one j (hz.trans_lt hρ₁)) i b c hbc hb hc hSame]
    simp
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
    refine planeConnectedPfaffian_norm_le_tree_of_gram_of_fast_injective D w index _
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

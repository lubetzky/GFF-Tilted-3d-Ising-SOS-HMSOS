-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgUnrestrictedActivity
import TiltedIsing.Impl.RG.CoefficientRgCanonicalPressureGauge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A pressure bound for the disjoint completion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter Topology
open scoped Classical

private theorem pattern_has_root {T : RGTorusShape} (P : RGTorusPattern T) :
    ∃ x, x ∈ rgTorusPatternSupport P := by
  obtain ⟨e, he⟩ := P.property.1
  exact ⟨e.1.1, Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩⟩

private theorem allowed_sum_patternSize_le {T : RGTorusShape}
    {C : Finset (RGTorusPattern T)} {M : Finset (RGTorusEdgeOrbit T)}
    (hC : IsAllowedRGFamily M C) :
    ∑ P ∈ C, rgTorusPatternSize P ≤ M.card := by
  have hd : (C : Set (RGTorusPattern T)).PairwiseDisjoint (fun P => P.val) := by
    intro P hP Q hQ hPQ
    apply Finset.disjoint_left.mpr
    intro e he hf
    have hx : ∀ D : RGTorusPattern T, e ∈ D.val → e.1.1 ∈ rgTorusPatternSupport D :=
      fun D hs => Finset.mem_biUnion.mpr ⟨e, hs, by simp [rgTorusEdgeOrbitSupport]⟩
    exact Finset.disjoint_left.mp ((hC P hP).2 Q hQ hPQ) (hx P he) (hx Q hf)
  change (∑ P ∈ C, P.val.card) ≤ M.card
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro e he
  obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp he
  exact (hC P hP).1 heP

/-- Undoing the damping costs at most exp(ζ|M|), since the patterns
of an allowed family occupy disjoint lozenges. The sum of the damped
products is bounded by the exponential of the total rooted activity.
The completion and rooted activities are those of Definition 4.3 [`def:rg-admissible`]. -/
theorem hmsosCanonicalCompletion_le_of_dampedRootActivity {T : RGTorusShape}
    [Fintype (QuotientHexVertex (rgPeriodLattice T.basis))]
    (c ct cf : RGTorusPattern T → ℝ) (A ζ q : ℝ) (hA : 0 ≤ A) (hζ : 0 ≤ ζ)
    (hct : ∀ P, 0 ≤ ct P) (hcf : ∀ P, 0 ≤ cf P)
    (hc : ∀ P, |c P| ≤ ct P + cf P)
    (hq : ∀ root, unrestrictedTorusRootActivity root ct cf A ζ ≤ q)
    (M : RGTorusPerfectEdgeMatching T) :
    rgTorusPatternCompletion c M.1 ≤
      Real.exp (ζ * M.1.card + Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) * q) := by
  let d (P : RGTorusPattern T) :=
    (ct P * Real.exp (A * rgTorusPatternSize P / 2) + cf P) *
      Real.exp (-ζ * rgTorusPatternSize P)
  have hd (P : RGTorusPattern T) : 0 ≤ d P :=
    mul_nonneg (add_nonneg (mul_nonneg (hct P) (Real.exp_pos _).le) (hcf P))
      (Real.exp_pos _).le
  have hdamp (P : RGTorusPattern T) : |c P| ≤ Real.exp (ζ * rgTorusPatternSize P) * d P := by
    have h₁ : 1 ≤ Real.exp (A * rgTorusPatternSize P / 2) :=
      Real.one_le_exp_iff.mpr (by positivity)
    calc
      |c P| ≤ ct P + cf P := hc P
      _ ≤ ct P * Real.exp (A * rgTorusPatternSize P / 2) + cf P := by
        exact add_le_add_left (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left h₁ (hct P)) _
      _ = Real.exp (ζ * rgTorusPatternSize P) * d P := by
        dsimp [d]
        have he : ζ * (rgTorusPatternSize P : ℝ) + -ζ * (rgTorusPatternSize P : ℝ) = 0 := by ring
        rw [mul_left_comm, ← Real.exp_add, he, Real.exp_zero, mul_one]
  have hsum : ∑ P, d P ≤ Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) * q := by
    let root (P : RGTorusPattern T) := (pattern_has_root P).choose
    calc
      ∑ P, d P = ∑ P, ∑ x, if x = root P then d P else 0 := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ ≤ ∑ P, ∑ x, if x ∈ rgTorusPatternSupport P then d P else 0 := by
        apply Finset.sum_le_sum
        intro P _
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x = root P
        · subst x
          have hr : root P ∈ rgTorusPatternSupport P := (pattern_has_root P).choose_spec
          simp [hr]
        · rw [ite_eq_right hx]
          split <;> simp only [hd, le_refl]
      _ = ∑ x, unrestrictedTorusRootActivity x ct cf A ζ := by
        rw [Finset.sum_comm]
        simp only [unrestrictedTorusRootActivity, Finset.sum_filter, d]
      _ ≤ ∑ _x : QuotientHexVertex (rgPeriodLattice T.basis), q :=
        Finset.sum_le_sum (fun x _ => hq x)
      _ = _ := by simp
  let cs := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter (IsAllowedRGFamily M.1)
  have hterm (C : Finset (RGTorusPattern T)) (hC : C ∈ cs) :
      ∏ P ∈ C, c P ≤ Real.exp (ζ * M.1.card) * ∏ P ∈ C, d P := by
    calc
      _ ≤ ∏ P ∈ C, |c P| := le_trans (le_abs_self _) (by rw [Finset.abs_prod])
      _ ≤ ∏ P ∈ C, (Real.exp (ζ * rgTorusPatternSize P) * d P) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => hdamp P)
      _ = Real.exp (ζ * (∑ P ∈ C, (rgTorusPatternSize P : ℝ))) * ∏ P ∈ C, d P := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun P _ => hd P)
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hζ
        exact_mod_cast allowed_sum_patternSize_le (Finset.mem_filter.mp hC).2
  calc
    rgTorusPatternCompletion c M.1 ≤
        ∑ C ∈ cs, Real.exp (ζ * M.1.card) * ∏ P ∈ C, d P :=
      Finset.sum_le_sum hterm
    _ ≤ Real.exp (ζ * M.1.card) * ∏ P, (1 + d P) := by
      rw [← Finset.mul_sum, Finset.prod_one_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun C _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
      · exact fun C _ _ => Finset.prod_nonneg (fun P _ => hd P)
    _ ≤ Real.exp (ζ * M.1.card) * Real.exp (∑ P, d P) :=
      mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum _ hd)
        (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; gcongr

/-- At high temperature parameter β the logarithmic completion cost
per black site is arbitrarily small, uniformly over admitted tori beyond
a size cutoff. The bound is independent of all matching orientations. -/
theorem hmsosCanonicalCompletion_pressureCost
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (η : ℝ) (hη : 0 < η) :
    let F := hmsosRgAdmissible K hK
    ∃ N : ℕ, ∀ᶠ β in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
      ∀ M : RGTorusPerfectEdgeMatching T,
        rgTorusPatternCompletion (F.torusCoefficient β () T hT) M.1 ≤
          Real.exp (η * M.1.card) := by
  intro F
  let ζ : ℝ := min 1 (η / 3)
  have hζ : 0 < ζ := lt_min zero_lt_one (by positivity)
  have hζ1 : ζ ≤ 1 := min_le_left _ _
  have hζη : 3 * ζ ≤ η := by
    have := min_le_right (1 : ℝ) (η / 3)
    change ζ ≤ _ at this
    linarith
  let A (β : ℝ) := F.c₀ * Real.rpow β (2 / 5)
  have hA : Tendsto A atTop atTop :=
    (tendsto_const_mul_atTop_of_pos F.c₀_pos).2
      (tendsto_rpow_atTop (by norm_num : 0 < (2 / 5 : ℝ)))
  have hsmall : ∀ᶠ β in atTop, F.epsilon β < ζ / 8 :=
    (F.epsilon_tendsto_zero.eventually (gt_mem_nhds (by positivity)))
  have hq : ∀ᶠ β : ℝ in atTop,
      2 * Real.exp (-(A β / 3)) +
        4 * ζ⁻¹ * Real.exp (-(ζ * (F.c₀ * Real.sqrt β) / 2)) < ζ := by
    have h₁ : Tendsto (fun β : ℝ => A β / 3) atTop atTop := hA.atTop_div_const (by norm_num)
    have h₂' : Tendsto (fun β : ℝ => F.c₀ * Real.sqrt β) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos F.c₀_pos).2 Real.tendsto_sqrt_atTop
    have h₂ : Tendsto (fun β : ℝ => (ζ * (F.c₀ * Real.sqrt β)) / 2) atTop atTop :=
      ((tendsto_const_mul_atTop_of_pos hζ).2 h₂').atTop_div_const (by norm_num)
    have ht := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₁)).const_mul 2).add
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₂)).const_mul (4 * ζ⁻¹))
    have hy := ht.eventually (gt_mem_nhds (show 2 * 0 + 4 * ζ⁻¹ * 0 < ζ by simpa using hζ))
    exact hy
  refine ⟨⌈8 * F.shapeConstant / ζ⌉₊, ?_⟩
  filter_upwards [hsmall, hq, hA.eventually_ge_atTop (2 * Real.log (2 * F.C₀)),
    hA.eventually_ge_atTop (6 * Real.log F.C₀)] with β hε hq hhalf hthin
  intro hβ T hT hN M
  have hN' : 8 * F.shapeConstant / ζ ≤ (T.scale : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hshape : F.shapeConstant / (T.scale : ℝ) ≤ ζ / 8 := by
    have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have h := (div_le_iff₀ hζ).mp hN'
    apply (div_le_iff₀ hscale).mpr
    linarith
  have hεζ : 4 * (F.epsilon β + F.shapeConstant / (T.scale : ℝ)) ≤ ζ := by linarith
  have hhalf' : F.C₀ * Real.exp (-(A β / 2)) ≤ 1 / 2 := by
    have hs := Real.exp_le_exp.mpr (show Real.log (2 * F.C₀) ≤ A β / 2 by linarith)
    rw [Real.exp_log (mul_pos (by norm_num) F.C₀_pos)] at hs
    rw [Real.exp_neg]
    calc
      F.C₀ * (Real.exp (A β / 2))⁻¹ = F.C₀ / Real.exp (A β / 2) := by simp [div_eq_mul_inv]
      _ ≤ 1 / 2 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hthin' : F.C₀ * Real.exp (-(A β / 2)) ≤ Real.exp (-(A β / 3)) := by
    rw [← Real.exp_log F.C₀_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hroot (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      unrestrictedTorusRootActivity x (F.torusThinEnvelope β () T hT)
        (F.torusFatEnvelope β () T hT) (A β) ζ ≤ ζ := by
    refine (hmsosRgUnrestrictedRootActivity_le K hK β hβ T hT x ζ hζ hζ1 hεζ
      (by simpa only [A, F, neg_div] using hhalf')
      (by simpa only [A, F, neg_div] using hthin')).trans ?_
    refine le_trans ?_ hq.le
    have hb := mul_le_mul_of_nonneg_left (F.fatSize_lower β hβ) hζ.le
    have he : -ζ * F.fatSize β / 2 ≤ -(ζ * (F.c₀ * Real.sqrt β) / 2) := by
      linarith
    apply add_le_add
    · simpa only [F, A, neg_div] using
        (le_rfl : 2 * Real.exp (-(A β / 3)) ≤ 2 * Real.exp (-(A β / 3)))
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := Fintype.ofFinite _
  have hApos : 0 ≤ A β := mul_nonneg F.c₀_pos.le
    (Real.rpow_nonneg (F.beta_positive β hβ).le _)
  have hparam : () ∈ F.parameterRange := by simp [F, hmsosRgAdmissible, hmsosRgAssemble]
  have h := hmsosCanonicalCompletion_le_of_dampedRootActivity
    (F.torusCoefficient β () T hT) (F.torusThinEnvelope β () T hT)
    (F.torusFatEnvelope β () T hT) (A β) ζ ζ hApos hζ.le
    (fun P => (F.torus_envelopes_nonneg β hβ () hparam T hT P).1)
    (fun P => (F.torus_envelopes_nonneg β hβ () hparam T hT P).2)
    (F.torus_coefficient_envelope β hβ () hparam T hT) hroot M
  have hv : Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) = M.1.card * 2 := by
    rw [← Nat.card_eq_fintype_card, rgTorusPerfectMatching_card_eq_sites]
    change Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) = _
    rw [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl]
  apply h.trans
  rw [hv, Nat.cast_mul, Nat.cast_ofNat, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hζη (Nat.cast_nonneg M.1.card : 0 ≤ (M.1.card : ℝ))]

end TiltedIsing.Impl.Transfer
end

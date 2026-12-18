-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartQuotientInput
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarWord
import Mathlib.Tactic

/-! # Absolute vacuum words from the sourced jet norm -/

public section

namespace TiltedIsing.Impl.RG

open Classical Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The complete absolute word input of the vacuum expansion spends
at most the area-weighted sourced chart mass. Omitting the source
positions in the vacuum word diameter can only reduce the weight. -/
theorem sourcedJetChart_absoluteWordMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ]) (κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (v : SourcedJetChart Γ) :
    let coeff := (SourcedBBFChild.sourced m e v).siteWordCoefficient (d := d) τ κ ρ s
    let K := coeff ∘ finiteVolumeBBFAbsoluteWordEmbedding Γ d
    (∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖) ≤ s ^ 2 * ‖v‖ := by
  intro coeff K
  let G (p : FiniteVolumeBBFSiteWordIndex Γ d) : SourcedJetIndex Γ :=
    let y := finiteVolumeBBFSiteWordCoordinates Γ p.1.val p.2
    ⟨p.1.val, (fun j => (y j).1), (fun j => (y j).2)⟩
  have hG : Function.Injective G := by
    intro p q h
    obtain ⟨p, y⟩ := p
    obtain ⟨q, z⟩ := q
    have hpq : p = q := Fin.ext (congrArg Sigma.fst h)
    subst q
    have hh := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    congr 1
    apply (finiteVolumeBBFSiteWordCoordinates Γ p.val).injective
    funext l
    exact Prod.ext (congrFun (congrArg Prod.fst hh) l) (congrFun (congrArg Prod.snd hh) l)
  let emb := (finiteVolumeBBFAbsoluteWordEmbedding Γ d).trans (⟨G, hG⟩ :
    FiniteVolumeBBFSiteWordIndex Γ d ↪ SourcedJetIndex Γ)
  have hsum : Summable (fun i : SourcedJetIndex Γ => ‖v i‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)).mp v.property
  have hnorm : ‖v‖ = ∑' i : SourcedJetIndex Γ, ‖v i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) v
  calc
    _ ≤ ∑ q, s ^ 2 * ‖v (emb q)‖ := Finset.sum_le_sum fun q _ => by
      let n := 2 * q.1.val
      let E : Fin (n + 2) ≃ Fin (2 * (q.1.val + 1)) := finCongr (by dsimp [n]; omega)
      let a (l : Fin (n + 2)) := (q.2 (E l)).1
      let x (l : Fin (n + 2)) := (q.2 (E l)).2
      let i : SourcedJetIndex Γ := ⟨n, a, x⟩
      have hi : emb q = i := by
        simp only [emb, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, G,
          finiteVolumeBBFAbsoluteWordEmbedding, Equiv.apply_symm_apply]
        rfl
      have hc : K q = (((n + 2).factorial : ℂ)⁻¹) * sourcedJetChartDecode Γ e 2 κ ρ s v n a x := by
        simp only [K, Function.comp_apply, coeff, SourcedBBFChild.siteWordCoefficient,
          finiteVolumeBBFAbsoluteWordEmbedding, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply]
        rfl
      have hlen : n + 2 = 2 * (q.1.val + 1) := by dsimp [n]; omega
      have horder : jetWordOrder (fun l => (q.2 l).1) = jetWordOrder a :=
        (Equiv.sum_comp E (fun l => ((q.2 l).1).2.order)).symm
      have hdiam : finiteVolumeJetDiameter Γ (fun l => (q.2 l).2) ≤
          quotientTupleDiameter Γ (Sum.elim e x) := by
        letI := finiteVolumeJetPseudoMetric Γ
        rw [finiteVolumeJetDiameter_eq_diam, quotientTupleDiameter_eq_diam, Set.Sum.elim_range]
        have hr : Set.range x = Set.range (fun l => (q.2 l).2) :=
          E.surjective.range_comp (fun l => (q.2 l).2)
        rw [hr]
        exact Metric.diam_mono Set.subset_union_right (Set.toFinite _).isBounded
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs.le)) hκ)
      have hpow : (Real.sqrt s) ^ (n + 2) = s ^ 2 * s ^ ((n + 2 : ℝ) / 2 - 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_natCast, ← Real.rpow_add hs]
        congr 1
        push_cast
        ring
      have hWeight := sourcedJetChartWeight_pos Γ e 2 κ ρ s hρ hs i
      have hDecode : sourcedJetChartWeight Γ e 2 κ ρ s i *
          ‖sourcedJetChartDecode Γ e 2 κ ρ s v n a x‖ = ‖v i‖ := by
        rw [sourcedJetChartDecode, norm_div, Complex.norm_real, Real.norm_of_nonneg hWeight.le]
        exact mul_div_cancel₀ _ hWeight.ne'
      have hpow' : (Real.sqrt s) ^ (2 * (q.1.val + 1)) = _ := hlen ▸ hpow
      have hρ' : ρ ^ (2 * (q.1.val + 1)) = ρ ^ (n + 2) :=
        congrArg (fun d : ℕ => ρ ^ d) hlen.symm
      rw [hi, ← hDecode, hc, hmsosSampledFiniteMixed_spatialWeight,
        hmsosSampledFiniteMixedWeight, finiteVolumeJetBBFPositionWeight, hρ', hpow', horder,
        norm_mul, norm_inv, Complex.norm_natCast]
      change _ ≤ s ^ 2 * (((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / _) *
        (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))))) *
          ‖sourcedJetChartDecode Γ e 2 κ ρ s v n a x‖)
      let M := (ρ ^ (n + 2) * (s ^ 2 * s ^ ((n + 2 : ℝ) / 2 - 2)) * s ^ jetWordOrder a) *
        (((n + 2).factorial : ℝ)⁻¹ * ‖sourcedJetChartDecode Γ e 2 κ ρ s v n a x‖)
      rw [mul_assoc]
      calc
        _ ≤ Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) * M :=
          mul_le_mul_of_nonneg_right hexp (by dsimp [M]; positivity)
        _ = _ := by dsimp [M]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, hnorm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
      calc
        _ = ∑ i ∈ Finset.univ.map emb, ‖v i‖ := (Finset.sum_map _ _ _).symm
        _ ≤ _ := hsum.sum_le_tsum _ (fun i _ => norm_nonneg (v i))

end TiltedIsing.Impl.RG

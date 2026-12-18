-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Normally convergent analytic rows in the sampled comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Sum signed analytic rows on a fixed source disc. One joint absolute
majorant justifies summing over the row index and the Taylor order
in either order. The row index can include all absolute lifts of one
equivalence class. -/
theorem hmsosSampledShell_tsum_hasPowerSeriesOnBall
    {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : I → X → Y) {R : ℝ} (hR : 0 < R)
    (p : I → FormalMultilinearSeries ℂ X Y)
    (hrows : ∀ k, HasFPowerSeriesOnBall (f k) (p k) 0 (ENNReal.ofReal R))
    (hmass : Summable fun km : I × ℕ => ‖p km.1 km.2‖ * R ^ km.2) :
    let W (A : X) := ∑' k, f k A
    let q : FormalMultilinearSeries ℂ X Y := fun m => ∑' k, p k m
    (∀ m, Summable fun k => ‖p k m‖) ∧
    (∀ A ∈ Metric.ball 0 R, Summable fun k => ‖f k A‖) ∧
    HasFPowerSeriesOnBall W q 0 (ENNReal.ofReal R) := by
  intro W q
  let mass (km : I × ℕ) := ‖p km.1 km.2‖ * R ^ km.2
  have hm (m : ℕ) : Summable fun k => ‖p k m‖ := by
    have hmassColumn : Summable (fun k => ‖p k m‖ * R ^ m) :=
      hmass.prod_symm.prod_factor m
    have h := hmassColumn.mul_right (R ^ m)⁻¹
    simpa only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one] using h
  have hq (m : ℕ) : ‖q m‖ * R ^ m ≤ ∑' k, mass (k, m) := by
    change ‖∑' k, p k m‖ * R ^ m ≤ ∑' k, ‖p k m‖ * R ^ m
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hm m)) (pow_nonneg hR.le m)
  have hrad : ENNReal.ofReal R ≤ q.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    apply q.le_radius_of_summable
    exact hmass.prod_symm.prod.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (by positivity)) hq
  have hclosed (A : X) (hA : ‖A‖ < R) :
      Summable (fun k => ‖f k A‖) ∧ HasSum (fun m => q m (fun _ => A)) (W A) := by
    let term (km : I × ℕ) := p km.1 km.2 (fun _ => A)
    have hf : Summable (fun km => ‖term km‖) := by
      apply hmass.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro km
      refine ((p km.1 km.2).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) hA.le _) (norm_nonneg _)
    have hball : A ∈ Metric.eball 0 (ENNReal.ofReal R) := by
      simpa only [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hA
    have hrow (k : I) : HasSum (fun m => term (k, m)) (f k A) := by
      simpa only [zero_add] using (hrows k).hasSum hball
    have hd : Summable (fun k => ‖f k A‖) := by
      apply hf.prod.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro k
      rw [← (hrow k).tsum_eq]
      exact norm_tsum_le_tsum_norm (hf.prod_factor k)
    refine ⟨hd, ?_⟩
    have hcol (m : ℕ) : ∑' k, term (k, m) = q m (fun _ => A) :=
      (ContinuousMultilinearMap.hasSum_eval (hm m).of_norm.hasSum (fun _ : Fin m => A)).tsum_eq
    have hsumColumns : Summable (fun m => ∑' k, term (k, m)) := hf.of_norm.prod_symm.prod
    have hs : Summable (fun m => q m (fun _ => A)) := by
      simpa only [hcol] using hsumColumns
    have hseries : (∑' m, q m (fun _ => A)) = W A := calc
      _ = ∑' m, ∑' k, term (k, m) := tsum_congr fun m => (hcol m).symm
      _ = ∑' km : ℕ × I, term km.swap := hf.of_norm.prod_symm.tsum_prod.symm
      _ = ∑' km, term km := (Equiv.prodComm ℕ I).tsum_eq term
      _ = _ := hf.of_norm.tsum_prod.trans (tsum_congr fun k => (hrow k).tsum_eq)
    exact hseries ▸ hs.hasSum
  have hW : HasFPowerSeriesOnBall W q 0 (ENNReal.ofReal R) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hR, fun {A} hA => ?_⟩
    rw [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] at hA
    simpa only [zero_add] using (hclosed A hA).2
  exact ⟨hm, fun A hA => (hclosed A (by simpa only [Metric.mem_ball, dist_zero_right] using hA)).1, hW⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a normally converging physical shell series, ordered derivatives
are signed sums of the derivatives of the individual rows. The same
statement applies to a countable periodization fibre. -/
theorem hmsosSampledShell_iteratedFDeriv_tsum_of_taylorMass
    {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : I → X → Y) {R : ℝ} (hR : 0 < R)
    (p : I → FormalMultilinearSeries ℂ X Y)
    (hrows : ∀ k, HasFPowerSeriesOnBall (f k) (p k) 0 (ENNReal.ofReal R))
    (hmass : Summable fun km : I × ℕ => ‖p km.1 km.2‖ * R ^ km.2)
    {m : ℕ} (v : Fin m → X) :
    Summable (fun k => ‖iteratedFDeriv ℂ m (f k) 0 v‖) ∧
      iteratedFDeriv ℂ m (fun A => ∑' k, f k A) 0 v =
        ∑' k, iteratedFDeriv ℂ m (f k) 0 v := by
  classical
  obtain ⟨hp, _, hW⟩ := hmsosSampledShell_tsum_hasPowerSeriesOnBall f hR p hrows hmass
  let F (σ : Equiv.Perm (Fin m)) (k : I) := p k m (v ∘ σ)
  have hf (σ : Equiv.Perm (Fin m)) : Summable (fun k => ‖F σ k‖) :=
    ((hp m).mul_right (∏ i, ‖(v ∘ σ) i‖)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun k => (p k m).le_opNorm (v ∘ σ))
  have hx (σ : Equiv.Perm (Fin m)) :
      (∑' k, p k m) (v ∘ σ) = ∑' k, F σ k :=
    (ContinuousMultilinearMap.hasSum_eval (hp m).of_norm.hasSum (v ∘ σ)).tsum_eq.symm
  have hL (k : I) : iteratedFDeriv ℂ m (f k) 0 v = ∑ σ, F σ k :=
    (hrows k).iteratedFDeriv_eq_sum_of_completeSpace v
  refine ⟨?_, ?_⟩
  · have hn := summable_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (fun σ _ => hf σ)
    exact hn.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [hL k]
      exact norm_sum_le _ _)
  · calc
      _ = ∑ σ : Equiv.Perm (Fin m), (∑' k, p k m) (v ∘ σ) :=
        hW.iteratedFDeriv_eq_sum_of_completeSpace v
      _ = ∑ σ : Equiv.Perm (Fin m), ∑' k, F σ k := Finset.sum_congr rfl (fun σ _ => hx σ)
      _ = ∑' k, ∑ σ, F σ k := (Summable.tsum_finsetSum (fun σ _ => (hf σ).of_norm)).symm
      _ = _ := tsum_congr (fun k => (hL k).symm)

end TiltedIsing.Impl.Transfer

end

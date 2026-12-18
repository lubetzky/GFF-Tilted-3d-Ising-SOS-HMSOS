-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteLabels
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import Mathlib.Tactic

/-! # Physical placement of the signed canonical one-pair fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem placedPair_summable_of_bound
    (g : (JetLeg × Position) → (JetLeg × Position) → ℂ)
    (T : ℝ) (hg : ∀ x y, ‖g x y‖ ≤ T ^ 2)
    {j : ℕ} (q : Probe j 2) (α β : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    let y (t : Position) (i : Fin 4) := t + plaquetteOffset (σ i)
    let C (i : Fin 2) (u : Position) :=
      chartConstantSiteVector u (q.color i) *
        packetAt (q.packet i) (u - chartCellSite (q.color i) 0)
    Summable (fun t : Position =>
      chartConstantSiteVector (y t 0) α * chartConstantSiteVector (y t 1) β *
        g (chartZeroJetSite α (chartSiteCell (y t 0))) (chartZeroJetSite β (chartSiteCell (y t 1))) *
        (C 0 (y t 2) * C 1 (y t 3))) := by
  intro y C
  let r : Fin 2 → Position := ![plaquetteOffset (σ 2), plaquetteOffset (σ 3)]
  let M (t : Position) := ‖C 0 (y t 2) * C 1 (y t 3)‖
  have hM : Summable M := by
    simpa [M, C, y, r, Fin.prod_univ_two] using bareTranslatedPacket_summable q r
  let f (t : Position) :=
    chartConstantSiteVector (y t 0) α * chartConstantSiteVector (y t 1) β *
      g (chartZeroJetSite α (chartSiteCell (y t 0))) (chartZeroJetSite β (chartSiteCell (y t 1))) *
      (C 0 (y t 2) * C 1 (y t 3))
  have hDom (t : Position) : ‖f t‖ ≤ T ^ 2 * M t := by
    have hf : ‖f t‖ = ‖chartConstantSiteVector (y t 0) α‖ *
        ‖chartConstantSiteVector (y t 1) β‖ *
        ‖g (chartZeroJetSite α (chartSiteCell (y t 0))) (chartZeroJetSite β (chartSiteCell (y t 1)))‖ *
        M t := by simp only [f, M, norm_mul]
    rw [hf]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hg _ _)
    calc
      _ ≤ 1 * ‖chartConstantSiteVector (y t 1) β‖ :=
        mul_le_mul_of_nonneg_right (chartConstantSiteVector_norm_le _ _) (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using chartConstantSiteVector_norm_le (y t 1) β
  exact ((hM.mul_left (T ^ 2)).of_nonneg_of_le (fun t => norm_nonneg (f t)) hDom).of_norm

private theorem sum_pair_tsum (F : Fin 4 → Fin 4 → Equiv.Perm (Fin 4) → Position → ℂ)
    (hF : ∀ α β σ, Summable (F α β σ)) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑' t, ∑ σ, F α β σ t) =
      ∑' t, ∑ σ, ∑ α, ∑ β, F α β σ t := by
  have hf (α β : Fin 4) :
      (∑' t, ∑ σ, F α β σ t) = ∑ σ, ∑' t, F α β σ t :=
    Summable.tsum_finsetSum (fun σ _ => hF α β σ)
  simp only [hf]
  trans ∑ σ : Equiv.Perm (Fin 4), ∑ α : Fin 4, ∑ β : Fin 4, ∑' t, F α β σ t
  · calc
      _ = ∑ α : Fin 4, ∑ σ : Equiv.Perm (Fin 4), ∑ β : Fin 4, ∑' t, F α β σ t :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  · rw [Summable.tsum_finsetSum (fun σ _ => summable_sum fun α _ => summable_sum fun β _ => hF α β σ)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Summable.tsum_finsetSum (fun α _ => summable_sum fun β _ => hF α β σ)]
    apply Finset.sum_congr rfl
    intro α _
    rw [Summable.tsum_finsetSum (fun β _ => hF α β σ)]

/-- After summing the normalized quadratic addresses, the two fast
occurrences carry the signed physical top line. The two slow packets
are still attached at their original sites. -/
theorem printedPreparedPlaquette_sum_onePair_physical
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) (a z : ℝ) (q : Probe j 2) :
    let y (t : Position) (i : Fin 4) := plaquetteOffset i + t
    let C (i : Fin 2) (u : Position) :=
      chartConstantSiteVector u (q.color i) *
        packetAt (q.packet i) (u - chartCellSite (q.color i) 0)
    (∑ i : PrintedPreparedPlaquetteOnePair,
      (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
        (1 + (z : ℂ))).lowForm 0 (preparedParentCellProbe D q)) =
    ((1 + (z : ℂ))⁻¹ * BareEndpoint.plaquette.activity a / 4) * ∑' t : Position,
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        (planeTopPhysicalLine (plaquetteOffset (σ 0) - plaquetteOffset (σ 1)) *
          (C 0 (y t (σ 2)) * C 1 (y t (σ 3)))) := by
  intro y C
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  let F (α β : Fin 4) (σ : Equiv.Perm (Fin 4)) (t : Position) :=
    (Equiv.Perm.sign σ : ℂ) * (chartConstantSiteVector (y t (σ 0)) α *
      chartConstantSiteVector (y t (σ 1)) β *
      g (chartZeroJetSite α (chartSiteCell (y t (σ 0)))) (chartZeroJetSite β (chartSiteCell (y t (σ 1)))) *
        (C 0 (y t (σ 2)) * C 1 (y t (σ 3))))
  obtain ⟨T, _, hg, _⟩ := printedPreparedTopPlaquette_pinnedMajorant D a
  have hF (α β σ) : Summable (F α β σ) := by
    have h := (placedPair_summable_of_bound g T hg q α β σ).mul_left (Equiv.Perm.sign σ : ℂ)
    exact h.congr fun t => by simp only [F, y, C, add_comm t]
  have h1 := printedPreparedPlaquette_sum_onePair_fastLabels D hj a z q
  rw [h1]
  have h2 (α β : Fin 4) := printedPreparedBarePlaquette_pair_tsum_eq D hj a q α β
  simp_rw [h2]
  have hmove (α β : Fin 4) :
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        ∑' t : Position,
          chartConstantSiteVector (t + plaquetteOffset (σ 0)) α *
          chartConstantSiteVector (t + plaquetteOffset (σ 1)) β *
          g (chartZeroJetSite α (chartSiteCell (t + plaquetteOffset (σ 0))))
            (chartZeroJetSite β (chartSiteCell (t + plaquetteOffset (σ 1)))) *
          (C 0 (t + plaquetteOffset (σ 2)) * C 1 (t + plaquetteOffset (σ 3)))) =
      ∑' t, ∑ σ, F α β σ t := by
    rw [Summable.tsum_finsetSum (fun σ _ => hF α β σ)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by simp only [F, y, add_comm t]
  have hmove' (α β : Fin 4) := by
    have H := hmove α β
    dsimp only [C, g] at H
    exact H
  simp only [hmove', ← Finset.mul_sum]
  have hpair (t : Position) :
      (∑ σ, ∑ α, ∑ β, F α β σ t) =
        (1 / 2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (planeTopPhysicalLine (plaquetteOffset (σ 0) - plaquetteOffset (σ 1)) *
            (C 0 (y t (σ 2)) * C 1 (y t (σ 3)))) := by
    rw [← printedPreparedBarePlaquette_pair_sum_at_anchor D hj q t]
    simp only [F, y, g, C, Finset.mul_sum, Finset.sum_mul]
  rw [sum_pair_tsum F hF]
  simp_rw [hpair]
  rw [tsum_mul_left]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed

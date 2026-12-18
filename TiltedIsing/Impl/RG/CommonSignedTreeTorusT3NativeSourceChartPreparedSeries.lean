-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSeriesResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartDatumResponse

/-! # Normal convergence in outgoing prepared coordinates -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Normal convergence of the connected centered series holds also
with the outgoing field ratio in the chart coefficients. -/
theorem sourcedBBFGridOrderChart_centered_summable_norm_of_reserve_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {cap m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (e : Fin m → Q[Γ]) (κ ρ s cg Λ P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hcg : 0 < cg) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P)
    (ζ : ℂ) (hζ : ζ ≠ 0) (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (b : FiniteVolumeJetChart Γ) (u : SourcedJetChart Γ)
    (hsmall : Λ * ‖b‖ + s ^ 2 * P * ‖u‖ ≤ 1)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let center (w : SourcedJetChart Γ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g
          (fun i => if a i then .sourced m e w else .bulk b)
    Summable (fun r => ‖center u r‖) ∧ ‖∑' r, center u r‖ ≤ 6 * ‖u‖ := by
  intro center
  have hzero (r : ℕ) : center 0 r = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨i, hi⟩ : ∃ i, a i = true := by
      by_contra! h
      exact (Finset.ne_of_mem_erase ha) (funext fun i => by cases hi : a i <;> simp_all)
    let c (j : Fin (r + 1)) : SourcedBBFChild Γ :=
      if a j then .sourced m e 0 else .bulk b
    have hc : Function.update c i (.sourced m e 0) = c := by
      have hci : c i = .sourced m e 0 := by simp only [c, hi, ite_true]
      rw [← hci, Function.update_eq_self]
    change sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g c = 0
    unfold sourcedBBFGridOrderChart
    refine Finset.sum_eq_zero fun d _ => ?_
    have he := sourcedBBFColorChartSum_sub_update Γ τ e κ ρ s cg hρ hs ζ g
      (fun j => (d j).val) c i e (0 : SourcedJetChart Γ) 0
    simpa only [sub_self, hc] using he.symm
  have hb : Λ * ‖b‖ + s ^ 2 * P * max ‖u‖ ‖(0 : SourcedJetChart Γ)‖ ≤ 1 := by
    simpa only [norm_zero, max_eq_left (norm_nonneg u)] using hsmall
  have h := sourcedBBFGridOrderChart_centered_sub_tsum_norm_le_of_point Γ (cap := cap) τ hτ e
    κ ρ s cg Λ P hκ hρ hs hcg hΛ hP ζ hζ g ht U V hg hU hV hgl hPoint b u 0 hb hreserve
  change Summable (fun r => ‖center u r - center 0 r‖) ∧
    ‖∑' r, (center u r - center 0 r)‖ ≤ 6 * ‖u - 0‖ at h
  simpa only [hzero, sub_zero] using h

end TiltedIsing.Impl.RG

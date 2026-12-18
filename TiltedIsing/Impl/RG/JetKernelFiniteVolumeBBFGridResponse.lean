-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeTail
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeReserve
import Mathlib.Tactic

/-! # Response of the actual finite-degree grid shell -/

public section
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private noncomputable def gridDegreeCap (Γ : AddSubgroup (ℤ × ℤ))
    (m : ℕ) (u : FiniteVolumeJetChart Γ) : FiniteVolumeJetChart Γ :=
  ⟨fun i => if i.1 < m then u i else 0,
    (lp.memℓp u).mono' (fun i => by split_ifs <;> simp)⟩

private theorem gridDegreeCap_norm_le (Γ : AddSubgroup (ℤ × ℤ))
    (m : ℕ) (u : FiniteVolumeJetChart Γ) : ‖gridDegreeCap Γ m u‖ ≤ ‖u‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖if i.1 < m then u i else 0‖ ≤ ‖u i‖
  split_ifs <;> simp

private theorem gridDegreeCap_sub_norm_le (Γ : AddSubgroup (ℤ × ℤ))
    (m : ℕ) (u v : FiniteVolumeJetChart Γ) :
    ‖gridDegreeCap Γ m u - gridDegreeCap Γ m v‖ ≤ ‖u - v‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  simp only [lp.coeFn_sub, Pi.sub_apply]
  change ‖(if i.1 < m then u i else 0) - (if i.1 < m then v i else 0)‖ ≤ ‖u i - v i‖
  split_ifs <;> simp

set_option backward.isDefEq.respectTransparency false in
private theorem gridDegreeCap_row_of_lt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (m : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → (JetLeg × Q[Γ]) → ℂ)
    {r : ℕ} (f : Fin (r + 1) → ℕ) (u : FiniteVolumeJetChart Γ)
    (hf : ∀ i, f i < m) :
    finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ g f (fun _ => gridDegreeCap Γ m u) =
      finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ g f (fun _ => u) := by
  unfold finiteVolumeBBFColorChartSum finiteVolumeBBFCanonicalChart
  apply Finset.sum_congr rfl
  intro b _
  let d := jetKernelOneStepDatumOfFiber (by omega) f b.1.val b.2.1 b.2.2
  have hinput : d.quotientInput Γ τ κ s (fun _ => gridDegreeCap Γ m u) =
      d.quotientInput Γ τ κ s (fun _ => u) := by
    funext i a x
    simp only [JetKernelOneStepColorDatum.quotientInput, finiteVolumeBBFRescaledInput]
    have hi : d.degree i < m := hf i
    have h (α : Fin (d.degree i + 2) → JetLeg) (y : Fin (d.degree i + 1) → Q[Γ]) :
        gridDegreeCap Γ m u ⟨d.degree i, α, y⟩ = u ⟨d.degree i, α, y⟩ :=
      if_pos hi
    rw [h]
  change d.quotientChart Γ τ κ ρ s cΓ hρ hs ζ g (fun _ => gridDegreeCap Γ m u) =
    d.quotientChart Γ τ κ ρ s cΓ hρ hs ζ g (fun _ => u)
  simp only [JetKernelOneStepColorDatum.quotientChart, hinput]

section Bounds

variable (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
  (g₀ : JetLeg × Q[Γ] → (JetLeg × Q[Γ]) → ℂ)
  (ht : ∀ t l m, g₀ (l.1, l.2 + t) (m.1, m.2 + t) = g₀ l m)
  (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g₀ l m = ⟪U l, V m⟫_ℂ)
  (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
  (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
  (hlam : 0 < lam)
  (hgl : ∀ l m, (∑' x, ‖g₀ (l, x) (m, 0)‖ *
    finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
  (ζ : ℂ) (hζ : ζ ≠ 0)

include hτ ht hg hU hV hκ hcΓ hlam hgl hζ

private theorem gridDegreeCap_row_of_ge
    (m : ℕ) {r : ℕ} (f : Fin (r + 1) → ℕ) (u : FiniteVolumeJetChart Γ)
    (i : Fin (r + 1)) (hi : m ≤ f i) :
    finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ g₀ f
      (fun _ => gridDegreeCap Γ m u) = 0 := by
  obtain ⟨h₁, h₂⟩ := finiteVolumeBBFColorChartSum_counted Γ τ hτ g₀ ht U V hg hU hV
    κ ρ s cΓ lam hκ hρ hs hcΓ hlam.le hgl ζ hζ f (fun _ => gridDegreeCap Γ m u)
  have hm : finiteVolumeJetChartDegreeMass Γ (gridDegreeCap Γ m u) (f i) = 0 := by
    unfold finiteVolumeJetChartDegreeMass
    simp [gridDegreeCap, Nat.not_lt.mpr hi]
  apply norm_le_zero_iff.mp
  refine (h₁.trans h₂).trans_eq ?_
  change _ * (∏ j, finiteVolumeJetChartDegreeMass Γ (gridDegreeCap Γ m u) (f j)) = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hm, mul_zero]

private theorem gridDegreeCap_row_sum
    (m : ℕ) {r : ℕ} (u : FiniteVolumeJetChart Γ) :
    (∑' f : Fin (r + 1) → ℕ, finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ g₀ f
      (fun _ => gridDegreeCap Γ m u)) =
    ∑ f : Fin (r + 1) → Fin m, finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ g₀
      (fun i => (f i).val) (fun _ => u) := by
  classical
  let E : (Fin (r + 1) → Fin m) ↪ (Fin (r + 1) → ℕ) :=
    ⟨fun f i => (f i).val, fun f g h => funext fun i => Fin.ext (congrFun h i)⟩
  let F (f : Fin (r + 1) → ℕ) := finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ g₀ f
    (fun _ => gridDegreeCap Γ m u)
  change (∑' f, F f) = ∑ f, _
  rw [tsum_eq_sum (s := Finset.univ.map E), Finset.sum_map]
  · exact Finset.sum_congr rfl fun f _ =>
      gridDegreeCap_row_of_lt Γ m τ κ ρ s cΓ hρ hs ζ g₀ (E f) u (fun i => (f i).isLt)
  · intro f hf
    have hex : ∃ i, m ≤ f i := by
      by_contra! h
      exact hf (Finset.mem_map.mpr ⟨fun i => ⟨f i, h i⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨i, hi⟩ := hex
    exact gridDegreeCap_row_of_ge Γ τ hτ g₀ ht U V hg hU hV κ ρ s cΓ lam
      hκ hρ hs hcΓ hlam hgl ζ hζ m f u i hi

/-- The response constant eight holds on the literal degree-capped
grid chart, with all corrections applied to both incoming charts.
The proof runs the complete-shell estimate on the contractive input
degree projections. -/
theorem finiteVolumeBBFGridStep_response
    (d : ℕ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg₀ : g₀ = finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s))
    (hreserve : (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cΓ / ρ)) ≤ 1)
    (R : ℝ) (hR : lam * R ≤ 1) (x y : FiniteVolumeJetChart Γ)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    let T u := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u r
    ‖T x - T y‖ ≤ 8 * ‖x - y‖ := by
  intro T
  let F (u : FiniteVolumeJetChart Γ) (r : ℕ) (f : Fin (r + 1) → ℕ) :=
    finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ g₀ f
      (fun _ => gridDegreeCap Γ (2 * d) u)
  let B (u : FiniteVolumeJetChart Γ) :=
    (∑' n, F u 0 (fun _ => n)) + ∑' k, ∑' f, F u (k + 1) f
  have hB (u : FiniteVolumeJetChart Γ) (hu : ‖u‖ ≤ R) : T u = B u := by
    have hsmall : lam * ‖gridDegreeCap Γ (2 * d) u‖ ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left ((gridDegreeCap_norm_le Γ _ u).trans hu) hlam.le).trans hR
    obtain ⟨M, hM, hm, hsum, hF, _⟩ := finiteVolumeBBFColorChartSum_reservedEnvelope
      Γ τ hτ g₀ ht U V hg hU hV κ ρ s cΓ lam hκ hρ hs hcΓ hlam.le hgl ζ hζ
      hreserve (gridDegreeCap Γ (2 * d) u) hsmall
    have houter : Summable (fun r => ∑' f, F u r f) := by
      apply Summable.of_norm
      apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro r
      have hb (f : Fin (r + 1) → ℕ) : ‖F u r f‖ ≤ M r f :=
        (hF r f).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (hm r f))
      have hn := (hM r).of_nonneg_of_le (fun _ => norm_nonneg _) hb
      exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb (hM r))
    have hrow (r : ℕ) :
        (∑' f, F u r f) = finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u (r + 1) := by
      have hr := gridDegreeCap_row_sum Γ τ hτ g₀ ht U V hg hU hV κ ρ s cΓ lam
        hκ hρ hs hcΓ hlam hgl ζ hζ (2 * d) (r := r) u
      simpa only [hg₀, F, finiteVolumeBBFGridOrderChart, finiteVolumeBBFCanonicalChart] using hr
    have hsum' : Summable (fun r => finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u r) :=
      (summable_nat_add_iff 1).mp (by simpa only [hrow] using houter)
    have h₀ : (∑' n, F u 0 (fun _ => n)) = ∑' f, F u 0 f :=
      (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq (F u 0)
    have hsplit := houter.sum_add_tsum_nat_add 1
    change _ = (∑' n, F u 0 (fun _ => n)) + ∑' k, ∑' f, F u (k + 1) f
    rw [h₀, ← Finset.sum_range_one (fun r => ∑' f, F u r f), hsplit]
    simp only [T, hrow]
    simpa only [Finset.sum_range_one, finiteVolumeBBFGridOrderChart, zero_add] using
      (hsum'.sum_add_tsum_nat_add 1).symm
  rw [hB x hx, hB y hy]
  have ha : 0 ≤ 1 / Real.sqrt (2 * ‖ζ‖) := by positivity
  have ht' : 0 ≤ Real.sqrt cΓ / ρ := by positivity
  have hwide : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by linarith
  have hb := finiteVolumeBBFColorChartSum_response Γ τ hτ g₀ ht U V hg hU hV κ ρ s cΓ
    lam hκ hρ hs hcΓ hlam.le hgl ζ hζ hwide hlam 0 R hR
    (gridDegreeCap Γ (2 * d) x) (gridDegreeCap Γ (2 * d) y)
    ((gridDegreeCap_norm_le Γ _ x).trans hx) ((gridDegreeCap_norm_le Γ _ y).trans hy)
  simp only [sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (gridDegreeCap_sub_norm_le Γ _ x y) (by norm_num))

end Bounds

end TiltedIsing.Impl.RG

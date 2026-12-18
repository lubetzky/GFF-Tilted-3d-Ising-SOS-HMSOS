-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLinearChart
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFPositiveMass
import Mathlib.Tactic

/-! # The occurrence reserve in the actual quotient degree count -/

public section
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem countedBranching_eq_degreeReserve {n : ℕ}
    (f : Fin n → ℕ) (a τ lam : ℝ) :
    jetKernelOneStepCountedBranching f a τ lam =
      (4 / 5 : ℝ) ^ (∑ i, f i) *
        jetKernelOneStepCountedBranching f (5 / 4 * a) (5 / 4 * τ) lam := by
  unfold jetKernelOneStepCountedBranching
  conv_rhs => rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hsize (i : Fin n) : e i ≤ f i :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp he i))
  have factor (A B : ℝ) :
      (∏ i, ((f i).choose (e i) : ℝ) * A ^ (e i) * B ^ (f i - e i)) =
        (∏ i, ((f i).choose (e i) : ℝ)) * ∏ i, A ^ (e i) * B ^ (f i - e i) := by
    simp only [mul_assoc, Finset.prod_mul_distrib]
  rw [factor, factor, finiteVolumeBBF_selection_degree_reserve f e hsize a τ]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The exact positive-degree shell charts have a positive summable
envelope carrying `(4/5)` for each input occurrence. The sum includes
the one-input carry and every nonlinear perturbative order. -/
theorem finiteVolumeBBFColorChartSum_reservedEnvelope
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htwist : ∀ w z, ‖twist w z‖ = 1)
    (g : JetLeg × Q[Γ] → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hlam : 0 ≤ lam)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cΓ / ρ)) ≤ 1)
    (u : FiniteVolumeJetChart Γ) (hsmall : lam * ‖u‖ ≤ 1) :
    let F (r : ℕ) (f : Fin (r + 1) → ℕ) :=
      finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g f (fun _ => u)
    ∃ M : (r : ℕ) → (Fin (r + 1) → ℕ) → ℝ,
      (∀ r, Summable (M r)) ∧ (∀ r f, 0 ≤ M r f) ∧
      Summable (fun r => ∑' f, M r f) ∧
      (∀ r f, ‖F r f‖ ≤ (4 / 5 : ℝ) ^ (∑ i, (f i + 2)) * M r f) ∧
      (∑' r, ∑' f, M r f) ≤ 4 * ‖u‖ + 2 * lam * ‖u‖ ^ 2 := by
  intro F
  let a := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
  let t := (5 / 4 : ℝ) * (Real.sqrt cΓ / ρ)
  let mass := finiteVolumeJetChartDegreeMass Γ u
  let M (r : ℕ) (f : Fin (r + 1) → ℕ) :=
    jetKernelOneStepCountedBranching (fun i => f i + 2) a t lam * ∏ i, mass (f i)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have hm (i : ℕ) : 0 ≤ mass i := finiteVolumeJetChartDegreeMass_nonneg Γ u i
  have hmass := finiteVolumeJetChartDegreeMass_tsum Γ u
  have hM (r : ℕ) (f : Fin (r + 1) → ℕ) : 0 ≤ M r f := by
    exact mul_nonneg (by unfold jetKernelOneStepCountedBranching; positivity)
      (Finset.prod_nonneg fun i _ => hm (f i))
  have hF (r : ℕ) (f : Fin (r + 1) → ℕ) :
      ‖F r f‖ ≤ (4 / 5 : ℝ) ^ (∑ i, (f i + 2)) * M r f := by
    obtain ⟨hA, hC⟩ := finiteVolumeBBFColorChartSum_counted Γ twist htwist g ht U V hg hU hV
      κ ρ s cΓ lam hκ hρ hs hcΓ hlam hgl ζ hζ f (fun _ => u)
    dsimp only at hA hC
    rw [countedBranching_eq_degreeReserve] at hC
    exact (hA.trans hC).trans_eq (mul_assoc _ _ _)
  have hsingle (f : Fin 1 → ℕ) : M 0 f ≤ 4 * mass (f 0) := by
    have hsingleReserve : a + t ≤ 1 := by linarith [show a + 4 * t ≤ 1 from hreserve]
    have hf : (fun i : Fin 1 => f i + 2) = fun _ => f 0 + 2 :=
      funext fun i => by rw [Subsingleton.elim i (0 : Fin 1)]
    change jetKernelOneStepCountedBranching (fun i : Fin 1 => f i + 2) a t lam *
      (∏ i : Fin 1, mass (f i)) ≤ _
    rw [Fin.prod_univ_one, hf]
    exact mul_le_mul_of_nonneg_right
      (finiteVolumeBBF_countedSingle_le _ a t lam ha ht₀ hsingleReserve) (hm _)
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  have hsingleSum : Summable (M 0) := by
    apply ((e.summable_iff (f := fun n => 4 * mass n)).mpr (hmass.1.mul_left 4)).of_nonneg_of_le
      (hM 0)
    exact hsingle
  have hlinear : ‖∑' f, M 0 f‖ ≤ 1 * (4 * ‖u‖) := by
    rw [Real.norm_of_nonneg (tsum_nonneg (hM 0)), one_mul]
    have hf : Summable (fun f : Fin 1 → ℕ => 4 * mass (e f)) :=
      (e.summable_iff (f := fun n => 4 * mass n)).mpr (hmass.1.mul_left 4)
    refine (hsingleSum.tsum_le_tsum hsingle hf).trans_eq ?_
    calc
      _ = ∑' n, 4 * mass n := e.tsum_eq (fun n => 4 * mass n)
      _ = _ := by rw [tsum_mul_left, hmass.2]
  have hbranch := finiteVolumeBBF_complete_defect_le_of_degree_count
    (∑' f, M 0 f) (fun k => M (k + 1)) (fun _ _ => mass) 1 a t lam ‖u‖
    zero_le_one ha ht₀ hlam (norm_nonneg _) hsmall hreserve (fun _ _ => hm)
    (fun _ _ => hmass.1) (fun _ _ => hmass.2.le) hlinear
    (fun k f => by rw [Real.norm_of_nonneg (hM (k + 1) f), one_mul])
  have hinner (r : ℕ) : Summable (M r) := by
    cases r with
    | zero => exact hsingleSum
    | succ r => simpa only [Real.norm_of_nonneg (hM (r + 1) _)] using (hbranch.1 r)
  have hs' : Summable (fun k => ∑' f, M (k + 1) f) := by
    convert hbranch.2.1 using 1
    funext k
    exact tsum_congr (fun f => (Real.norm_of_nonneg (hM (k + 1) f)).symm)
  have hsall : Summable (fun r => ∑' f, M r f) := (summable_nat_add_iff 1).mp hs'
  refine ⟨M, hinner, hM, hsall, hF, ?_⟩
  rw [← hsall.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simpa only [Real.norm_of_nonneg (add_nonneg (tsum_nonneg (hM 0))
    (tsum_nonneg fun k => tsum_nonneg (hM (k + 1)))), one_mul] using hbranch.2.2

/-- The positive-degree coefficients of the actual grid shell log are
absolutely summable on the quotient norm ball, uniformly in the
finite grid's degree cap. -/
theorem finiteVolumeBBFGridOrderChart_summable_of_reservedShell
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s cΓ lam : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (hlam : 0 ≤ lam)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cΓ / ρ)) ≤ 1)
    (u : FiniteVolumeJetChart Γ) (hsmall : lam * ‖u‖ ≤ 1) :
    let G := finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)
    ∀ (ht : ∀ t l m, G (l.1, l.2 + t) (m.1, m.2 + t) = G l m)
      (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, G l m = ⟪U l, V m⟫_ℂ)
      (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
      (hgl : ∀ l m, (∑' x, ‖G (l, x) (m, 0)‖ *
        finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2),
      let T := finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u
      Summable (fun r => ‖T r‖) := by
  intro G ht U V hg hU hV hgl T
  obtain ⟨M, hM, hn, hsM, hF, _⟩ := finiteVolumeBBFColorChartSum_reservedEnvelope
    Γ τ hτ G ht U V hg hU hV κ ρ s cΓ lam hκ hρ hs hcΓ hlam hgl ζ hζ hreserve u hsmall
  let F (r : ℕ) (f : Fin (r + 1) → ℕ) :=
    finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ G f (fun _ => u)
  have hle (r : ℕ) (f : Fin (r + 1) → ℕ) : ‖F r f‖ ≤ M r f :=
    (hF r f).trans (mul_le_of_le_one_left (hn r f)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hsum (r : ℕ) : Summable (fun f => ‖F r f‖) :=
    (hM r).of_nonneg_of_le (fun _ => norm_nonneg _) (hle r)
  exact finiteVolumeBBFGridOrderChart_summable_of_degree_sums Γ d τ g κ ρ s cΓ hρ hs ζ u
    hsum (hsM.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      (fun r => (hsum r).tsum_le_tsum (hle r) (hM r)))

end TiltedIsing.Impl.RG

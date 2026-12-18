-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderRestartMass
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderTrimMass
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorProjectedAverage
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAverageInvariant
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartMajorant
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import Mathlib.Tactic

/-! # Absolute endpoint-order activity through the signed restart -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

private theorem taylorJetDiameterPhysicalActivity_gridAverage_mass_le {N : ℕ}
    (L : ℝ) (hN : 0 < N) (k : ℕ) (κ ρ : ℝ) (Y : ℕ → Algebra (taylorJetDim N)) (B : ℝ≥0∞)
    (hY : ∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (Y n) g) ≤ B)
    (g : Fin (2*taylorJetDim N)) :
    (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetGridAverage N (Y n)) g) ≤ B := by
  let c : ℂ := ((N : ℂ)^2)⁻¹
  have hstep n : taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetGridAverage N (Y n)) g ≤
      ENNReal.ofReal ‖c‖ *
        (∑ a : Fin N × Fin N, taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetTranslate a (Y n)) g) := by
    simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
    exact rootedJetActivity_smul_sum_le _ (by positivity) _ _ _ _ _
  refine (ENNReal.tsum_le_tsum hstep).trans ?_
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have hbound (a : Fin N × Fin N) :
      (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetTranslate a (Y n)) g) ≤ B := by
    obtain ⟨i, rfl⟩ := (taylorJetGeneratorShift a).surjective g
    simpa only [taylorJetDiameterPhysicalActivity_translate L hN] using hY i
  calc
    _ ≤ ENNReal.ofReal ‖c‖ * ∑ _a : Fin N × Fin N, B :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ => hbound a)
    _ = B := by
      have hpos : 0 < (N : ℝ)^2 := by positivity
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        ← pow_two, Nat.cast_pow, show c = ((N : ℂ)^2)⁻¹ from rfl, norm_inv, norm_pow,
        Complex.norm_natCast, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

private theorem taylorJetDiameterPhysicalActivity_add_mass_le {N : ℕ}
    (L : ℝ) (k : ℕ) (κ ρ : ℝ) (Y Z : ℕ → Algebra (taylorJetDim N))
    (g : Fin (2*taylorJetDim N)) :
    (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (Y n + Z n) g) ≤
      (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (Y n) g) +
      (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (Z n) g) := by
  exact (ENNReal.tsum_le_tsum (fun n =>
    taylorJetDiameterPhysicalActivity_add_le L N k κ ρ (Y n) (Z n) g)).trans_eq ENNReal.tsum_add

/-- Sum the positive coefficients of the actual incoming irrelevant
orders and the one fresh quartic into a scalar-free even majorant. -/
theorem orderedTaylorHistoryOrder_input_supportMass (P : GMT20Parameters)
    (c0 L : ℝ) (N k : ℕ) (z : ℕ → ℂ) (t δ : ℝ) (hδ : 0 ≤ δ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let f := (t : ℂ)*((L : ℂ)/N)^2
    let V n := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k n)
    let W n := V n + if n = 0 then f • taylorJetQuartic N else 0
    (∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (V n) g) ≤
      ENNReal.ofReal (δ*(L/N)^2)) →
    ∃ M : Algebra (taylorJetDim N),
      (monomialBasis (taylorJetDim N)).repr M ∅ = 0 ∧
      (∀ S, (monomialBasis (taylorJetDim N)).repr M S ≠ 0 → Even S.card) ∧
      (∀ S, (∑' n, ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (W n) S‖) =
        ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr M S‖) ∧
      ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ M g ≤
        ENNReal.ofReal ((δ + |t| * ρ^4)*(L/N)^2) := by
  intro f V W hV
  let Q : Algebra (taylorJetDim N) := f • taylorJetQuartic N

  let u := δ + |t| * ρ^4
  let cell := (L/N)^2
  have hW i : (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (W n) i) ≤ ENNReal.ofReal (u*cell) := by
    change (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (V n + if n = 0 then Q else 0) i) ≤ _
    refine (taylorJetDiameterPhysicalActivity_add_mass_le L k κ ρ V (fun n => if n = 0 then Q else 0) i).trans ?_
    have hQ := taylorJetDiameterPhysicalActivity_quartic_le L N k t hκ hρ.le i
    have he (n : ℕ) : taylorJetDiameterPhysicalActivity L N k κ ρ
        (if n = 0 then Q else 0) i =
        if n = 0 then taylorJetDiameterPhysicalActivity L N k κ ρ Q i else 0 := by
      by_cases h : n = 0 <;> simp [h,taylorJetDiameterPhysicalActivity,rootedJetActivity]
    simp only [he,tsum_ite_eq]
    refine (add_le_add (hV i) hQ).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply congrArg ENNReal.ofReal
    dsimp [u,cell]
    ring
  obtain ⟨M,hM0,hM,hMb⟩ := taylorOrderSupportMass_of_activity L k κ hρ W ENNReal.ofReal_ne_top hW
  let b := monomialBasis (taylorJetDim N)
  have hWs (n : ℕ) (S : Finset (Fin (2*taylorJetDim N))) (hS : b.repr (W n) S ≠ 0) :
      Even S.card ∧ 2 ≤ S.card := by
    by_contra h
    have hv : b.repr (P.orderedTaylorHistoryOrder c0 L N z f k n) S = 0 := by
      by_contra hh
      obtain ⟨he,hcard,_⟩ := P.orderedTaylorHistoryOrder_irrelevant_support c0 L N z f k n S hh
      exact h ⟨he,hcard⟩
    have hQ : b.repr (taylorJetQuartic N) S = 0 := by
      by_contra hh
      have h4 := taylorJetQuartic_card_of_repr_ne_zero N S hh
      exact h (by rw [h4]; decide)
    apply hS
    have hzV : b.repr (V n) S = 0 := by
      change b.repr (siteRescaleEven (1+z k)⁻¹
        (P.orderedTaylorHistoryOrder c0 L N z f k n)) S = 0
      rw [repr_siteRescaleEven,hv,mul_zero]
    have hzQ : b.repr Q S = 0 := by
      change b.repr (f • taylorJetQuartic N) S = 0
      rw [map_smul,Finsupp.smul_apply,hQ,smul_zero]
    change b.repr (V n + (if n = 0 then Q else 0)) S = 0
    rw [map_add,Finsupp.add_apply,hzV,zero_add]
    split_ifs
    · exact hzQ
    · simp
  have hM' S : (∑' n, ENNReal.ofReal ‖b.repr (W n) S‖) = ENNReal.ofReal ‖b.repr M S‖ := by
    by_cases hS : S.Nonempty
    · exact hM S hS
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      have hzero n : b.repr (W n) ∅ = 0 := by
        by_contra hn
        have := (hWs n ∅ hn).2
        simp at this
      simp [hzero,hM0,b]
  have hMe S (hS : b.repr M S ≠ 0) : Even S.card := by
    by_contra h
    have hzero n : b.repr (W n) S = 0 := not_not.mp (fun hn => h (hWs n S hn).1)
    have he := (hM' S).symm
    simp only [hzero,norm_zero,ENNReal.ofReal_zero,tsum_zero,ENNReal.ofReal_eq_zero,
      norm_le_zero_iff] at he
    exact hS he
  exact ⟨M,hM0,hMe,hM',fun g => (hMb g).trans_le (hW g)⟩

/-- The grouped signed coefficients of the actual correction-free restart
obey the strict linear and quadratic nonlinear estimate after their
absolute activities are summed over all endpoint orders. -/
theorem orderedTaylorHistoryOrder_mass_step_le_of_small (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
      ∃ ε q B : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < B ∧
      ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ z : ℕ → ℂ, ‖z k‖ ≤ 1/2 → ‖z (k+1)‖ ≤ 1/96 →
      ∀ (t δ : ℝ), 0 ≤ δ → δ + |t| * ρ^4 ≤ ε →
      let f := (t : ℂ)*((L : ℂ)/N)^2
      let V j n := siteRescaleEven (1+z j)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f j n)
      (∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (V k n) g) ≤
        ENNReal.ofReal (δ*(L/N)^2)) →
      ∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ (V (k+1) n) g) ≤
        ENNReal.ofReal ((q*δ + B*(δ + |t| * ρ^4)^2)*(L/N)^2) := by
  let H := Real.pi/c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κ₁,hκ₁,htrim⟩ := taylorJetDiameterPhysicalActivity_trimOrdered_mass_le_of_activity c0 hc H hH
  obtain ⟨κ₂,ρ₂,hκ₂,hρ₂,htail⟩ := P.taylorJetDiameterPhysicalActivity_totalOrderTail_le_of_supportMass c0 hc
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,fun κ hκ => ?_⟩
  obtain ⟨B,hB,htrim⟩ := htrim κ ⟨hκ.1,hκ.2.trans (min_le_left _ _)⟩
  let q₀ : ℝ := (2 : ℝ)^(-(15/16 : ℝ))
  have hq₀ : 0 < q₀ := by dsimp [q₀]; positivity
  have hq₁ : q₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let σ := max 1 (Real.sqrt (2 * B / (1-q₀)))
  have hσ : 1 ≤ σ := le_max_left _ _
  have hsB : B * (σ^2)⁻¹ ≤ (1-q₀)/2 := by
    have hsq : 2 * B / (1-q₀) ≤ σ^2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * B / (1-q₀))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    have h := (div_le_iff₀ (sub_pos.mpr hq₁)).mp hsq
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < σ^2)]
    nlinarith only [h]
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρ₁ := 16 * max 1 (σ*γ)
  have hρ₁ : 1 ≤ ρ₁ := by dsimp [ρ₁]; linarith [le_max_left 1 (σ*γ)]
  refine ⟨max ρ₁ ρ₂,hρ₁.trans (le_max_left _ _),fun ρ hρ => ?_⟩
  have hρa : ρ₁ ≤ ρ := (le_max_left _ _).trans hρ
  have hρb : ρ₂ ≤ ρ := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le (hρ₁.trans hρa)
  have hρc : 1 ≤ 7*ρ/8 := by dsimp [ρ₁] at hρa; linarith [le_max_left 1 (σ*γ)]
  have hρR : 7*ρ/8 + max 1 (σ*γ) ≤ ρ := by dsimp [ρ₁] at hρa; linarith [le_max_left 1 (σ*γ)]
  obtain ⟨ε,K,hε,hK,htail⟩ := htail κ ⟨hκ.1,hκ.2.trans (min_le_right _ _)⟩ ρ hρb
  refine ⟨ε,(1+q₀)/2,B*K,hε,by linarith,by linarith,mul_pos hB hK,?_⟩
  intro k L hL N hN hm z hz hζ t δ hδ hsmall f V hV g
  have hLp : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hmesh : (L / (2 : ℝ)^(k+1)) / N ≤ H := by
    have hg : L / N ≤ H := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [H,mul_comm] using hm)
    exact (div_le_div_of_nonneg_right
      (div_le_self hLp.le (one_le_pow₀ (by norm_num))) (Nat.cast_nonneg _)).trans hg
  let Q : Algebra (taylorJetDim N) := f • taylorJetQuartic N
  let W n := V k n + if n = 0 then Q else 0
  let u := δ + |t| * ρ^4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let cell := (L/N)^2
  obtain ⟨M,_,hMe,hM,hMb⟩ := P.orderedTaylorHistoryOrder_input_supportMass c0 L N k z t δ hδ hκ.1.le hρ0 hV
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) (P.shellCovariance c0 L k (z k))
  let U n := siteLogCoefficient C (V k n) 1 - V k n
  let T n := siteLogTotalOrderTail C W (n+1)
  have hT i : (∑' n, taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) (T n) i) ≤
      ENNReal.ofReal (K*u^2*cell) := by
    have hb := htail (z k) hz k hLp hN hm W M hMe (fun S => (hM S).le)
      u hu hsmall hMb i
    dsimp only at hb
    refine le_trans ?_ hb
    exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun m => taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) (siteLogTotalOrderTail C W m) i)
  have hU i : (∑' n, taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) (U n) i) ≤
      ENNReal.ofReal ((σ^2)⁻¹*δ*cell) := by
    refine (P.orderedTaylorHistoryOrder_contraction_mass_le c0 hc hLp N k z f hz
      hκ.1.le hσ hρc hρR i).trans ?_
    rw [show (σ^2)⁻¹*δ*cell = (σ^2)⁻¹*(δ*cell) by ring, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (hV i)
  let ζ := 1+z (k+1)
  have hζ' : ‖ζ-1‖ ≤ 1/96 := by simpa only [ζ,add_sub_cancel_left] using hζ
  let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
  have hRT i := htrim k hL taylorTrimLegLexRank hN hmesh hρ0 ζ hζ' T
    (K*u^2*cell) (by positivity) hT i
  have hRU i := htrim k hL taylorTrimLegLexRank hN hmesh hρ0 ζ hζ' U
    ((σ^2)⁻¹*δ*cell) (by positivity) hU i
  have hCV i := (P.orderedTaylorHistoryOrder_carry_mass_le c0 hLp N k z f hκ.1.le hζ i).trans
    (mul_le_mul' (le_refl _) (hV i))
  have hn n : V (k+1) n = taylorJetGridAverage N
      (siteRescaleEven ζ⁻¹ (V k n) + (siteRescaleEven ζ⁻¹ (R (U n)) + siteRescaleEven ζ⁻¹ (R (T n)))) := by
    change siteRescaleEven (1+z (k+1))⁻¹
      (P.orderedTaylorHistoryOrder c0 L N z f (k+1) n) = _
    rw [P.orderedTaylorHistoryOrder_normalized_succ_split c0 hc hLp hN z f k n,
      siteRescaleEven_taylorJetGridAverage]
    simp only [U,T,R,ζ,W,V,C,Q,map_add]
  simp only [hn]
  apply taylorJetDiameterPhysicalActivity_gridAverage_mass_le L hN
  intro i
  refine (taylorJetDiameterPhysicalActivity_add_mass_le L (k+1) κ ρ _ _ i).trans ?_
  refine (add_le_add (hCV i) ((taylorJetDiameterPhysicalActivity_add_mass_le L (k+1) κ ρ _ _ i).trans
    (add_le_add (hRU i) (hRT i)))).trans ?_
  rw [← ENNReal.ofReal_mul hq₀.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcoef := mul_le_mul_of_nonneg_right hsB (mul_nonneg hδ (sq_nonneg (L/N)))
  dsimp only [cell,u] at *
  nlinarith only [hcoef]

/-- The absolute order mass of the correction-free prefix stays in one
quadratic ball for every terminal shell and every volume in the dyadic
window. The estimate holds for any prescribed small ratio history,
including the actual pure-local one. -/
theorem orderedTaylorHistoryOrder_prefix_mass_of_smallRatios (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin, ∃ a D : ℝ, 0 < a ∧ 0 < D ∧
      ∀ (t : ℝ), |t| < a → ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
      ∀ {N : ℕ}, 0 < N → L ≤ N*(Real.pi/c0) →
      ∀ z : ℕ → ℂ,
      let f := (t : ℂ)*((L : ℂ)/N)^2
      let V n := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k n)
      (∀ j ≤ k, ‖z j‖ ≤ 1/96) → ∀ g,
      (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (V n) g) ≤
        ENNReal.ofReal ((D*t^2)*(L/N)^2) := by
  obtain ⟨κmax,hκmax,hstep⟩ := P.orderedTaylorHistoryOrder_mass_step_le_of_small c0 hc
  refine ⟨κmax,hκmax,fun κ hκ => ?_⟩
  obtain ⟨ρmin,hρmin,hstep⟩ := hstep κ hκ
  refine ⟨ρmin,hρmin,fun ρ hρ => ?_⟩
  obtain ⟨ε,q,B,hε,hq,hq1,hB,hstep⟩ := hstep ρ hρ
  have hA : 0 < ρ^4 := pow_pos (zero_lt_one.trans_le (hρmin.trans hρ)) _
  obtain ⟨a,D,ha,hD,hbudget⟩ := taylorRestart_quadratic_budget_of_tail hq.le hq1 hA hB
    (le_rfl : (0 : ℝ) ≤ 0) hε
  refine ⟨a,D,ha,hD,?_⟩
  intro t ht k L hL N hN hm z f V hz
  let δ := D*t^2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hb := hbudget t ht δ hδ (le_rfl : δ ≤ D*t^2)
  simp only [zero_mul,add_zero,mul_comm (ρ^4) |t|] at hb
  induction k with
  | zero =>
    simp [V, orderedTaylorHistoryOrder, taylorJetDiameterPhysicalActivity, rootedJetActivity]
  | succ k ih =>
    have hLk : (2 : ℝ)^k ≤ L := (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)).trans hL
    have hzk := hz k (Nat.le_succ k)
    have hpre := ih hLk (fun j hj => hz j (hj.trans (Nat.le_succ k)))
    intro g
    have hs := hstep k hLk hN hm z (hzk.trans (by norm_num)) (hz (k+1) le_rfl)
      t δ hδ hb.1 hpre g
    exact hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb.2 (sq_nonneg _)))

end TiltedIsing.Impl.Reference.GMT20Parameters

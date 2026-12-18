-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalRiemannSum
import Mathlib.Tactic

/-! # Limits of compactly supported loop sums

After momentum conservation is solved, each independent loop momentum
ranges over an antiperiodic lattice. This uses the centered Riemann
sum for a rescaled and half-cell shifted grid, with compact support
in the loop variables. It is an internal limit step.
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters

private def momentumGridLabel (N : ℕ) (j : Fin N × Fin N) : ℤ × ℤ :=
  ((j.1.val : ℤ) - (N / 2 : ℕ), (j.2.val : ℤ) - (N / 2 : ℕ))

private theorem momentumGridLabel_injective (N : ℕ) :
    Function.Injective (momentumGridLabel N) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [momentumGridLabel] at h₁ h₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem irModes_mem_momentumGridLabel_range {c0 L : ℝ} {N : ℕ}
    (hfit : 2 * irBoxRadius c0 L + 2 ≤ (N : ℤ))
    {m : ℤ × ℤ} (hm : m ∈ irModes c0 L) :
    m ∈ Set.range (momentumGridLabel N) := by
  unfold irModes at hm
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hm
  obtain ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, -⟩ := hm
  have he (n : ℤ) (ha : -(irBoxRadius c0 L) ≤ n) (hb : n ≤ irBoxRadius c0 L) :
      ∃ j : Fin N, (j.val : ℤ) - (N / 2 : ℕ) = n := by
    let i := n + ((N / 2 : ℕ) : ℤ)
    have hi : 0 ≤ i := by dsimp only [i]; omega
    have hlt : i.toNat < N := by dsimp only [i] at *; omega
    exact ⟨⟨i.toNat, hlt⟩, by dsimp only [i] at *; omega⟩
  obtain ⟨i, hi⟩ := he _ h₁ h₂
  obtain ⟨j, hj⟩ := he _ h₃ h₄
  exact ⟨(i,j), Prod.ext hi hj⟩

private theorem sum_momentumGrid_eq_sum_irModes {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L)
    {N r : ℕ} (hfit : 2 * irBoxRadius c0 L + 2 ≤ (N : ℤ))
    (F : (Fin r → ℝ × ℝ) → ℂ)
    (hF : ∀ p, (∃ j, c0 ≤ planeNorm (p j)) → F p = 0) :
    ∑ τ : Fin r → Fin N × Fin N, F (fun j => adaptedMode L (momentumGridLabel N (τ j))) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin r => irModes c0 L),
        F (fun j => adaptedMode L (m j)) := by
  classical
  let e : (Fin r → Fin N × Fin N) ↪ (Fin r → ℤ × ℤ) :=
    ⟨fun τ j => momentumGridLabel N (τ j),
      fun a b h => funext fun j => momentumGridLabel_injective N (congrFun h j)⟩
  have hsub : Fintype.piFinset (fun _ : Fin r => irModes c0 L) ⊆ Finset.univ.map e := by
    intro m hm
    have hj (i : Fin r) := irModes_mem_momentumGridLabel_range hfit (Fintype.mem_piFinset.mp hm i)
    let τ i := (hj i).choose
    exact Finset.mem_map.mpr ⟨τ, Finset.mem_univ _, funext fun i => (hj i).choose_spec⟩
  change ∑ τ, F (fun j => adaptedMode L (e τ j)) = _
  rw [← Finset.sum_map (f := fun m => F (fun j => adaptedMode L (m j))) (e := e)]
  symm
  refine Finset.sum_subset hsub fun m _ hm => hF _ ?_
  rw [Fintype.mem_piFinset, not_forall] at hm
  obtain ⟨j, hj⟩ := hm
  exact ⟨j, le_planeNorm_of_not_mem_irModes hc hL hj⟩

/-- A fixed collection of independent loop momenta has the continuum
Riemann limit. The integrand may vary with the volume and with moving
external momenta. Only its uniform compact support, size bound and
convergence along moving loop momenta are required. -/
theorem tendsto_antiperiodic_loopSum_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : ι → ℝ) (hT : Tendsto T l atTop) {r : ℕ} {c0 B : ℝ} (hc : 0 < c0) (hB : 0 ≤ B)
    (F : ι → (Fin r → ℝ × ℝ) → ℂ) (G : (Fin r → ℝ × ℝ) → ℂ)
    (hzero : ∀ᶠ L in l, ∀ p, (∃ i, c0 ≤ planeNorm (p i)) → F L p = 0)
    (hbound : ∀ᶠ L in l, ∀ p, ‖F L p‖ ≤ B)
    (hconv : ∀ u q, Tendsto q l (𝓝 u) → Tendsto (fun L => F L (q L)) l (𝓝 (G u))) :
    Tendsto (fun L => ((2 * Real.pi / T L : ℝ) : ℂ)^(2*r) *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin r => irModes c0 (T L)),
        F L (fun j => adaptedMode (T L) (m j))) l (𝓝 (∫ u, G u)) := by
  let x (L : ι) := (T L)^2 / (2*Real.pi)
  let N (L : ι) := ⌈x L⌉₊
  let a (L : ι) := (N L : ℝ) / x L
  let d (L : ι) := 2*Real.pi / T L
  let v : Fin r → ℝ × ℝ := fun _ => (1,1)
  let s (L : ι) := (d L/2) • v
  let A (L : ι) (u : Fin r → ℝ × ℝ) := a L • u + s L
  have hx : Tendsto x l atTop :=
    (tendsto_div_const_atTop_of_pos (by positivity : 0 < 2*Real.pi)).2
      ((tendsto_pow_atTop two_ne_zero).comp hT)
  have ha : Tendsto a l (𝓝 1) := tendsto_nat_ceil_div_atTop.comp hx
  have hd : Tendsto d l (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have hs : Tendsto s l (𝓝 (0 : Fin r → ℝ × ℝ)) := by
    simpa only [s, zero_div, zero_smul] using (hd.div_const 2).smul (tendsto_const_nhds (x := v))
  have hN : ∀ᶠ L in l, 0 < N L := by
    filter_upwards [hx (eventually_ge_atTop (1 : ℝ))] with L hL
    exact Nat.ceil_pos.mpr (zero_lt_one.trans_le hL)
  have heq {L : ι} (hL : 0 < T L) (hNL : 0 < N L) : a L * (T L/N L) = d L := by
    have hNc : (N L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNL.ne'
    dsimp only [a, x, d]
    field_simp
  have hmesh : Tendsto (fun L : ι => T L/N L) l (𝓝 0) := by
    have hq : Tendsto (d / a) l (𝓝 0) := by
      simpa only [zero_div] using hd.div ha one_ne_zero
    refine hq.congr' ?_
    filter_upwards [hT (eventually_gt_atTop (0 : ℝ)), hN] with L hL hNL
    change 0 < T L at hL
    have haL : 0 < a L := by
      have : (0 : ℝ) < N L := Nat.cast_pos.mpr hNL
      dsimp only [a, x]
      positivity
    change d L / a L = T L/N L
    rw [div_eq_iff haL.ne', mul_comm, heq hL hNL]
  have hA u q (hq : Tendsto q l (𝓝 u)) : Tendsto (fun L => A L (q L)) l (𝓝 u) := by
    simpa only [A, one_smul, add_zero] using (ha.smul hq).add hs
  let p : ℝ := ((2*r : ℕ) : ℝ) + 1
  let C : ℝ := 2*(c0+1)
  have hp : ((2*r : ℕ) : ℝ) < p := lt_add_one _
  have hK : 0 ≤ B * (1+C)^p := by dsimp only [C]; positivity
  have hGrid := tendsto_gridSum_filter T hT N (fun L u => F L (A L u)) G hN hmesh hp hK
    (hbd := ?_) (fun u q hq => hconv u _ (hA u q hq))
  · have ha' : Tendsto (fun L => ((a L : ℝ) : ℂ) ^ (2*r)) l (𝓝 1) := by
      simpa only [Function.comp_apply, Complex.ofReal_one, one_pow] using (Complex.continuous_ofReal.tendsto 1 |>.comp ha).pow (2*r)
    have hproduct := ha'.mul hGrid
    rw [one_mul] at hproduct
    refine hproduct.congr' ?_
    have hfit : ∀ᶠ L in l, 2 * irBoxRadius c0 (T L) + 2 ≤ (N L : ℤ) := by
      filter_upwards [hT (eventually_ge_atTop (1 : ℝ)), hT (eventually_ge_atTop (2*c0+12*Real.pi))] with L hL hLc
      change 1 ≤ T L at hL
      change 2*c0+12*Real.pi ≤ T L at hLc
      have hC := Int.ceil_lt_add_one (c0*T L/(2*Real.pi))
      have hN' := Nat.le_ceil (x L)
      have hineq : (2*c0+12*Real.pi)*T L ≤ (T L)^2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hLc (zero_le_one.trans hL)
      have hp' : 0 < 2*Real.pi := by positivity
      have haux : 2*(c0*T L/(2*Real.pi))+6 ≤ x L := by
        dsimp only [x]
        apply (le_div_iff₀ hp').2
        have h := (div_mul_cancel₀ (c0*T L) hp'.ne')
        nlinarith only [hineq, h, mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 12*Real.pi)]
      have hr : ((2 * irBoxRadius c0 (T L) + 2 : ℤ) : ℝ) ≤ (N L : ℝ) := by
        unfold irBoxRadius N
        push_cast
        linarith
      exact_mod_cast hr
    filter_upwards [hT (eventually_gt_atTop (0 : ℝ)), hN, hzero, hfit] with L hL hNL hz hf
    have hgrid (τ : Fin r → Fin (N L) × Fin (N L)) :
        A L (gridTuple (T L) (N L) τ) = fun j => adaptedMode (T L) (momentumGridLabel (N L) (τ j)) := by
      funext j
      ext <;> simp only [A, s, v, Pi.add_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul, gridTuple, centredPoint, adaptedMode, momentumGridLabel,
        Int.cast_sub, Int.cast_natCast, mul_one, ← mul_assoc, heq hL hNL] <;> dsimp only [d] <;> ring
    simp_rw [hgrid]
    rw [← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, heq hL hNL,
      sum_momentumGrid_eq_sum_irModes hc hL hf _ hz]
  · filter_upwards [hzero, hbound, ha.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)),
      hs.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using zero_lt_one :
        ‖(0 : Fin r → ℝ × ℝ)‖ < (1 : ℝ)))] with L hz hb haL hsL
    intro τ
    let u := gridTuple (T L) (N L) τ
    by_cases hu : ∃ i, c0 ≤ planeNorm (A L u i)
    · rw [hz _ hu, norm_zero]
      positivity
    · push Not at hu
      have hn : ‖A L u‖ ≤ c0 := by
        refine (pi_norm_le_iff_of_nonneg hc.le).2 fun i => ?_
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le ((abs_fst_le_planeNorm _).trans (hu i).le)
          ((abs_snd_le_planeNorm _).trans (hu i).le)
      have hnorm : a L * ‖u‖ ≤ c0 + 1 := by
        simpa only [A, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (show 0 < a L by linarith)] using
          (norm_sub_le (A L u) (s L)).trans (add_le_add hn hsL.le)
      have hle : ‖u‖ ≤ C := by dsimp only [C]; nlinarith [norm_nonneg u]
      have hp' : 0 ≤ p := (Nat.cast_nonneg _).trans hp.le
      have hm : (1+‖u‖)^p ≤ (1+C)^p :=
        Real.rpow_le_rpow (by positivity) (by linarith) hp'
      have hpos : 0 < (1+‖u‖)^p := Real.rpow_pos_of_pos (by positivity) _
      change ‖F L (A L u)‖ ≤ B*(1+C)^p * (1+‖u‖)^(-p)
      rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖u‖), ← div_eq_mul_inv, le_div_iff₀ hpos]
      exact mul_le_mul (hb _) hm (by positivity) hB

/-- A fixed collection of independent loop momenta has the continuum
Riemann limit. The integrand may vary with the volume and with moving
external momenta. Only its uniform compact support, size bound and
convergence along moving loop momenta are required. -/
theorem tendsto_antiperiodic_loopSum {r : ℕ} {c0 B : ℝ} (hc : 0 < c0) (hB : 0 ≤ B)
    (F : ℝ → (Fin r → ℝ × ℝ) → ℂ) (G : (Fin r → ℝ × ℝ) → ℂ)
    (hzero : ∀ᶠ L in atTop, ∀ p, (∃ i, c0 ≤ planeNorm (p i)) → F L p = 0)
    (hbound : ∀ᶠ L in atTop, ∀ p, ‖F L p‖ ≤ B)
    (hconv : ∀ u q, Tendsto q atTop (𝓝 u) → Tendsto (fun L => F L (q L)) atTop (𝓝 (G u))) :
    Tendsto (fun L => ((2 * Real.pi / L : ℝ) : ℂ)^(2*r) *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin r => irModes c0 L),
        F L (fun j => adaptedMode L (m j))) atTop (𝓝 (∫ u, G u)) :=
  tendsto_antiperiodic_loopSum_filter id tendsto_id hc hB F G hzero hbound hconv

end TiltedIsing.Impl.Reference

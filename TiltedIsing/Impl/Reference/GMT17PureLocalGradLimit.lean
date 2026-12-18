-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalQuadLimit
import Mathlib.Tactic

/-!
# Order-by-order limits of the gradient readouts of the first effective potential

Clause (i) of the construction lemma at the first step, gradient readouts
`grad_c = (L/4π)(ŵ(p₀₀) − ŵ(p_{m₁}) + ŵ(p_{m₂}) − ŵ(p₋₁₋₁))` (`c = 1`: `m₁ = (−1,0)`, `m₂ = (0,−1)`;
`c = 2`: exchanged). Every order of this combination converges as `L → ∞`
(`tendsto_gradReadoutTerm`): by `firstReadoutTerm_pair_eq` it is a rooted Riemann sum of
`(L/4π)·(combination of the four two-point integrands)`; the combination of plane waves
`(L/4π)Σ_m ±e^{i p_m·d}` is bounded by `|d_c|` and converges continuously to `i d_c` (first-order
expansion of the exponential), so the integrand has the majorant `4K‖y‖(1+‖y‖)^{-(2r+2)}` and
converges continuously; `tendsto_gridSum` concludes (GMT20 App. B, A. Giuliani,
V. Mastropietro, F. L. Toninelli, arXiv:1904.07526).

NOT in this file: the volume-uniform geometric bound of the orders (the summed gradient bound), which
Tannery's theorem needs to conclude the convergence of the gradient readouts themselves.

## Statement

* `norm_gradPhaseC_le` (PROVEN): `‖(L/4π) Σ_m ±e^{i p_m·d}‖ ≤ |d_c|` for `L > 0`.
* `tendsto_gradPhaseC` (PROVEN): `d_L → d` ⇒ `(L/4π) Σ_m ±e^{i p_m(L)·d_L} → i d_c`.
* `tendsto_gradReadoutTerm` (PROVEN, premise `0 < c₀`): for every `c, ω, t, n`,
 `(L/4π) Σ_m ±pairReadoutTerm(m, n)` converges as `L → ∞`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

/-- The first middle mode of the centered difference in direction `c` (`true`: first coordinate). -/
def gradMode₁ (c : Bool) : ℤ × ℤ := if c then (-1, 0) else (0, -1)

/-- The second middle mode of the centered difference in direction `c`. -/
def gradMode₂ (c : Bool) : ℤ × ℤ := if c then (0, -1) else (-1, 0)

/-- The centered-difference combination `f(0,0) − f(m₁) + f(m₂) − f(−1,−1)`. -/
def gradCombo {α : Type*} [AddCommGroup α] (c : Bool) (f : ℤ × ℤ → α) : α :=
  f (0, 0) - f (gradMode₁ c) + f (gradMode₂ c) - f (-1, -1)

/-- The coordinate `c` of a vector. -/
def crd (c : Bool) (d : ℝ × ℝ) : ℝ := if c then d.1 else d.2

/-- The plane-wave combination `(L/4π) Σ_m ±e^{i p_m·d}`. -/
noncomputable def gradPhaseC (c : Bool) (L : ℝ) (d : ℝ × ℝ) : ℂ :=
  ((L : ℂ) / (4 * Real.pi)) * gradCombo c (fun m => phaseExp (adaptedMode L m) d)

theorem gradPhaseC_false (L : ℝ) (d : ℝ × ℝ) :
    gradPhaseC false L d = gradPhaseC true L d.swap := by
  simp only [gradPhaseC, gradCombo, gradMode₁, gradMode₂, phaseExp, momentumPairing, adaptedMode,
    Prod.fst_swap, Prod.snd_swap]
  congr 1
  push_cast
  ring_nf

/-- **The plane-wave combination is bounded by the displacement** (PROVEN). -/
theorem norm_gradPhaseC_le (c : Bool) {L : ℝ} (hL : 0 < L) (d : ℝ × ℝ) :
    ‖gradPhaseC c L d‖ ≤ |crd c d| := by
  have key : ∀ d : ℝ × ℝ, ‖gradPhaseC true L d‖ ≤ |d.1| := by
    intro d
    have h := norm_gradPhase_le hL d
    have hcd := circDist_le_abs L d.1
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [gradPhaseC, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      show ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi by
        rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]]
    have hcomb : gradCombo true (fun m => phaseExp (adaptedMode L m) d) =
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, 0)) d : ℂ)) -
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, 0)) d : ℂ)) +
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, -1)) d : ℂ)) -
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, -1)) d : ℂ)) := rfl
    rw [hcomb]
    calc L / (4 * Real.pi) * ‖_‖ ≤ L / (4 * Real.pi) * (4 * Real.pi * circDist L d.1 / L) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = circDist L d.1 := by field_simp
      _ ≤ |d.1| := hcd
  cases c
  · rw [gradPhaseC_false]; exact key d.swap
  · exact key d

/-- First-order expansion: `L (e^{i x_L/L} − 1) → i x` when `x_L → x`. -/
theorem tendsto_mul_exp_sub_one {x : ℝ → ℝ} {x₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun L : ℝ => (L : ℂ) * (Complex.exp (Complex.I * ((x L / L : ℝ) : ℂ)) - 1)) atTop
      (𝓝 (Complex.I * x₀)) := by
  have hlin : Tendsto (fun L : ℝ => Complex.I * (x L : ℂ)) atTop (𝓝 (Complex.I * x₀)) :=
    (Complex.continuous_ofReal.tendsto x₀).comp hx |>.const_mul _
  have hbdd : ∀ᶠ L in atTop, |x L| ≤ |x₀| + 1 := by
    filter_upwards [(hx.eventually (Metric.ball_mem_nhds x₀ one_pos))] with L hL
    rw [Real.dist_eq] at hL
    have := abs_sub_abs_le_abs_sub (x L) x₀
    linarith
  have herr : Tendsto (fun L : ℝ => (L : ℂ) * (Complex.exp (Complex.I * ((x L / L : ℝ) : ℂ)) - 1) -
      Complex.I * (x L : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun L : ℝ => (|x₀| + 1) ^ 2 / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hbdd, eventually_ge_atTop (|x₀| + 1)] with L hL hL'
    have hL0 : 0 < L := by linarith [abs_nonneg x₀]
    set h : ℂ := Complex.I * ((x L / L : ℝ) : ℂ)
    have hh : ‖h‖ = |x L| / L := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hL0]
    have hh1 : ‖h‖ ≤ 1 := by
      rw [hh, div_le_one hL0]; linarith
    have hexp := Complex.norm_exp_sub_one_sub_id_le hh1
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    have hrw : (L : ℂ) * (Complex.exp h - 1) - Complex.I * (x L : ℂ) =
        (L : ℂ) * (Complex.exp h - 1 - h) := by
      simp only [h]
      push_cast
      field_simp
    rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
    calc L * ‖Complex.exp h - 1 - h‖ ≤ L * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hexp hL0.le
      _ = |x L| ^ 2 / L := by rw [hh]; field_simp
      _ ≤ (|x₀| + 1) ^ 2 / L := by gcongr
  simpa using herr.add hlin

/-- **The plane-wave combination converges to the displacement** (PROVEN). -/
theorem tendsto_gradPhaseC (c : Bool) {d : ℝ → ℝ × ℝ} {d₀ : ℝ × ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun L => gradPhaseC c L (d L)) atTop (𝓝 (Complex.I * crd c d₀)) := by
  have hpiC : (4 * Real.pi : ℂ) ≠ 0 := by
    rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  -- one plane wave
  have hone : ∀ m : ℤ × ℤ, Tendsto (fun L : ℝ => (L : ℂ) * (phaseExp (adaptedMode L m) (d L) - 1))
      atTop (𝓝 (Complex.I * (momentumPairing
        (2 * Real.pi * ((m.1 : ℝ) + 1 / 2), 2 * Real.pi * ((m.2 : ℝ) + 1 / 2)) d₀ : ℂ))) := by
    intro m
    have hx : Tendsto (fun L => momentumPairing
        (2 * Real.pi * ((m.1 : ℝ) + 1 / 2), 2 * Real.pi * ((m.2 : ℝ) + 1 / 2)) (d L)) atTop
        (𝓝 (momentumPairing
          (2 * Real.pi * ((m.1 : ℝ) + 1 / 2), 2 * Real.pi * ((m.2 : ℝ) + 1 / 2)) d₀)) := by
      unfold momentumPairing
      exact ((continuous_fst.tendsto d₀).comp hd |>.const_mul _).add
        ((continuous_snd.tendsto d₀).comp hd |>.const_mul _)
    refine (tendsto_mul_exp_sub_one hx).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    congr 2
    simp only [phaseExp, momentumPairing, adaptedMode]
    congr 2
    push_cast
    field_simp
  have hcomb := (((hone (0, 0)).sub (hone (gradMode₁ c))).add (hone (gradMode₂ c))).sub
    (hone (-1, -1))
  have hval : (Complex.I * (momentumPairing (2 * Real.pi * (((0 : ℤ) : ℝ) + 1 / 2),
        2 * Real.pi * (((0 : ℤ) : ℝ) + 1 / 2)) d₀ : ℂ) -
      Complex.I * (momentumPairing (2 * Real.pi * (((gradMode₁ c).1 : ℝ) + 1 / 2),
        2 * Real.pi * (((gradMode₁ c).2 : ℝ) + 1 / 2)) d₀ : ℂ) +
      Complex.I * (momentumPairing (2 * Real.pi * (((gradMode₂ c).1 : ℝ) + 1 / 2),
        2 * Real.pi * (((gradMode₂ c).2 : ℝ) + 1 / 2)) d₀ : ℂ) -
      Complex.I * (momentumPairing (2 * Real.pi * (((-1 : ℤ) : ℝ) + 1 / 2),
        2 * Real.pi * (((-1 : ℤ) : ℝ) + 1 / 2)) d₀ : ℂ)) / (4 * Real.pi) =
      Complex.I * crd c d₀ := by
    cases c <;> simp only [gradMode₁, gradMode₂, crd, momentumPairing, Bool.false_eq_true,
      ite_false, ite_true] <;> push_cast <;> field_simp <;> ring
  rw [← hval]
  refine (hcomb.div_const (4 * Real.pi : ℂ)).congr' (Eventually.of_forall fun L => ?_)
  simp only [gradPhaseC, gradCombo]
  field_simp
  ring

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The gradient leg factor on a formal monomial. -/
noncomputable def gradFactor (c : Bool) (r : ℕ) (w : ℤˣ) (L : ℝ) (Y : Fin (r + 1) → ℝ × ℝ)
    (S : Finset (Fin (2 * (2 * (r + 1))))) : ℂ :=
  ((L : ℂ) / (4 * Real.pi)) * gradCombo c (fun m => pairFactor r w (adaptedMode L m) Y S)

/-- Its limit `i(δ₀₁ d_c − δ₁₀ (−d)_c)`. -/
noncomputable def gradFactorLim (c : Bool) (r : ℕ) (w : ℤˣ) (Y : Fin (r + 1) → ℝ × ℝ)
    (S : Finset (Fin (2 * (2 * (r + 1))))) : ℂ :=
  if h : S.card = 2 then
    legPairInd w (quarticLeg (occOf r (S.orderEmbOfFin h 0)))
        (quarticLeg (occOf r (S.orderEmbOfFin h 1))) *
      (Complex.I * crd c (Y (quarticOwner r (occOf r (S.orderEmbOfFin h 1))) -
        Y (quarticOwner r (occOf r (S.orderEmbOfFin h 0))))) -
    legPairInd w (quarticLeg (occOf r (S.orderEmbOfFin h 1)))
        (quarticLeg (occOf r (S.orderEmbOfFin h 0))) *
      (Complex.I * crd c (Y (quarticOwner r (occOf r (S.orderEmbOfFin h 0))) -
        Y (quarticOwner r (occOf r (S.orderEmbOfFin h 1)))))
  else 0

theorem gradFactor_eq (c : Bool) (r : ℕ) (w : ℤˣ) (L : ℝ) (Y : Fin (r + 1) → ℝ × ℝ)
    (S : Finset (Fin (2 * (2 * (r + 1))))) :
    gradFactor c r w L Y S = if h : S.card = 2 then
      legPairInd w (quarticLeg (occOf r (S.orderEmbOfFin h 0)))
          (quarticLeg (occOf r (S.orderEmbOfFin h 1))) *
        gradPhaseC c L (Y (quarticOwner r (occOf r (S.orderEmbOfFin h 1))) -
          Y (quarticOwner r (occOf r (S.orderEmbOfFin h 0)))) -
      legPairInd w (quarticLeg (occOf r (S.orderEmbOfFin h 1)))
          (quarticLeg (occOf r (S.orderEmbOfFin h 0))) *
        gradPhaseC c L (Y (quarticOwner r (occOf r (S.orderEmbOfFin h 0))) -
          Y (quarticOwner r (occOf r (S.orderEmbOfFin h 1))))
    else 0 := by
  unfold gradFactor gradPhaseC gradCombo pairFactor
  split_ifs <;> ring

theorem norm_crd_le (c : Bool) (d : ℝ × ℝ) : |crd c d| ≤ ‖d‖ := by
  unfold crd
  split_ifs
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_fst_le d)
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_snd_le d)

theorem norm_rootedPos_le {r : ℕ} (y : Fin r → ℝ × ℝ) (v : Fin (r + 1)) :
    ‖rootedPos y v‖ ≤ ‖y‖ := by
  refine Fin.cases ?_ (fun k => ?_) v
  · simp [rootedPos]
  · simp only [rootedPos, Fin.cons_succ]; exact norm_le_pi_norm y k

theorem norm_gradFactor_le (c : Bool) (r : ℕ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (y : Fin r → ℝ × ℝ) (S : Finset (Fin (2 * (2 * (r + 1))))) :
    ‖gradFactor c r w L (rootedPos y) S‖ ≤ 4 * ‖y‖ := by
  have hd : ∀ a b : Fin (r + 1), ‖gradPhaseC c L (rootedPos y a - rootedPos y b)‖ ≤ 2 * ‖y‖ := by
    intro a b
    refine (norm_gradPhaseC_le c hL _).trans ((norm_crd_le c _).trans ?_)
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_rootedPos_le y a, norm_rootedPos_le y b]
  rw [gradFactor_eq]
  split_ifs with h
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := norm_legPairInd_le w (quarticLeg (occOf r (S.orderEmbOfFin h 0)))
      (quarticLeg (occOf r (S.orderEmbOfFin h 1)))
    have h2 := norm_legPairInd_le w (quarticLeg (occOf r (S.orderEmbOfFin h 1)))
      (quarticLeg (occOf r (S.orderEmbOfFin h 0)))
    have e1 := hd (quarticOwner r (occOf r (S.orderEmbOfFin h 1)))
      (quarticOwner r (occOf r (S.orderEmbOfFin h 0)))
    have e2 := hd (quarticOwner r (occOf r (S.orderEmbOfFin h 0)))
      (quarticOwner r (occOf r (S.orderEmbOfFin h 1)))
    nlinarith [norm_nonneg (legPairInd w (quarticLeg (occOf r (S.orderEmbOfFin h 0)))
      (quarticLeg (occOf r (S.orderEmbOfFin h 1)))), norm_nonneg (legPairInd w
      (quarticLeg (occOf r (S.orderEmbOfFin h 1))) (quarticLeg (occOf r (S.orderEmbOfFin h 0)))),
      norm_nonneg (gradPhaseC c L (rootedPos y (quarticOwner r (occOf r (S.orderEmbOfFin h 1))) -
        rootedPos y (quarticOwner r (occOf r (S.orderEmbOfFin h 0))))),
      norm_nonneg (gradPhaseC c L (rootedPos y (quarticOwner r (occOf r (S.orderEmbOfFin h 0))) -
        rootedPos y (quarticOwner r (occOf r (S.orderEmbOfFin h 1)))))]
  · rw [norm_zero]; positivity

theorem tendsto_gradFactor (c : Bool) (r : ℕ) (w : ℤˣ) {Y : ℝ → Fin (r + 1) → ℝ × ℝ}
    {Y₀ : Fin (r + 1) → ℝ × ℝ} (hY : Tendsto Y atTop (𝓝 Y₀))
    (S : Finset (Fin (2 * (2 * (r + 1))))) :
    Tendsto (fun L => gradFactor c r w L (Y L) S) atTop (𝓝 (gradFactorLim c r w Y₀ S)) := by
  have hv : ∀ v, Tendsto (fun L => Y L v) atTop (𝓝 (Y₀ v)) := fun v =>
    ((continuous_apply v).tendsto Y₀).comp hY
  simp only [gradFactor_eq]
  unfold gradFactorLim
  split_ifs
  · exact (tendsto_const_nhds.mul (tendsto_gradPhaseC c ((hv _).sub (hv _)))).sub
      (tendsto_const_nhds.mul (tendsto_gradPhaseC c ((hv _).sub (hv _))))
  · exact tendsto_const_nhds

/-- The rooted gradient integrand: the centered difference of the four two-point integrands. -/
noncomputable def gradIntegrand (c : Bool) (r : ℕ) (w : ℤˣ) (G : ℤˣ → ℝ × ℝ → ℂ) (L : ℝ)
    (y : Fin r → ℝ × ℝ) : ℂ :=
  ((L : ℂ) / (4 * Real.pi)) * gradCombo c (fun m => pairIntegrand r w G (adaptedMode L m) y)

theorem gradIntegrand_eq (c : Bool) (r : ℕ) (w : ℤˣ) (G : ℤˣ → ℝ × ℝ → ℂ) (L : ℝ)
    (y : Fin r → ℝ × ℝ) :
    gradIntegrand c r w G L y = ∑ S, (monomialBasis _).coord S
      (formalCumulant r (realCovariance r G (rootedPos y))) * gradFactor c r w L (rootedPos y) S := by
  unfold gradIntegrand gradFactor gradCombo pairIntegrand
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- The limit of the rooted gradient integrand. -/
noncomputable def gradIntegrandLim (c : Bool) (r : ℕ) (w : ℤˣ) (G : ℤˣ → ℝ × ℝ → ℂ)
    (y : Fin r → ℝ × ℝ) : ℂ :=
  ∑ S, (monomialBasis _).coord S (formalCumulant r (realCovariance r G (rootedPos y))) *
    gradFactorLim c r w (rootedPos y) S

theorem norm_gradIntegrand_grid_le (hc : 0 < c0) (c : Bool) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ (N : ℕ), 0 < N → ∀ (w : ℤˣ)
      (τ' : Fin r → Fin N × Fin N),
      ‖gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L (gridTuple L N τ')‖ ≤
        K * ((1 + ‖gridTuple L N τ'‖) ^ (2 * r + 1))⁻¹ := by
  obtain ⟨K, hK0, hK⟩ := P.sum_norm_coord_rooted_le c0 hc r (2 * r + 2)
  refine ⟨4 * K, by positivity, fun L hL N hN w τ' => ?_⟩
  set y := gridTuple L N τ'
  have hL0 : 0 < L := by linarith
  rw [gradIntegrand_eq]
  have hy : 0 < 1 + ‖y‖ := by positivity
  calc ‖∑ S, (monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y))) *
          gradFactor c r w L (rootedPos y) S‖
      ≤ ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖ * (4 * ‖y‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_gradFactor_le c r w hL0 y S) (norm_nonneg _)
    _ = 4 * ‖y‖ * ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖ := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ 4 * ‖y‖ * (K * ((1 + ‖y‖) ^ (2 * r + 2))⁻¹) := by gcongr; exact hK L hL N hN τ'
    _ ≤ 4 * (1 + ‖y‖) * (K * ((1 + ‖y‖) ^ (2 * r + 2))⁻¹) := by gcongr; linarith
    _ = 4 * K * ((1 + ‖y‖) ^ (2 * r + 1))⁻¹ := by
        rw [pow_succ]; field_simp

theorem tendsto_gradIntegrand (hc : 0 < c0) (c : Bool) (r : ℕ) (w : ℤˣ)
    {q : ℝ → Fin r → ℝ × ℝ} {u : Fin r → ℝ × ℝ} (hq : Tendsto q atTop (𝓝 u)) :
    Tendsto (fun L => gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L (q L))
      atTop (𝓝 (gradIntegrandLim c r w
        (fun w => shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)) u)) := by
  have hY : Tendsto (fun L => rootedPos (q L)) atTop (𝓝 (rootedPos u)) :=
    ((continuous_rootedPos r).tendsto u).comp hq
  have hC := P.tendsto_realCovariance c0 hc hY
  simp only [gradIntegrand_eq]
  unfold gradIntegrandLim
  refine tendsto_finsetSum _ fun S _ => ?_
  exact (((continuous_coord_formalCumulant r S).tendsto _).comp hC).mul
    (tendsto_gradFactor c r w hY S)

/-- The gradient readout term of order `n`: the centered difference of the two-point terms. -/
noncomputable def gradReadoutTerm (c : Bool) (t : ℝ) (w : ℤˣ) (n : ℕ) (L : ℝ) : ℂ :=
  ((L : ℂ) / (4 * Real.pi)) * gradCombo c (fun m => P.pairReadoutTerm c0 t m w n L)

theorem gradMode_minimal (c : Bool) :
    (gradMode₁ c = (0, 0) ∨ gradMode₁ c = (-1, 0) ∨ gradMode₁ c = (0, -1) ∨
      gradMode₁ c = (-1, -1)) ∧
    (gradMode₂ c = (0, 0) ∨ gradMode₂ c = (-1, 0) ∨ gradMode₂ c = (0, -1) ∨
      gradMode₂ c = (-1, -1)) := by
  cases c <;> simp [gradMode₁, gradMode₂]

/-- **Every order of the gradient readout converges** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_gradReadoutTerm (hc : 0 < c0) (c : Bool) (t : ℝ) (w : ℤˣ) (n : ℕ) :
    ∃ a, Tendsto (P.gradReadoutTerm c0 c t w n) atTop (𝓝 a) := by
  cases n with
  | zero =>
    refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun L => ?_)⟩
    have h0 : ∀ m, P.pairReadoutTerm c0 t m w 0 L = 0 := by
      intro m
      unfold pairReadoutTerm
      split_ifs
      · have h0 : P.firstCumulant c0 t L 0 = 0 := by
          simp [firstCumulant, gaussianCovarianceJointCumulant, gaussianJointCumulant]
        rw [firstReadoutTerm, h0, map_zero, mul_zero, mul_zero]
      · rfl
    simp only [gradReadoutTerm, gradCombo, h0, sub_zero, add_zero, mul_zero]
  | succ r =>
    obtain ⟨K, hK0, hK⟩ := P.norm_gradIntegrand_grid_le c0 hc c r
    have hp : (((2 * r : ℕ) : ℝ)) < ((2 * r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (2 * r)
    have hlim := tendsto_gridSum (r := r) (limitGridSize c0)
      (fun L => gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L)
      (gradIntegrandLim c r w (fun w => shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)))
      (Eventually.of_forall fun L => limitGridSize_pos c0 L) (tendsto_limitGridSize_mesh c0) hp hK0
      (by
        filter_upwards [eventually_ge_atTop 1] with L hL τ'
        refine (hK L hL _ (limitGridSize_pos c0 L) w τ').trans (le_of_eq ?_)
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast])
      (fun u q hq => P.tendsto_gradIntegrand c0 hc c r w hq)
    refine ⟨((t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹) * _, (hlim.const_mul _).congr' ?_⟩
    obtain ⟨h₁, h₂⟩ := gradMode_minimal c
    filter_upwards [eventually_minimalMode_mem c0 hc (Or.inl rfl),
      eventually_minimalMode_mem c0 hc h₁, eventually_minimalMode_mem c0 hc h₂,
      eventually_minimalMode_mem c0 hc (Or.inr (Or.inr (Or.inr rfl))), eventually_ge_atTop 1]
      with L hm0 hm1 hm2 hm3 hL
    simp only [gradReadoutTerm, gradCombo, pairReadoutTerm, dite_eq_left hm0, dite_eq_left hm1,
      dite_eq_left hm2, dite_eq_left hm3, P.firstReadoutTerm_pair_eq c0 t hL r _ w]
    simp only [gradIntegrand, gradCombo, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    ring

end GMT20Parameters

end TiltedIsing.Impl.Reference

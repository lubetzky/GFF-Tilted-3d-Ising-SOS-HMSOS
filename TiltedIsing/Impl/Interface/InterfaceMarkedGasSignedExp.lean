-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasExp
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The exponential expansion of the mark gas (signed case)

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] ("the perturbed fiber is the sum over histories of expanded components decorated by finite multisets of contact marks. If the history has excess `E` and label `X` occurs `k_X` times, its weight is `(∏_{X: k_X>0} b_X^{k_X}/k_X!) e^{-t(E+∑_X k_X m_X)}`"): for a family `w` of real numbers
indexed by a type `κ` with `∑ |w| < ∞`, the sum over finitely supported multiplicity functions `S` of
`∏_{m ∈ supp S} w_m^{S m}/(S m)!` converges absolutely and equals `exp (∑ w)`.

The proof is the exact finite computation `∑_{S : supp S ⊆ J} ∏_{m ∈ J} f_m (S m) = ∏_{m ∈ J} ∑_l f_m l`
(`tsum_supported_prod_real`, the signed version of `tsum_supported_prod` of
`InterfaceMarkedGasExp.lean`) followed by an exhaustion by finite sets `J` (dominated convergence; the
absolute summability comes from the nonnegative bound `tsum_config_le_exp`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical ENNReal Topology
open Filter
noncomputable section

variable {κ : Type*}

/-- **Signed exact finite product formula** for the multiplicity-function sum over a finite support
window, with absolute summability. -/
theorem tsum_supported_prod_real (f : κ → ℕ → ℝ) (hf : ∀ m, Summable (fun l => ‖f m l‖))
    (J : Finset κ) :
    Summable (fun S : SuppIn J => ‖∏ m ∈ J, f m (S.1 m)‖) ∧
      ∑' S : SuppIn J, ∏ m ∈ J, f m (S.1 m) = ∏ m ∈ J, ∑' l, f m l := by
  induction J using Finset.induction_on with
  | empty =>
    have hx : ∀ b : SuppIn (∅ : Finset κ), b = ⟨0, by simp⟩ := by
      intro b
      apply Subtype.ext
      ext m
      have hb : b.1.support ⊆ ∅ := b.2
      have hb' := Finsupp.notMem_support_iff.mp (fun h => by simpa using hb h : m ∉ b.1.support)
      simp [hb']
    refine ⟨summable_of_ne_finset_zero (s := {⟨0, by simp⟩}) ?_, ?_⟩
    · intro b hb
      exact absurd (by simpa using hx b) hb
    · rw [tsum_eq_single (⟨0, by simp⟩ : SuppIn (∅ : Finset κ)) (fun b hb => (hb (hx b)).elim)]
      simp
  | insert j J hj ih =>
    obtain ⟨ihs, iht⟩ := ih
    let e := suppInInsertEquiv (κ := κ) (J := J) (j := j) hj
    let g : ℕ × SuppIn J → ℝ := fun p => f j p.1 * ∏ m ∈ J, f m (p.2.1 m)
    have hrw : ∀ S : SuppIn (insert j J),
        ∏ m ∈ insert j J, f m (S.1 m) = g (e S) := by
      intro S
      rw [Finset.prod_insert hj]
      simp only [g, e, suppInInsertEquiv, Equiv.coe_fn_mk]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have hmj : m ≠ j := fun h => hj (h ▸ hm)
      simp [Finsupp.erase_ne hmj]
    have hgs : Summable (fun p : ℕ × SuppIn J => ‖g p‖) :=
      Summable.mul_norm (f := fun l => f j l) (g := fun S : SuppIn J => ∏ m ∈ J, f m (S.1 m))
        (hf j) ihs
    refine ⟨?_, ?_⟩
    · simp_rw [hrw]
      exact (Equiv.summable_iff (f := fun p : ℕ × SuppIn J => ‖g p‖) e).mpr hgs
    · simp_rw [hrw]
      rw [Equiv.tsum_eq e g, Finset.prod_insert hj]
      have := tsum_mul_tsum_of_summable_norm (f := fun l => f j l)
        (g := fun S : SuppIn J => ∏ m ∈ J, f m (S.1 m)) (hf j) ihs
      rw [← iht]
      exact this.symm

/-- **The signed exponential expansion**: absolute summability of the multiplicity-function sum and the
identity `∑_S ∏_{m ∈ supp S} w_m^{S m}/(S m)! = exp (∑ w)`. -/
theorem tsum_config_eq_exp (w : κ → ℝ) (hw : Summable (fun m => |w m|)) :
    Summable (fun S : κ →₀ ℕ => ‖S.prod (fun m l => w m ^ l / (l.factorial : ℝ))‖) ∧
      ∑' S : κ →₀ ℕ, S.prod (fun m l => w m ^ l / (l.factorial : ℝ)) = Real.exp (∑' m, w m) := by
  set F : (κ →₀ ℕ) → ℝ := fun S => S.prod (fun m l => w m ^ l / (l.factorial : ℝ)) with hF
  -- absolute summability from the nonnegative bound
  have hnorm : ∀ S : κ →₀ ℕ, ‖F S‖ = ∏ m ∈ S.support, |w m| ^ S m / ((S m).factorial : ℝ) := by
    intro S
    simp only [hF, Finsupp.prod, norm_prod, Real.norm_eq_abs]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [abs_div, abs_pow, Nat.abs_cast]
  have hsum : Summable (fun S : κ →₀ ℕ => ‖F S‖) := by
    have hle := tsum_config_le_exp (fun m => |w m|) (fun m => abs_nonneg _) hw
    have hfin : ∑' S : κ →₀ ℕ, ENNReal.ofReal ‖F S‖ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq ?_).trans hle)
      refine tsum_congr fun S => ?_
      rw [hnorm S, ENNReal.ofReal_prod_of_nonneg (fun m _ => by positivity)]
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using this
  refine ⟨hsum, ?_⟩
  -- the finite-window sums
  let FJ : Finset κ → (κ →₀ ℕ) → ℝ := fun J S => if S.support ⊆ J then F S else 0
  have hFJ : ∀ J : Finset κ, ∑' S : κ →₀ ℕ, FJ J S = Real.exp (∑ m ∈ J, w m) := by
    intro J
    have h1 : ∑' S : κ →₀ ℕ, FJ J S = ∑' S : SuppIn J, F S.1 := by
      have := tsum_subtype ({S : κ →₀ ℕ | S.support ⊆ J}) F
      refine Eq.trans ?_ this.symm
      refine tsum_congr fun S => ?_
      simp [FJ, Set.indicator_apply]
    rw [h1]
    have h2 : ∀ S : SuppIn J, F S.1 = ∏ m ∈ J, w m ^ (S.1 m) / ((S.1 m).factorial : ℝ) := by
      intro S
      simp only [hF, Finsupp.prod]
      refine Finset.prod_subset S.2 ?_
      intro m _ hm
      have : S.1 m = 0 := Finsupp.notMem_support_iff.mp hm
      simp [this]
    simp_rw [h2]
    have hsr : ∀ m, Summable (fun l : ℕ => ‖w m ^ l / (l.factorial : ℝ)‖) := by
      intro m
      have := Real.summable_pow_div_factorial |w m|
      refine this.congr fun l => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    rw [(tsum_supported_prod_real (fun m l => w m ^ l / (l.factorial : ℝ)) hsr J).2,
      Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ => ?_
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (w m)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.tsum_eq
  -- exhaustion
  have hlim1 : Tendsto (fun J : Finset κ => ∑' S : κ →₀ ℕ, FJ J S) atTop
      (𝓝 (∑' S : κ →₀ ℕ, F S)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun S => ‖F S‖) hsum ?_ ?_
    · intro S
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop S.support] with J hJ
      simp [FJ, hJ]
    · refine Eventually.of_forall fun J S => ?_
      by_cases h : S.support ⊆ J <;> simp [FJ, h]
  have hws : Summable w := hw.of_norm
  have hlim2 : Tendsto (fun J : Finset κ => Real.exp (∑ m ∈ J, w m)) atTop
      (𝓝 (Real.exp (∑' m, w m))) := by
    have h := hws.hasSum
    have h' : Tendsto (fun J : Finset κ => ∑ m ∈ J, w m) atTop (𝓝 (∑' m, w m)) := by
      simpa [HasSum] using h
    exact (Real.continuous_exp.tendsto _).comp h'
  have : Tendsto (fun J : Finset κ => ∑' S : κ →₀ ℕ, FJ J S) atTop (𝓝 (Real.exp (∑' m, w m))) := by
    refine hlim2.congr fun J => ?_
    exact (hFJ J).symm
  exact tendsto_nhds_unique hlim1 this

end
end TiltedIsing.Impl.Interface.MarkedGas

/-!
## Statement

* Source: the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] (the exponential of a sum of commuting mark weights is the
  sum over multisets of marks, a mark of multiplicity `l` weighing `w^l/l!`).
* `tsum_config_eq_exp (w : κ → ℝ) (hw : Summable |w|)`: the family `S ↦ ∏_{m ∈ supp S} w_m^{S m}/(S m)!`
  on `κ →₀ ℕ` is absolutely summable with sum `exp (∑' w)`.  Premise: absolute summability of the weights
  (discharged at the interface marks by `interfaceMarkedGas_hmark`).  No other hypothesis.  PROVEN.
-/

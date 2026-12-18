-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCarry
public import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring
import Mathlib.Tactic

/-! # The base-vertex contraction directly at stage `j + 1`

`Packet9StagedBaseContraction` (the bound of `ν_{j+1}(D¹Φ_j y - Div_j F_j (P y))` by
`c₁ ν_j(y)`) is proved directly at stage `j + 1`, with the leg weight `a = H √(201/400)` and the
reserve `A = H` of the rooted unit-weight tree bound `stagedRootFrameTuple_mass_atRatio`, and not
through the lossy stage-`j` remainder bound `Packet9StagedRemainderBound`.

The proof is complete modulo two inputs, both named:

* `StagedMixedTupleRead` (the *presentation bridge*, NOT proved here): for every order `r ≥ 1`,
 slot `pos`, direction term `t₀` and base-vertex terms `τ₁, …, τ_r`, the mixed connected tuple
 `(r+1)!⁻¹ κ_{r+1}(t₀.value at pos; (τ_k).ordinaryValue elsewhere)` has, on the low-mode mask, the
 value of a list of terms whose weighted cost (leg weight `a`, scale `s = 2^{-j}`) is at most
 `c_r · mass_j(t₀) · ∏_k ‖coeff_k‖ stagedOrdinaryMass_k`. This is the Wick/BKAR expansion of the
 connected cumulant into the retained-subset coefficients of
 `NativePositionRetainedSubset.coefficient` evaluated in `stagedRootFrameGeometry`. The root stays
 at translation zero and the retained legs keep their absolute positions. The Haar-restored
 analogue on the transfer-conserving coordinates is the 
 `packet8_finiteWindowTransferTuple_coord_eq_logCoefficients`. The cost uses
 `stagedRootFrameTuple_mass_atRatio` and `StagedTerm.mass_carry_le_weight`;
* the cluster bound `hb` of `stagedUndividedStep_fderiv_coord_hasSum` for the direction `P y`.

Proved here: the factoring of the derivative of the undivided step
(`fderiv_stagedUndividedStep_factors`), the multilinear expansion of the order-`(r+1)` term over the
presentations of the direction and of the base vertex (`stagedMixedTuple_expand`), the cost of one
order (`stagedNuExt_order_le`), the series closure (`stagedNuExt_remainder_le`), the geometric sum
(`stagedTuple_geometric_le`) and the assembly (`packet9StagedBaseContraction_of_read`). -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal Topology
open Filter

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The mixed connected tuple vector: the coordinate `S` of `(r+1)!⁻¹ κ_{r+1}` with the direction
vector `y` in slot `pos` and the base-vertex vectors `b` in the other `r` slots. -/
def stagedMixedTuple (w : Window) (g : ℝ) (j : ℕ) {r : ℕ} (pos : Fin (r + 1))
    (y : PreparedCoords w) (b : Fin r → PreparedCoords w) : PreparedCoords w :=
  fun S => stagedCumulantTest w g j S (r + 1) (Fin.insertNth pos y b)

theorem update_const_eq_insertNth {α : Type*} {r : ℕ} (i : Fin (r + 1)) (a y : α) :
    Function.update (fun _ : Fin (r + 1) => a) i y = Fin.insertNth i y (fun _ : Fin r => a) := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨m, rfl⟩
  · simp
  · simp

theorem list_map_sum_eq_fin {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- The multilinear expansion of a form with one distinguished slot (PROVEN). -/
theorem multilinear_insertNth_sum {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {r : ℕ} (f : MultilinearMap ℂ (fun _ : Fin (r + 1) => V) W) (i : Fin (r + 1))
    {ι κ : Type*} [Fintype ι] [Fintype κ] (y : ι → V) (a : κ → V) :
    f (Fin.insertNth (α := fun _ => V) i (∑ k, y k) (fun _ => ∑ c, a c)) =
      ∑ k, ∑ p : Fin r → κ, f (Fin.insertNth (α := fun _ => V) i (y k) (fun m => a (p m))) := by
  classical
  have hslot (y' : V) (b : Fin r → V) : Fin.insertNth (α := fun _ => V) i y' b =
      Function.update (Fin.insertNth (α := fun _ => V) i (0 : V) b) i y' := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨m, rfl⟩
    · simp
    · simp
  have h1 (b : Fin r → V) : f (Fin.insertNth (α := fun _ => V) i (∑ k, y k) b) =
      ∑ k, f (Fin.insertNth (α := fun _ => V) i (y k) b) := by
    rw [hslot, f.map_update_sum Finset.univ i y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hslot (y k) b]
  let g (y' : V) : MultilinearMap ℂ (fun _ : Fin r => V) W :=
    { toFun := fun b => f (Fin.insertNth (α := fun _ => V) i y' b)
      map_update_add' := fun b m x x' => by
        have := f.map_update_add (Fin.insertNth (α := fun _ => V) i y' b) (i.succAbove m) x x'
        rw [← Fin.insertNth_update, ← Fin.insertNth_update, ← Fin.insertNth_update] at this
        convert this
      map_update_smul' := fun b m c x => by
        have := f.map_update_smul (Fin.insertNth (α := fun _ => V) i y' b) (i.succAbove m) c x
        rw [← Fin.insertNth_update, ← Fin.insertNth_update] at this
        convert this }
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (g (y k)).map_sum (fun _ c => a c)

/-- The order-`(r+1)` term with the direction presented by `l₀` in slot `i` and the base vertex
presented by `la` in the other slots is the sum of the mixed tuple vectors over the terms of `l₀`
and the `r`-tuples of terms of `la` (PROVEN; multilinearity of the cumulant). -/
theorem stagedMixedTuple_expand (w : Window) (g : ℝ) (j : ℕ) {r : ℕ} (i : Fin (r + 1))
    (l₀ la : List (StagedTerm w)) :
    (fun S => stagedCumulantTest w g j S (r + 1)
        (Function.update (fun _ => stagedOrdinaryListValue la) i (stagedListValue l₀))) =
      ∑ k : Fin l₀.length, ∑ p : Fin r → Fin la.length,
        stagedMixedTuple w g j i (l₀[k]).value (fun m => (la[p m]).ordinaryValue) := by
  classical
  funext S
  rw [update_const_eq_insertNth]
  have hla : stagedOrdinaryListValue la = ∑ k : Fin la.length, (la[k]).ordinaryValue := by
    unfold stagedOrdinaryListValue
    exact list_map_sum_eq_fin la _
  have hl0 : stagedListValue l₀ = ∑ k : Fin l₀.length, (l₀[k]).value := by
    unfold stagedListValue
    exact list_map_sum_eq_fin l₀ _
  rw [hla, hl0]
  have h := multilinear_insertNth_sum (stagedCumulantTest w g j S (r + 1)) i
    (fun k : Fin l₀.length => (l₀[k]).value) (fun c : Fin la.length => (la[c]).ordinaryValue)
  rw [h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply]
  rfl

/-- The cost constant of the order-`(r+1)` mixed tuple with one slot for the direction and `r` for
the base vertex: `(r-1)!/(r+1)! · 4^{-(r+1)} (B/Γ)^r`, the rooted tuple constant of
`stagedRootFrameTuple_mass_atRatio` with the order factor `1/(r+1)` of one slot. -/
def stagedTupleConst (B Γ : ℝ) (r : ℕ) : ℝ :=
  1 / (((r : ℝ) + 1) * r) * (B / Γ) ^ r / 4 ^ (r + 1)

/-- The weighted cost (leg weight `a = H √(201/400)` at the stage-`j` scale) of a list of terms. -/
def stagedWeightedListCost {w : Window} (H : ℝ) (j : ℕ) (l : List (StagedTerm w)) : ℝ≥0∞ :=
  (l.map fun t => ‖t.coeff‖ₑ * (ENNReal.ofReal
    ((H * Real.sqrt (201 / 400) * Real.sqrt (stagedScale j)) ^ t.f *
      (stagedScale j) ^ ordinaryJetOrder t.dirs) * t.kernel.variation Set.univ)).sum

/-- **The read of the mixed connected tuples as presentations** (the bridge from the retained-subset
coefficients in `stagedRootFrameGeometry` to terms; HEURISTIC / NOT proved,
the target of the presentation bridge): for every order `r ≥ 1`, slot `pos`, direction term `t₀` and
base-vertex terms `τ`, the mixed connected tuple has, on the low-mode mask, the value of a list of
terms whose weighted cost is at most `c_r · mass_j(t₀) · ∏_k ‖coeff_k‖ stagedOrdinaryMass_k`. -/
def StagedMixedTupleRead (w : Window) (g : ℝ) (j : ℕ) (H κ B Γ : ℝ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (pos : Fin (r + 1)) (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w),
    ∃ l : List (StagedTerm w),
      (∀ S, stagedLowModeMask w S →
        stagedMixedTuple w g j pos t₀.value (fun k => (τ k).ordinaryValue) S =
          stagedListValue l S) ∧
      stagedWeightedListCost H j l ≤ ENNReal.ofReal (stagedTupleConst B Γ r) *
        (t₀.mass H j * ∏ k, (‖(τ k).coeff‖ₑ * stagedOrdinaryMass w H κ j (τ k).dirs (τ k).kernel))

theorem stagedListValue_projection {w : Window} (l : List (StagedTerm w)) :
    stagedLowModeProjection w (stagedListValue l) = stagedListValue l := by
  induction l with
  | nil => simp [stagedListValue]
  | cons t l ih =>
    simp only [stagedListValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih, t.projection_value]

/-- One mixed tuple costs, after the field division and the stage-`(j+1)` read, at most the tuple
bound (PROVEN from the read). -/
theorem stagedNuExt_mixedTuple_le {w : Window} {g : ℝ} {j : ℕ} {H κ B Γ : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 201) (hread : StagedMixedTupleRead w g j H κ B Γ) {r : ℕ} (hr : 0 < r)
    (pos : Fin (r + 1)) (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w) :
    stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w (1 + z)⁻¹
        (stagedMixedTuple w g j pos t₀.value (fun k => (τ k).ordinaryValue)))) ≤
      ENNReal.ofReal (stagedTupleConst B Γ r) *
        (t₀.mass H j * ∏ k, (‖(τ k).coeff‖ₑ * stagedOrdinaryMass w H κ j (τ k).dirs (τ k).kernel)) := by
  obtain ⟨l, hl, hcost⟩ := hread r hr pos t₀ τ
  have hP : stagedLowModeProjection w (stagedMixedTuple w g j pos t₀.value
      (fun k => (τ k).ordinaryValue)) = stagedListValue l := by
    funext S
    rw [stagedLowModeProjection_apply]
    by_cases hS : stagedLowModeMask w S
    · rw [if_pos hS]; exact hl S hS
    · rw [if_neg hS]
      have h := congrFun (stagedListValue_projection l) S
      rw [stagedLowModeProjection_apply, if_neg hS] at h
      exact h
  rw [stagedLowModeProjection_fieldDivision, hP]
  exact (stagedNuExt_division_le_weight H j z hz l).trans hcost

/-- The projected stage-`(j+1)` presentation cost is a subadditive homogeneous gauge. -/
theorem stagedNuProj_add_le (w : Window) (H : ℝ) (j : ℕ) (x y : PreparedCoords w) :
    stagedNuExt w H j (stagedLowModeProjection w (x + y)) ≤
      stagedNuExt w H j (stagedLowModeProjection w x) +
        stagedNuExt w H j (stagedLowModeProjection w y) := by
  rw [map_add]
  exact stagedNuExt_add_le w H j _ _

theorem stagedNuProj_sum_le {ι : Type*} (w : Window) (H : ℝ) (j : ℕ) (s : Finset ι)
    (f : ι → PreparedCoords w) :
    stagedNuExt w H j (stagedLowModeProjection w (∑ i ∈ s, f i)) ≤
      ∑ i ∈ s, stagedNuExt w H j (stagedLowModeProjection w (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stagedNuExt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (stagedNuProj_add_le w H j _ _).trans (add_le_add le_rfl ih)

/-- **One order of the connected remainder** (PROVEN from the read): the order-`(r+1)` term with the
direction presented by `l₀` in slot `i` and the base vertex presented by `la` in the others costs,
after the field division and the stage-`(j+1)` read, at most `c_r · mass_j(l₀) · θ^r`, with
`θ = ∑ ‖coeff‖ stagedOrdinaryMass` the ordinary cost of `la`. -/
theorem stagedNuExt_order_le {w : Window} {g : ℝ} {j : ℕ} {H κ B Γ : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 201) (hread : StagedMixedTupleRead w g j H κ B Γ) {r : ℕ} (hr : 0 < r)
    (i : Fin (r + 1)) (l₀ la : List (StagedTerm w)) :
    stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w (1 + z)⁻¹
        (fun S => stagedCumulantTest w g j S (r + 1)
          (Function.update (fun _ => stagedOrdinaryListValue la) i (stagedListValue l₀))))) ≤
      ENNReal.ofReal (stagedTupleConst B Γ r) * (stagedListMass H j l₀ *
        (la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum ^ r) := by
  classical
  have e : stagedFieldDivision w (1 + z)⁻¹
        (fun S => stagedCumulantTest w g j S (r + 1)
          (Function.update (fun _ => stagedOrdinaryListValue la) i (stagedListValue l₀))) =
      ∑ k : Fin l₀.length, ∑ p : Fin r → Fin la.length, stagedFieldDivision w (1 + z)⁻¹
          (stagedMixedTuple w g j i (l₀[k]).value (fun m => (la[p m]).ordinaryValue)) := by
    refine (congrArg (stagedFieldDivision w (1 + z)⁻¹)
      (stagedMixedTuple_expand w g j i l₀ la)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
  refine (le_of_eq (congrArg (fun v => stagedNuExt w H (j + 1) (stagedLowModeProjection w v)) e)).trans ?_
  refine (stagedNuProj_sum_le w H (j + 1) _ _).trans ?_
  have hpow : ∑ p : Fin r → Fin la.length, ∏ m, (‖(la[p m]).coeff‖ₑ *
      stagedOrdinaryMass w H κ j (la[p m]).dirs (la[p m]).kernel) =
      (la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum ^ r := by
    have := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (Fin la.length)))
      (fun _ a => ‖(la[a]).coeff‖ₑ * stagedOrdinaryMass w H κ j (la[a]).dirs (la[a]).kernel)
    rw [Fintype.piFinset_univ] at this
    rw [← this, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      list_map_sum_eq_fin la (fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel)]
  have h1 : ∀ k : Fin l₀.length, stagedNuExt w H (j + 1) (stagedLowModeProjection w
      (∑ p : Fin r → Fin la.length, stagedFieldDivision w (1 + z)⁻¹
        (stagedMixedTuple w g j i (l₀[k]).value (fun m => (la[p m]).ordinaryValue)))) ≤
      ENNReal.ofReal (stagedTupleConst B Γ r) * ((l₀[k]).mass H j *
        (la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum ^ r) := by
    intro k
    refine (stagedNuProj_sum_le w H (j + 1) _ _).trans ?_
    calc _ ≤ ∑ p : Fin r → Fin la.length, ENNReal.ofReal (stagedTupleConst B Γ r) *
          ((l₀[k]).mass H j * ∏ m, (‖(la[p m]).coeff‖ₑ *
            stagedOrdinaryMass w H κ j (la[p m]).dirs (la[p m]).kernel)) :=
          Finset.sum_le_sum fun p _ => stagedNuExt_mixedTuple_le hz hread hr i (l₀[k]) _
      _ = ENNReal.ofReal (stagedTupleConst B Γ r) * ((l₀[k]).mass H j *
          ∑ p : Fin r → Fin la.length, ∏ m, (‖(la[p m]).coeff‖ₑ *
            stagedOrdinaryMass w H κ j (la[p m]).dirs (la[p m]).kernel)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hpow]
  calc _ ≤ ∑ k : Fin l₀.length, ENNReal.ofReal (stagedTupleConst B Γ r) * ((l₀[k]).mass H j *
        (la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum ^ r) :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, stagedListMass,
          list_map_sum_eq_fin l₀ (StagedTerm.mass H j)]

/-- The geometric sum of the order constants (PROVEN): with `x = t B / (4 Γ) ≤ 7/20` the sum over
`r ≥ 1` of `(r+1) c_r t^r` is at most `x / (4 (1 - x)) ≤ 7/52 ≤ 173/1200`. -/
theorem stagedTuple_geometric_le {B Γ t : ℝ} (hB : 0 < B) (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (hx : t * B / (4 * Γ) ≤ 7 / 20) :
    ∑' k : ℕ, ENNReal.ofReal ((((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1)) * t ^ (k + 1)) ≤
      ENNReal.ofReal (173 / 1200) := by
  set x : ℝ := t * B / (4 * Γ) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hterm (k : ℕ) : (((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1)) * t ^ (k + 1) ≤
      x ^ (k + 1) / 4 := by
    have hn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hu : x ^ (k + 1) = t ^ (k + 1) * (B / Γ) ^ (k + 1) / 4 ^ (k + 1) := by
      rw [hxdef, show t * B / (4 * Γ) = t * (B / Γ) / 4 by field_simp, div_pow, mul_pow]
    have e : (((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1)) * t ^ (k + 1) =
        x ^ (k + 1) / (4 * ((k : ℝ) + 1)) := by
      rw [hu]
      unfold stagedTupleConst
      push_cast
      rw [pow_succ (4 : ℝ) (k + 1)]
      field_simp
      ring
    rw [e]
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hgeo : Summable fun k : ℕ => x ^ (k + 1) / 4 := by
    have h1 : Summable fun k : ℕ => x ^ k := summable_geometric_of_lt_one hx0 (by linarith)
    have h2 := (h1.mul_left (x / 4))
    refine h2.congr fun k => ?_
    ring
  calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (x ^ (k + 1) / 4) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hterm k)
    _ = ENNReal.ofReal (∑' k : ℕ, x ^ (k + 1) / 4) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeo).symm
    _ ≤ ENNReal.ofReal (173 / 1200) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hs : ∑' k : ℕ, x ^ (k + 1) / 4 = x / 4 * (1 - x)⁻¹ := by
          have : (fun k : ℕ => x ^ (k + 1) / 4) = fun k => x / 4 * x ^ k := by
            funext k; ring
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one hx0 (by linarith)]
        rw [hs]
        have h1x : 0 < 1 - x := by linarith
        rw [show x / 4 * (1 - x)⁻¹ = x / (4 * (1 - x)) by field_simp, div_le_iff₀ (by positivity)]
        nlinarith

open Classical in
theorem stagedFieldDivision_projection_coord (w : Window) (c : ℂ) (u : PreparedCoords w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    stagedLowModeProjection w (stagedFieldDivision w c u) S =
      if stagedLowModeMask w S then c ^ (S.card / 2) * u S else 0 := by
  classical
  rw [stagedLowModeProjection_apply, stagedFieldDivision_apply]

/-- **The connected remainder in total** (PROVEN from the read and the cumulant series): if the
coordinates of the derivative `D` of the undivided step at the base point are the sums of the
cumulant series `∑_n ∑_i κ_n(y at i; a₀ elsewhere)`, `y` and `a₀` presented by the lists `l₀` and
`la`, then `ν_{j+1}(Div_j (D - F_j y))` is at most `∑_{r ≥ 1} (r+1) c_r θ^r mass_j(l₀)` with
`θ = ∑ ‖coeff‖ stagedOrdinaryMass` the ordinary cost of `la`. -/
theorem stagedNuExt_remainder_le {w : Window} {g : ℝ} {j : ℕ} {H κ B Γ : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 201) (hread : StagedMixedTupleRead w g j H κ B Γ)
    (hfin : ∀ y : PreparedCoords w, stagedNuExt w H (j + 1) (stagedLowModeProjection w y) ≠ ⊤)
    (l₀ la : List (StagedTerm w)) (D : PreparedCoords w)
    (hD : ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), S.Nonempty →
      HasSum (fun n : ℕ => ∑ i : Fin n, stagedCumulantTest w g j S n
        (Function.update (fun _ => stagedOrdinaryListValue la) i (stagedListValue l₀))) (D S)) :
    stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w (1 + z)⁻¹
        (D - stagedFreeStep w j (zAt w g j) (stagedListValue l₀)))) ≤
      ∑' k : ℕ, (ENNReal.ofReal (((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1)) *
        (la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum ^ (k + 1)) *
          stagedListMass H j l₀ := by
  classical
  set ν : PreparedCoords w → ℝ≥0∞ := fun x => stagedNuExt w H (j + 1) (stagedLowModeProjection w x)
    with hν
  let v (n : ℕ) : PreparedCoords w := fun S => ∑ i : Fin n, stagedCumulantTest w g j S n
    (Function.update (fun _ => stagedOrdinaryListValue la) i (stagedListValue l₀))
  let x (k : ℕ) : PreparedCoords w :=
    stagedLowModeProjection w (stagedFieldDivision w (1 + z)⁻¹ (v (k + 2)))
  have hx : HasSum x (stagedLowModeProjection w (stagedFieldDivision w (1 + z)⁻¹
      (D - stagedFreeStep w j (zAt w g j) (stagedListValue l₀)))) := by
    refine Pi.hasSum.mpr fun S => ?_
    simp only [x, stagedFieldDivision_projection_coord]
    by_cases hS : stagedLowModeMask w S
    · simp only [hS, if_true]
      have hne : S.Nonempty := hS.1
      have h0 := hD S hne
      have h2 := (hasSum_nat_add_iff' 2).mpr h0
      have hv0 : v 0 S = 0 := by simp [v]
      have hv1 : v 1 S = stagedFreeStep w j (zAt w g j) (stagedListValue l₀) S := by
        rw [← stagedCumulantTest_one]
        simp only [v, Finset.univ_unique, Finset.sum_singleton]
        congr 1
        funext m
        simp [Subsingleton.elim m default]
      have : (∑ i ∈ Finset.range 2, v i S) = stagedFreeStep w j (zAt w g j) (stagedListValue l₀) S := by
        simp [Finset.sum_range_succ, hv0, hv1]
      rw [Pi.sub_apply]
      have h3 := h2.mul_left ((1 + z)⁻¹ ^ (S.card / 2))
      convert h3 using 2
      rw [← this]
    · simp only [hS, if_false]
      exact hasSum_zero
  have hgauge := gauge_tsum_le ν (by simp [hν, stagedNuExt_zero])
    (fun a b => stagedNuProj_add_le w H (j + 1) a b)
    (fun c a => by
      simp only [hν, map_smul]
      exact stagedNuExt_smul_le w H (j + 1) c _)
    (fun i => hfin _) hx
  have hper (k : ℕ) : ν (x k) ≤ ENNReal.ofReal (((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1)) *
      ((la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum ^ (k + 1) *
        stagedListMass H j l₀) := by
    have hvsum : v (k + 2) = ∑ i : Fin (k + 1 + 1), (fun S => stagedCumulantTest w g j S (k + 1 + 1)
        (Function.update (fun _ => stagedOrdinaryListValue la) i (stagedListValue l₀))) := by
      funext S
      simp only [v, Finset.sum_apply]
    simp only [hν, x, stagedLowModeProjection_idem]
    rw [hvsum, map_sum]
    refine (stagedNuProj_sum_le w H (j + 1) _ _).trans ?_
    calc _ ≤ ∑ i : Fin (k + 1 + 1), ENNReal.ofReal (stagedTupleConst B Γ (k + 1)) *
          (stagedListMass H j l₀ *
            (la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum ^ (k + 1)) :=
          Finset.sum_le_sum fun i _ => stagedNuExt_order_le hz hread (Nat.succ_pos k) i l₀ la
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          push_cast
          ring
  have e1 : ν (stagedLowModeProjection w (stagedFieldDivision w (1 + z)⁻¹
      (D - stagedFreeStep w j (zAt w g j) (stagedListValue l₀)))) =
      stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w (1 + z)⁻¹
        (D - stagedFreeStep w j (zAt w g j) (stagedListValue l₀)))) := by
    simp only [hν, stagedLowModeProjection_idem]
  rw [e1] at hgauge
  refine hgauge.trans ?_
  refine ENNReal.tsum_le_tsum fun k => (hper k).trans (le_of_eq ?_)
  ring

/-- The undivided step depends on a tame direction only through its low-mode projection
(PROVEN; the argument of `staged_step_factors`). -/
theorem stagedUndividedStep_factors (w : Window) (g : ℝ) (j : ℕ) (a y : PreparedCoords w)
    (hy : y ∈ PreparedTame w) :
    stagedUndividedStep w g j (a + y) = stagedUndividedStep w g j (a + stagedLowModeProjection w y) := by
  unfold stagedUndividedStep TiltedIsing.Impl.RG.Weak51.FiniteWindow.integrate
  try dsimp only
  rw [staged_subst_add w a y hy]

/-- The derivative of the undivided step at a point where it is differentiable, along a tame
direction, depends only on the low-mode projection of the direction (PROVEN). -/
theorem fderiv_stagedUndividedStep_factors (w : Window) (g : ℝ) (j : ℕ) (a₀ y : PreparedCoords w)
    (hy : y ∈ PreparedTame w) (hΨ : DifferentiableAt ℂ (stagedUndividedStep w g j) a₀) :
    fderiv ℂ (stagedUndividedStep w g j) a₀ y =
      fderiv ℂ (stagedUndividedStep w g j) a₀ (stagedLowModeProjection w y) := by
  have hP (s : ℂ) : stagedUndividedStep w g j (a₀ + s • y) =
      stagedUndividedStep w g j (a₀ + s • stagedLowModeProjection w y) := by
    have hs : s • y ∈ PreparedTame w := by
      intro S hS
      simp [Pi.smul_apply, hy S hS]
    rw [stagedUndividedStep_factors w g j a₀ (s • y) hs, map_smul]
  have hpath (v : PreparedCoords w) : HasDerivAt (fun s : ℂ => a₀ + s • v) v 0 :=
    (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add a₀).congr_deriv (one_smul ℂ v)
  have hline (v : PreparedCoords w) :
      HasDerivAt (fun s : ℂ => stagedUndividedStep w g j (a₀ + s • v))
        (fderiv ℂ (stagedUndividedStep w g j) a₀ v) 0 := by
    have h1 : HasFDerivAt (stagedUndividedStep w g j) (fderiv ℂ (stagedUndividedStep w g j) a₀)
        (a₀ + (0 : ℂ) • v) := by
      simpa using hΨ.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) (hpath v)
  have h2 := hline (stagedLowModeProjection w y)
  have h1 := hline y
  simp only [hP] at h1
  exact h1.unique h2

/-- **The base-vertex contraction at stage `j + 1`** (PROVEN UNDER FURTHER ASSUMPTIONS: the read
`StagedMixedTupleRead` of the mixed connected tuples as presentations (the bridge, not proved), the
cluster bound `hb` on a complex disc in the direction `P y` (the hypothesis of
`stagedUndividedStep_fderiv_coord_hasSum`), the ordinary cap `hcap` (the registered obligation), the vacuum and the scalar-free base vertex): `ν_{j+1}(D¹Φ_j y - Div_j F_j(P y)) ≤ (173/1200)
ν_j(y)` on the tame set `T`, whenever `t B / (4 Γ) ≤ 1/3`. -/
theorem packet9StagedBaseContraction_of_read (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    {H κ B Γ t : ℝ} (j : ℕ) (hB : 0 < B) (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (htB : t * B / (4 * Γ) ≤ 1 / 3)
    (hread : StagedMixedTupleRead w g j H κ B Γ)
    (hz : ‖stagedStepZ w g j‖ ≤ 1 / 201)
    (hvac : scalarPart (integrate (stagedStepCov w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0)
    (hcap : stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
      ENNReal.ofReal t)
    (ha₀ : packet9PreparedShellCoordinates w g F j 0 ∅ = 0)
    (T : Set (PreparedCoords w)) (hT : T ⊆ PreparedTame w)
    (hb : ∀ y ∈ T, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
        Summable u ∧ ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ →
          ‖stagedCumulantTest w g j U n (fun _ => packet9PreparedShellCoordinates w g F j 0 +
            s • stagedLowModeProjection w y)‖ ≤ u n) :
    Packet9StagedBaseContraction w g F H j (packet9StagedHfin H w) T (173 / 1200) := by
  classical
  intro y hy
  set a₀ := packet9PreparedShellCoordinates w g F j 0 with ha₀def
  have hΨ : DifferentiableAt ℂ (stagedUndividedStep w g j) a₀ :=
    (stagedUndividedStep_analyticAt w g j a₀ hvac).differentiableAt
  have hyT : y ∈ PreparedTame w := hT hy
  set y' := stagedLowModeProjection w y with hy'
  have hvec : packet9StepDeriv w g F j y - stagedStepDivision w g j
      (stagedFreeStep w j (zAt w g j) y') = stagedFieldDivision w (1 + stagedStepZ w g j)⁻¹
        (fderiv ℂ (stagedUndividedStep w g j) a₀ y' - stagedFreeStep w j (zAt w g j) y') := by
    rw [packet9StepDeriv_sub_free w g F j hΨ y, fderiv_stagedUndividedStep_factors w g j a₀ y hyT hΨ]
    rfl
  have hy0 : y' ∅ = 0 := by
    rw [hy', stagedLowModeProjection_apply, if_neg (fun h => Finset.not_nonempty_empty h.1)]
  obtain ⟨ρ, hρ, hbρ⟩ := hb y hy
  have hD (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hS : S.Nonempty) :=
    stagedUndividedStep_fderiv_coord_hasSum w g j a₀ y' ha₀ hy0 hρ hbρ S hS
  rw [stagedSeminorm_apply, stagedSeminorm_apply, hvec]
  have hN : stagedNuExt w H j y' ≠ ⊤ := packet9StagedHfin H w j y
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ Γ / (15 * B) →
      stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w
        (1 + stagedStepZ w g j)⁻¹
          (fderiv ℂ (stagedUndividedStep w g j) a₀ y' - stagedFreeStep w j (zAt w g j) y'))) ≤
        ENNReal.ofReal (173 / 1200) * (stagedNuExt w H j y' + ENNReal.ofReal ε) := by
    intro ε hε hε0
    have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    have hlt : stagedNuExt w H j y' < stagedNuExt w H j y' + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hN hε'
    obtain ⟨l₀, hval, hmass⟩ : ∃ l₀ : List (StagedTerm w), stagedListValue l₀ = y' ∧
        stagedListMass H j l₀ < stagedNuExt w H j y' + ENNReal.ofReal ε := by
      unfold stagedNuExt at hlt
      rw [iInf_lt_iff] at hlt
      obtain ⟨l, hl⟩ := hlt
      rw [iInf_lt_iff] at hl
      obtain ⟨hv, hm⟩ := hl
      exact ⟨l, hv, hm⟩
    have hlt' : ENNReal.ofReal t < ENNReal.ofReal t + ENNReal.ofReal ε :=
      ENNReal.lt_add_right ENNReal.ofReal_ne_top hε'
    obtain ⟨la, hla, hcost⟩ : ∃ la : List (StagedTerm w), stagedOrdinaryListValue la = a₀ ∧
        (la.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel).sum <
          ENNReal.ofReal t + ENNReal.ofReal ε := by
      have h := lt_of_le_of_lt hcap hlt'
      unfold stagedOrdinaryNuExt at h
      rw [iInf_lt_iff] at h
      obtain ⟨l, hl⟩ := h
      rw [iInf_lt_iff] at hl
      obtain ⟨hv, hm⟩ := hl
      exact ⟨l, hv, hm⟩
    have hD' : ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), S.Nonempty →
        HasSum (fun n : ℕ => ∑ i : Fin n, stagedCumulantTest w g j S n
          (Function.update (fun _ => stagedOrdinaryListValue la) i (stagedListValue l₀)))
          (fderiv ℂ (stagedUndividedStep w g j) a₀ y' S) := by
      intro S hS
      rw [hla, hval]
      exact hD S hS
    have hrem := stagedNuExt_remainder_le hz hread (packet9StagedHfin H w (j + 1)) l₀ la _ hD'
    rw [hval] at hrem
    have hx : (t + ε) * B / (4 * Γ) ≤ 7 / 20 := by
      have h1 : ε * B / (4 * Γ) ≤ 1 / 60 := by
        rw [div_le_iff₀ (by positivity)]
        have : ε * B ≤ Γ / (15 * B) * B := by gcongr
        have e : Γ / (15 * B) * B = Γ / 15 := by field_simp
        nlinarith
      have e2 : (t + ε) * B / (4 * Γ) = t * B / (4 * Γ) + ε * B / (4 * Γ) := by ring
      rw [e2]
      linarith
    have hgeo := stagedTuple_geometric_le hB hΓ (by linarith : 0 ≤ t + ε) hx
    refine hrem.trans ?_
    calc _ ≤ ∑' k : ℕ, (ENNReal.ofReal (((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1)) *
          (ENNReal.ofReal t + ENNReal.ofReal ε) ^ (k + 1)) * stagedListMass H j l₀ :=
          ENNReal.tsum_le_tsum fun k => by gcongr
      _ = (∑' k : ℕ, ENNReal.ofReal ((((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1)) *
            (t + ε) ^ (k + 1))) * stagedListMass H j l₀ := by
          rw [ENNReal.tsum_mul_right]
          congr 1
          refine tsum_congr fun k => ?_
          have hc : 0 ≤ ((k + 2 : ℕ) : ℝ) * stagedTupleConst B Γ (k + 1) := by
            have : 0 ≤ stagedTupleConst B Γ (k + 1) := by
              unfold stagedTupleConst
              have : 0 ≤ B / Γ := by positivity
              positivity
            positivity
          rw [ENNReal.ofReal_mul hc (q := (t + ε) ^ (k + 1)), ENNReal.ofReal_pow (by linarith),
            ENNReal.ofReal_add ht hε.le]
      _ ≤ ENNReal.ofReal (173 / 1200) * stagedListMass H j l₀ := by gcongr
      _ ≤ _ := by gcongr
  have hmain : stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w
        (1 + stagedStepZ w g j)⁻¹
          (fderiv ℂ (stagedUndividedStep w g j) a₀ y' - stagedFreeStep w j (zAt w g j) y'))) ≤
        ENNReal.ofReal (173 / 1200) * stagedNuExt w H j y' := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hpos : 0 < min (ε : ℝ) (Γ / (15 * B)) :=
      lt_min (by exact_mod_cast hε) (by positivity)
    have h1 := key _ hpos (min_le_right _ _)
    calc _ ≤ _ := h1
      _ = ENNReal.ofReal (173 / 1200) * stagedNuExt w H j y' +
            ENNReal.ofReal (173 / 1200) * ENNReal.ofReal (min (ε : ℝ) (Γ / (15 * B))) :=
          mul_add _ _ _
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal (173 / 1200) * ENNReal.ofReal (min (ε : ℝ) (Γ / (15 * B)))
              ≤ 1 * ENNReal.ofReal (min (ε : ℝ) (Γ / (15 * B))) := by
                gcongr
                exact ENNReal.ofReal_le_one.2 (by norm_num)
            _ ≤ ENNReal.ofReal (ε : ℝ) := by
                rw [one_mul]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ = ε := ENNReal.ofReal_coe_nnreal
  have hbne : ENNReal.ofReal (173 / 1200) * stagedNuExt w H j y' ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN
  have := ENNReal.toReal_mono hbne hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

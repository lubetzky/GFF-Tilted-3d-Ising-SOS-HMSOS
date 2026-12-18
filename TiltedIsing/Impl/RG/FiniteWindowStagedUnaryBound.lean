-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedStepOne
public import TiltedIsing.Impl.RG.FiniteWindowStagedMaskWords
public import TiltedIsing.Impl.RG.FiniteWindowStagedWickRatio
import Mathlib.Tactic

/-! # The proper unary remainder: free and base-vertex parts, and the order of the constants


The order-one derivative of the prepared step at the base point `U_j(0)` is
`D¹Φ_j(U_j 0) y = Div_j (D¹Λ_j(U_j 0) y)` (`Div_j = stagedStepDivision`, the field division by
`1 + z_{j+1}`, the identity at the terminal step), where `Λ_j(a) = log E_{C_j} e^{V_a(φ+ξ)}`.
The unary remainder `D¹Φ_j y - Div_j (P y)` splits into

* the *free* part `Div_j (F_j (P y) - P y)`, `F_j = stagedFreeStep` the linearisation of the Gaussian
 integration at the zero vertex, `y ↦ partialWick C_j (substitute y)` in coordinates: the Wick
 contractions of the legs of a presentation with each other (`Packet9StagedFreeContraction`);
* the *base-vertex* part `D¹Φ_j y - Div_j (F_j (P y))`: the contractions that meet the base
 vertex `U_j(0)` and the connected normalisation (`Packet9StagedBaseContraction`); this is where
 `stagedOrdinaryMass` of the base vertex enters, as an explicit separately bounded quantity.

`packet9StagedUnaryBound_of_free_base` (PROVEN: triangle inequality) combines them:
`Packet9StagedUnaryBound` with `c_u = c_free + c_base`. The free part reduces to single
presentation terms (`packet9StagedFreeContraction_of_terms`, PROVEN: the presentation cost is a
gauge) and, with the arithmetic of `FiniteWindowStagedWickRatio`, to the word-level target
`Packet9StagedWordContraction` (`packet9StagedFreeContraction_of_word`, PROVEN reduction), which
is PROVEN in `FiniteWindowStagedWordProof` under the guards `‖z_j‖ ≤ 1/2`,
`‖z_{j+1}‖ ≤ 1/201`. The base-vertex part is NOT proved (HEURISTIC, see the order of constants
below).

**Order of the constants** (all fixed before the window, the stage and the tests):
1. The covariance constant `A = 768/π²` (`stagedCovConst`, PROVEN absolute: the position-space sup
 norm of the shell covariance `C_j` and of its derivatives of order `≤ 2` on each leg, `≤ A s^{1 + |α|}`,
 `s = 2^{-j}`, uniformly in the chart `D`, `L`, `j`; `FiniteWindowStagedCovariance`) and the
 word constant `A_word = 16 A` (`stagedWordConst`; the factor `16` absorbs the `≤ 4` derivatives
 on a contracted pair);
2. The field unit `H ≥ H_0 = 20 √A_word` (`stagedUnary_H0`): `A_word / H² ≤ 1/400`; then the free
 contraction ratio (scale halving and field division with `‖z‖ ≤ 1/201` included) is at most
 `8 A_word / H² ≤ 1/50`, uniformly in the number of legs
 (`stagedWickRatio_le`, `stagedWickRatio_budget`, PROVEN arithmetic);
3. The ordinary cap `t = t(H)` on `stagedOrdinaryMass` of the base vertex such that the
 base-vertex part is `≤ 173/1200`; then `c_u ≤ 197/1200` and `c_1 ≤ 2/3`
 (`stagedUnary_budget`, PROVEN arithmetic);
4. The smallness threshold `u_0(D, H, t)` of the coupling `u`, so that the running-coupling
 bootstrap gives the ordinary cap `t` and the guard `‖z_{j+1}‖ ≤ 1/201` (the latter from the 
 `Step`); `u_0` is fixed before the tests and the windows and checked against the
 selected coupling. -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The linearisation of the Gaussian step at the zero base vertex, in coordinates:
`y ↦ partialWick C_j (substitute y)` with the shell covariance `C_j` of the scalar ratio `z`. -/
def stagedFreeStep (w : Window) (j : ℕ) (z : ℂ) : PreparedCoords w →ₗ[ℂ] PreparedCoords w :=
  LinearMap.pi fun S => ((basis _).coord S).comp
    ((partialWick ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j z)).comp
      (substitute.toLinearMap.comp
        ((basis _).repr.symm.toLinearMap.comp (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm.toLinearMap)))

theorem stagedFreeStep_apply (w : Window) (j : ℕ) (z : ℂ) (y : PreparedCoords w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    stagedFreeStep w j z y S = (basis _).coord S
      (partialWick ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j z)
        (substitute (packet9ShellOfCoordinates y))) := rfl

/-- The free part of the unary remainder (HEURISTIC input, NOT proved; Wick contractions of the
legs of a presentation with each other, Gram--Hadamard bound `(A s)^p` for `2p` contracted legs,
expected `c₀ = 8 A / H²` by `stagedWickRatio_le`): on `T`,
`ν_{j+1}(Div_j (F_j (P y) - P y)) ≤ c₀ ν_j(y)`. -/
def Packet9StagedFreeContraction (w : Window) (g : ℝ) (H : ℝ) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (T : Set (PreparedCoords w)) (c₀ : ℝ) : Prop :=
  ∀ y ∈ T, stagedSeminorm w H (j + 1) (hfin (j + 1))
      (stagedStepDivision w g j
        (stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y) -
          stagedLowModeProjection w y)) ≤
    c₀ * stagedSeminorm w H j (hfin j) y

/-- The base-vertex part of the unary remainder (HEURISTIC input, NOT proved; carries the
`stagedOrdinaryMass` of the base vertex as an explicit quantity): on `T`,
`ν_{j+1}(D¹Φ_j y - Div_j (F_j (P y))) ≤ c₁ ν_j(y)`. -/
def Packet9StagedBaseContraction (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℝ) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (T : Set (PreparedCoords w)) (c₁ : ℝ) : Prop :=
  ∀ y ∈ T, stagedSeminorm w H (j + 1) (hfin (j + 1))
      (packet9StepDeriv w g F j y -
        stagedStepDivision w g j (stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y))) ≤
    c₁ * stagedSeminorm w H j (hfin j) y

/-- **The unary remainder from its two parts** (PROVEN: triangle inequality for `ν_{j+1}`). -/
theorem packet9StagedUnaryBound_of_free_base (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℝ) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (T : Set (PreparedCoords w)) (c₀ c₁ : ℝ)
    (hfree : Packet9StagedFreeContraction w g H j hfin T c₀)
    (hbase : Packet9StagedBaseContraction w g F H j hfin T c₁) :
    Packet9StagedUnaryBound w g F H j hfin T (c₀ + c₁) := by
  intro y hy
  have hsplit : packet9StepDeriv w g F j y -
        stagedStepDivision w g j (stagedLowModeProjection w y) =
      (packet9StepDeriv w g F j y -
          stagedStepDivision w g j
            (stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y))) +
        stagedStepDivision w g j
          (stagedFreeStep w j (zAt w g j) (stagedLowModeProjection w y) -
            stagedLowModeProjection w y) := by
    rw [map_sub]; abel
  rw [hsplit]
  calc _ ≤ _ := map_add_le_add _ _ _
    _ ≤ c₁ * stagedSeminorm w H j (hfin j) y + c₀ * stagedSeminorm w H j (hfin j) y :=
        add_le_add (hbase y hy) (hfree y hy)
    _ = (c₀ + c₁) * stagedSeminorm w H j (hfin j) y := by ring

/-- **The order-one step bound from the free and base-vertex parts** (PROVEN UNDER FURTHER
ASSUMPTIONS: `Packet9StagedFreeContraction`, `Packet9StagedBaseContraction`, and the guard
`‖z_{j+1}‖ ≤ 1/201` are hypotheses). -/
theorem stagedSeminorm_stepOne_le_of_free_base (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℝ) (hH : 0 ≤ H) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)
    (T : Set (PreparedCoords w)) (c₀ c₁ : ℝ)
    (hfree : Packet9StagedFreeContraction w g H j hfin T c₀)
    (hbase : Packet9StagedBaseContraction w g F H j hfin T c₁) {y : PreparedCoords w}
    (hy : y ∈ T) :
    stagedSeminorm w H (j + 1) (hfin (j + 1)) (packet9StepDeriv w g F j y) ≤
      (201 / 400 + (c₀ + c₁)) * stagedSeminorm w H j (hfin j) y :=
  stagedSeminorm_stepOne_le w g F H hH j hfin hz T (c₀ + c₁)
    (packet9StagedUnaryBound_of_free_base w g F H j hfin T c₀ c₁ hfree hbase) hy

/-- The free remainder of the step `j`: `Div_j ∘ (F_j - 1)`, a linear map. -/
def stagedFreeRemainder (w : Window) (g : ℝ) (j : ℕ) : PreparedCoords w →ₗ[ℂ] PreparedCoords w :=
  (stagedStepDivision w g j).comp (stagedFreeStep w j (zAt w g j) - LinearMap.id)

theorem stagedFreeRemainder_apply (w : Window) (g : ℝ) (j : ℕ) (y : PreparedCoords w) :
    stagedFreeRemainder w g j y =
      stagedStepDivision w g j (stagedFreeStep w j (zAt w g j) y - y) := by
  simp [stagedFreeRemainder]

/-- **The word-level contraction** (PROVEN as `packet9StagedWordContraction` in
`FiniteWindowStagedWordProof`, for `A = stagedWordConst = 16 · 768/π²` and `H > 0`): under
the guards `‖z_j‖ ≤ 1/2` (the scalar ratio of the shell covariance of step `j`) and
`‖z_{j+1}‖ ≤ 1/201` (the field division of the step, `stagedStepZ`; supplied by the `Step`),
the free remainder of one presentation term, projected to the mask, has a presentation at stage
`j + 1` whose cost is at most `stagedWickRatio (A / H²) (f / 2)` times the stage-`j` cost of the
term. Content: the Wick contractions of `2p` legs of a word are `≤ C(f, 2p)` words with `f - 2p`
legs whose kernels are the contraction of the kernel with a Gram determinant of the shell
covariance (Gram--Hadamard, `gramHadamardNode`: `≤ (A s)^p`). -/
def Packet9StagedWordContraction (w : Window) (g : ℝ) (H : ℝ) (j : ℕ) (A : ℝ) : Prop :=
  ‖zAt w g j‖ ≤ 1 / 2 → ‖stagedStepZ w g j‖ ≤ 1 / 201 →
    ∀ t : StagedTerm w, ∃ l' : List (StagedTerm w),
      stagedListValue l' =
          stagedLowModeProjection w (stagedFreeRemainder w g j t.value) ∧
        stagedListMass H (j + 1) l' ≤
          ENNReal.ofReal (stagedWickRatio (A / H ^ 2) (t.f / 2)) * t.mass H j

theorem stagedFreeRemainder_list (w : Window) (g : ℝ) (H : ℝ) (j : ℕ) (c₀ : ℝ)
    (hw : ∀ t : StagedTerm w, ∃ l' : List (StagedTerm w),
      stagedListValue l' = stagedLowModeProjection w (stagedFreeRemainder w g j t.value) ∧
        stagedListMass H (j + 1) l' ≤ ENNReal.ofReal c₀ * t.mass H j)
    (l : List (StagedTerm w)) :
    ∃ l' : List (StagedTerm w),
      stagedListValue l' =
          stagedLowModeProjection w (stagedFreeRemainder w g j (stagedListValue l)) ∧
        stagedListMass H (j + 1) l' ≤ ENNReal.ofReal c₀ * stagedListMass H j l := by
  induction l with
  | nil =>
    refine ⟨[], ?_, ?_⟩ <;> simp [stagedListValue, stagedListMass]
  | cons t l ih =>
    obtain ⟨l₁, h₁, m₁⟩ := hw t
    obtain ⟨l₂, h₂, m₂⟩ := ih
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · have : stagedListValue (t :: l) = t.value + stagedListValue l := by
        simp [stagedListValue]
      rw [stagedListValue_append, h₁, h₂, this, map_add, map_add]
    · have : stagedListMass H j (t :: l) = t.mass H j + stagedListMass H j l := by
        simp [stagedListMass]
      rw [stagedListMass_append, this, mul_add]
      exact add_le_add m₁ m₂

/-- **The free part from the word-level target** (PROVEN: the presentation cost is a gauge):
a uniform bound `c₀ > 0` on the contraction cost of single terms gives
`Packet9StagedFreeContraction` with the same constant. -/
theorem packet9StagedFreeContraction_of_terms (w : Window) (g : ℝ) (H : ℝ) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (T : Set (PreparedCoords w)) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hw : ∀ t : StagedTerm w, ∃ l' : List (StagedTerm w),
      stagedListValue l' = stagedLowModeProjection w (stagedFreeRemainder w g j t.value) ∧
        stagedListMass H (j + 1) l' ≤ ENNReal.ofReal c₀ * t.mass H j) :
    Packet9StagedFreeContraction w g H j hfin T c₀ := by
  intro y _
  have h0 : ENNReal.ofReal c₀ ≠ 0 := by simpa using hc₀
  have key : stagedNuExt w H (j + 1)
        (stagedLowModeProjection w (stagedFreeRemainder w g j (stagedLowModeProjection w y))) ≤
      ENNReal.ofReal c₀ * stagedNuExt w H j (stagedLowModeProjection w y) := by
    unfold stagedNuExt
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    refine le_iInf fun l => ?_
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hl => ?_
    obtain ⟨l', h1, m1⟩ := stagedFreeRemainder_list w g H j c₀ hw l
    rw [hl] at h1
    exact (stagedNuExt_le H (j + 1) l' h1).trans m1
  have hne : ENNReal.ofReal c₀ * stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j y)
  have h2 := ENNReal.toReal_mono hne key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀.le] at h2
  rw [stagedSeminorm_apply, stagedSeminorm_apply, ← stagedFreeRemainder_apply]
  exact h2

/-- **The free part from the Wick--Gram word-level target** (PROVEN reduction): if single terms
satisfy `Packet9StagedWordContraction` with the covariance constant `A` and `H² ≥ 400 A`, then
`Packet9StagedFreeContraction` holds with `c₀ = 8 A / H²`, uniformly in the number of legs, under
the guards `‖z_j‖ ≤ 1/2`, `‖z_{j+1}‖ ≤ 1/201` (hypotheses). -/
theorem packet9StagedFreeContraction_of_word (w : Window) (g : ℝ) (H : ℝ) (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (T : Set (PreparedCoords w)) {A : ℝ} (hA : 0 < A) (hH : 400 * A ≤ H ^ 2)
    (hz0 : ‖zAt w g j‖ ≤ 1 / 2) (hz1 : ‖stagedStepZ w g j‖ ≤ 1 / 201)
    (hw : Packet9StagedWordContraction w g H j A) :
    Packet9StagedFreeContraction w g H j hfin T (8 * (A / H ^ 2)) := by
  have hH2 : 0 < H ^ 2 := lt_of_lt_of_le (by positivity) hH
  have hx0 : 0 ≤ A / H ^ 2 := by positivity
  have hx : A / H ^ 2 ≤ 1 / 400 := by
    rw [div_le_iff₀ hH2]; linarith
  refine packet9StagedFreeContraction_of_terms w g H j hfin T _ (by positivity) fun t => ?_
  obtain ⟨l', h1, m1⟩ := hw hz0 hz1 t
  refine ⟨l', h1, m1.trans ?_⟩
  gcongr
  exact stagedWickRatio_le _ hx0 hx _

/-- The finiteness of the presentation cost of every projection, for every field unit
(`packet9StagedPresentationSpans`). -/
theorem packet9StagedHfin (H : ℝ) (w : Window) (i : ℕ) (y : PreparedCoords w) :
    stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤ :=
  packet9StagedPresentationSpans H w i y

/-- **The `n = 1` clause of `Packet9PreparedStepBounds` for `stagedSeminormOf`** (PROVEN UNDER
FURTHER ASSUMPTIONS: the free and base-vertex parts and the guard `‖z_{j+1}‖ ≤ 1/201` are
hypotheses; no spanning hypothesis): `c 1 = 201/400 + c₀ + c₁`. -/
theorem packet9PreparedStepBounds_one_of_free_base (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (H : ℝ) (hH : 0 ≤ H) (j : ℕ)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)
    (T : Set (PreparedCoords w)) (c₀ c₁ : ℝ)
    (hfree : Packet9StagedFreeContraction w g H j (packet9StagedHfin H w) T c₀)
    (hbase : Packet9StagedBaseContraction w g F H j (packet9StagedHfin H w) T c₁) :
    ∀ y : Fin 1 → PreparedCoords w, (∀ i, y i ∈ T) →
      stagedSeminormOf w H (j + 1)
        (iteratedFDeriv ℂ 1 (packet9PreparedStep w g j)
          (packet9PreparedShellCoordinates w g F j 0) y) ≤
      (201 / 400 + (c₀ + c₁)) * ∏ i, stagedSeminormOf w H j (y i) := by
  intro y hy
  have hyy : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hyy, Fin.prod_univ_one]
  exact stagedSeminorm_stepOne_le_of_free_base w g F H hH j (packet9StagedHfin H w) hz T c₀ c₁
    hfree hbase (hy 0)

/-- The field unit `H_0 = 20 √A` (chosen after the covariance constant `A`): `A / H² ≤ 1/400`
for every `H ≥ H_0`. -/
theorem stagedUnary_H0 {A : ℝ} (hA : 0 < A) {H : ℝ} (hH : 20 * Real.sqrt A ≤ H) :
    400 * A ≤ H ^ 2 := by
  have h0 : 0 ≤ 20 * Real.sqrt A := by positivity
  have h1 : (20 * Real.sqrt A) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ h0 hH 2
  have h2 : (20 * Real.sqrt A) ^ 2 = 400 * A := by
    rw [mul_pow, Real.sq_sqrt hA.le]; ring
  linarith

/-- **The budget** (PROVEN arithmetic): with the free part at `c₀ ≤ 8 A / H²`, `H² ≥ 400 A`, and
the base-vertex part at `c₁ ≤ 173/1200`, the order-one constant is `201/400 + c₀ + c₁ ≤ 2/3`;
also `c₀ + c₁ ≤ 197/1200`. -/
theorem stagedUnary_budget {A H c₀ c₁ : ℝ} (hA : 0 < A) (hH : 400 * A ≤ H ^ 2)
    (hc₀ : c₀ ≤ 8 * (A / H ^ 2)) (hc₁ : c₁ ≤ 173 / 1200) :
    c₀ + c₁ ≤ 197 / 1200 ∧ 201 / 400 + (c₀ + c₁) ≤ 2 / 3 := by
  have hH2 : 0 < H ^ 2 := lt_of_lt_of_le (by positivity) hH
  have hx : A / H ^ 2 ≤ 1 / 400 := by
    rw [div_le_iff₀ hH2]; linarith
  constructor <;> linarith

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

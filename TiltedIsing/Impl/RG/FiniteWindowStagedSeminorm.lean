-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTestedJetInduction
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Tactic

/-! # The staged presentation seminorm

For a window `w`, a field unit `H` and a stage `j` (scale `s = 2^{-j}`), a *presentation* of a
coordinate vector `y` is a finite list of terms, each a complex coefficient times the *plain
localized word* `∫ ιMulti(j_1(x_1), …, j_f(x_f)) dK(x)` of the jets `stagedJet` of `f ≥ 2` even
fermion legs of colours `β` and at most two coordinate derivatives `α` per leg, integrated against a
finite-variation position kernel `K_{f,α}` (no Haar restoration, no translation factor, no
momentum-conservation clause: the prepared jets are NOT translation invariant, the source
insertions carry transfers). A term costs `‖coeff‖ (H √s)^f s^{|α|} ‖K‖_TV`. The extended
seminorm `stagedNuExt` is the infimum of the cost over the presentations of `y`; the real seminorm
`stagedSeminorm` is its value on the low-mode positive even projection `stagedLowModeProjection`
of `y` (`φ`-block, even degree `≥ 2`), under the spanning hypothesis that every such projection is
presentable at finite cost (`Packet9StagedPresentationSpans`, proved in
`FiniteWindowStagedMaskWords`).

The ordinary-vertex cost (anchored variation with the extra `s^{-2}`, `LabelledNorm`)
is `stagedOrdinaryMass`; it is charged on the base vertex in the mixed expansion, not inside
`ν_j` (a carried ordinary term of degree `2` would cost `4 · 2^{-1} = 2` per halving).

* `stagedNuExt_add_le`, `stagedNuExt_smul`: subadditivity and homogeneity (proved);
* `stagedSeminorm`, `exists_stagedSeminorm`: the stage-indexed family for the `ν` slot of
 `Packet9StagedJetEstimates`;
* `packet9_rootBound_pins_seminorm`: the root bound of order one pins the seminorm from below by
 the tested quantity (non-vacuity);
* `stagedSeminorm_fieldDivision_le`: the carry bound `ν_{j+1}(R y) ≤ (201/400) ν_j(y)` for the
 scale halving and field division `R = rescaleEven (1+z)⁻¹` with `‖z‖ ≤ 1/201` (proved). -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann
open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The scale `s = 2^{-j}` of stage `j`. -/
def stagedScale (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹

theorem stagedScale_pos (j : ℕ) : 0 < stagedScale j := by
  unfold stagedScale; positivity

theorem stagedScale_succ (j : ℕ) : stagedScale (j + 1) = stagedScale j / 2 := by
  unfold stagedScale
  rw [pow_succ, mul_inv, div_eq_mul_inv, mul_comm]

/-- The anchored variation of a kernel `K` of `f` legs at the scale `s > 0`:
`∫ torusSteinerWeight (s T) κ (s • x) d|K|(x)` with `T = (c/2) L`
(`LabelledNorm`, `SelectedFiniteWindowJointTupleMass`). -/
def stagedAnchoredVariation (w : Window) (κ s : ℝ) (hs : 0 < s) {f : ℕ} (U : VM f 0) : ℝ≥0∞ :=
  letI : Fact (0 < s * ((packet7InitialRadius w.D / 2) * w.L)) :=
    ⟨mul_pos hs (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  ∫⁻ x, referenceUV_torusSteinerWeight (s * ((packet7InitialRadius w.D / 2) * w.L)) κ
    (fun l => s • x l) ∂U.variation

/-- The ordinary-vertex cost of a kernel at stage `j`: the field-unit weight
`(H √s)^f s^{|α|}`, the extra `s^{-2}` of the unpinned volume, and the anchored variation. -/
def stagedOrdinaryMass (w : Window) (H κ : ℝ) (j : ℕ) {f : ℕ} (dirs : Fin f → List (Fin 2))
    (U : VM f 0) : ℝ≥0∞ :=
  ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ f * (stagedScale j) ^ ordinaryJetOrder dirs) *
    ENNReal.ofReal (((stagedScale j) ^ 2)⁻¹) *
    stagedAnchoredVariation w κ (stagedScale j) (stagedScale_pos j) U

/-- One term of a presentation: a coefficient times the transfer word of a kernel with `f ≥ 2`
even fermion legs of colours `β` and derivative lists `dirs` (at most two derivatives per leg),
and a finite-variation kernel. -/
structure StagedTerm (w : Window) where
  f : ℕ
  two_le : 2 ≤ f
  even_f : Even f
  β : Fin f → Bool × Bool
  dirs : Fin f → List (Fin 2)
  kernel : VM f 0
  coeff : ℂ
  dirs_len : ∀ l, (dirs l).length ≤ 2
  finite_variation : IsFiniteMeasure kernel.variation

/-- The torus size `T = (c/2) L` of the window (the unit of the prepared jets). -/
def stagedTorus (w : Window) : ℝ := packet7InitialRadius w.D / 2 * w.L

/-- The field unit `a = (√((c/2)³ √Δ))⁻¹` of the window. -/
def stagedFieldUnit (w : Window) : ℂ :=
  (Real.sqrt ((packet7InitialRadius w.D / 2) ^ 3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹

/-- The jet of a leg of colour `β` at `x` with the derivative directions `dirs`, in the generators
of the window (the vector read by `finiteWindowTransferWord`). -/
def stagedJet (w : Window) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (x : ℝ × ℝ) :
    Gen (irDim (packet7InitialRadius w.D) w.L) :=
  nativeOrdinaryOccurrenceJet (packet7InitialRadius w.D) w.L (stagedTorus w) (stagedFieldUnit w)
    β dirs x

/-- The coordinate vector presented by one term: the plain localized word, the coefficient
times the coordinates of `∫ ιMulti(j_1(x_1), …, j_f(x_f)) dK(x)`; no restoration. -/
def StagedTerm.value {w : Window} (t : StagedTerm w) : PreparedCoords w :=
  fun S => t.coeff * ∫ᵛ y, (basis _).coord S (ExteriorAlgebra.ιMulti ℂ t.f
        (fun l => stagedJet w (t.β l) ((t.dirs l).map ![(1, 0), (0, 1)]) (y (Sum.inl l))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel]

theorem StagedTerm.value_apply {w : Window} (t : StagedTerm w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    t.value S = t.coeff * ∫ᵛ y, (basis _).coord S (ExteriorAlgebra.ιMulti ℂ t.f
        (fun l => stagedJet w (t.β l) ((t.dirs l).map ![(1, 0), (0, 1)]) (y (Sum.inl l))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel] := rfl

/-- Coordinates of a wedge of `f` generator vectors vanish off the degree `f` (PROVEN; the argument
of the repository's private `coord_wedge_eq_zero_of_card_ne`). -/
theorem coord_ιMulti_gen_eq_zero_of_card_ne {m f : ℕ} (J : Fin f → Gen m)
    (u : Finset (Fin (4 * m))) (h : u.card ≠ f) :
    (basis m).coord u (ExteriorAlgebra.ιMulti ℂ f J) = 0 := by
  have key : ∀ (n D : ℕ) (hm : 2 * D = n) (v : Fin f → Fin n → ℂ) (u : Finset (Fin n)),
      u.card ≠ f →
      (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin n))).coord u
        (ExteriorAlgebra.ιMulti ℂ f v) = 0 := by
    intro n D hm v u hu
    subst hm
    exact coord_ιMulti_eq_zero_of_card_ne v hu
  exact key (4 * m) (2 * m) (by ring) J u h

theorem StagedTerm.value_apply_of_card_ne {w : Window} (t : StagedTerm w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (h : S.card ≠ t.f) :
    t.value S = 0 := by
  have hz : (fun y : (Fin t.f ⊕ Fin 0) → ℝ × ℝ => (basis _).coord S
      (ExteriorAlgebra.ιMulti ℂ t.f
        (fun l => stagedJet w (t.β l) ((t.dirs l).map ![(1, 0), (0, 1)]) (y (Sum.inl l))))) =
        fun _ => 0 :=
    funext fun y => coord_ιMulti_gen_eq_zero_of_card_ne _ S h
  rw [StagedTerm.value_apply, hz, VectorMeasure.integral_zero, mul_zero]

/-- The cost of one term at field unit `H` and stage `j` (`s = 2^{-j}`):
`‖coeff‖ (H √s)^f s^{|α|} ‖K‖_TV`. -/
def StagedTerm.mass {w : Window} (H : ℝ) (j : ℕ) (t : StagedTerm w) : ℝ≥0∞ :=
  ‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ t.f *
      (stagedScale j) ^ ordinaryJetOrder t.dirs) * t.kernel.variation Set.univ)

/-- Scaling the coefficient of a term. -/
def StagedTerm.scale {w : Window} (c : ℂ) (t : StagedTerm w) : StagedTerm w :=
  { t with coeff := c * t.coeff }

theorem StagedTerm.value_scale {w : Window} (c : ℂ) (t : StagedTerm w) :
    (t.scale c).value = c • t.value := by
  funext S
  exact mul_assoc c t.coeff _

theorem StagedTerm.mass_scale {w : Window} (H : ℝ) (j : ℕ) (c : ℂ) (t : StagedTerm w) :
    (t.scale c).mass H j = ‖c‖ₑ * t.mass H j := by
  simp only [StagedTerm.scale, StagedTerm.mass, enorm_mul, mul_assoc]
  rfl

/-- The sum of the coordinate vectors presented by a list of terms. -/
def stagedListValue {w : Window} (l : List (StagedTerm w)) : PreparedCoords w :=
  (l.map StagedTerm.value).sum

/-- The cost of a list of terms. -/
def stagedListMass {w : Window} (H : ℝ) (j : ℕ) (l : List (StagedTerm w)) : ℝ≥0∞ :=
  (l.map (StagedTerm.mass H j)).sum

theorem stagedListValue_append {w : Window} (l₁ l₂ : List (StagedTerm w)) :
    stagedListValue (l₁ ++ l₂) = stagedListValue l₁ + stagedListValue l₂ := by
  simp [stagedListValue]

theorem stagedListMass_append {w : Window} (H : ℝ) (j : ℕ) (l₁ l₂ : List (StagedTerm w)) :
    stagedListMass H j (l₁ ++ l₂) = stagedListMass H j l₁ + stagedListMass H j l₂ := by
  simp [stagedListMass]

theorem stagedListValue_scale {w : Window} (c : ℂ) (l : List (StagedTerm w)) :
    stagedListValue (l.map (StagedTerm.scale c)) = c • stagedListValue l := by
  induction l with
  | nil => simp [stagedListValue]
  | cons t l ih =>
    simp only [stagedListValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [StagedTerm.value_scale, smul_add, ← ih]

theorem stagedListMass_scale {w : Window} (H : ℝ) (j : ℕ) (c : ℂ) (l : List (StagedTerm w)) :
    stagedListMass H j (l.map (StagedTerm.scale c)) = ‖c‖ₑ * stagedListMass H j l := by
  induction l with
  | nil => simp [stagedListMass]
  | cons t l ih =>
    simp only [stagedListMass, List.map_cons, List.sum_cons] at ih ⊢
    rw [StagedTerm.mass_scale, mul_add, ← ih]

/-- The presentation infimum: the least cost of a finite presentation of `y`
(`⊤` if `y` has none). -/
def stagedNuExt (w : Window) (H : ℝ) (j : ℕ) (y : PreparedCoords w) : ℝ≥0∞ :=
  ⨅ (l : List (StagedTerm w)) (_ : stagedListValue l = y), stagedListMass H j l

theorem stagedNuExt_le {w : Window} (H : ℝ) (j : ℕ) {y : PreparedCoords w}
    (l : List (StagedTerm w)) (hl : stagedListValue l = y) :
    stagedNuExt w H j y ≤ stagedListMass H j l :=
  iInf₂_le l hl

theorem stagedNuExt_zero (w : Window) (H : ℝ) (j : ℕ) : stagedNuExt w H j 0 = 0 :=
  le_antisymm ((stagedNuExt_le H j [] (by simp [stagedListValue])).trans
    (by simp [stagedListMass])) bot_le

/-- Subadditivity of the presentation infimum. -/
theorem stagedNuExt_add_le (w : Window) (H : ℝ) (j : ℕ) (y₁ y₂ : PreparedCoords w) :
    stagedNuExt w H j (y₁ + y₂) ≤ stagedNuExt w H j y₁ + stagedNuExt w H j y₂ := by
  unfold stagedNuExt
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun l₁ h₁ => le_iInf₂ fun l₂ h₂ => ?_
  refine (stagedNuExt_le H j (l₁ ++ l₂) ?_).trans_eq (stagedListMass_append H j l₁ l₂)
  rw [stagedListValue_append, h₁, h₂]

theorem stagedNuExt_smul_le (w : Window) (H : ℝ) (j : ℕ) (c : ℂ) (y : PreparedCoords w) :
    stagedNuExt w H j (c • y) ≤ ‖c‖ₑ * stagedNuExt w H j y := by
  by_cases hc : c = 0
  · subst hc
    simp [stagedNuExt_zero]
  · have h0 : ‖c‖ₑ ≠ 0 := by simpa using hc
    have ht : ‖c‖ₑ ≠ ⊤ := enorm_ne_top
    unfold stagedNuExt
    rw [ENNReal.mul_iInf_of_ne h0 ht]
    refine le_iInf fun l => ?_
    rw [ENNReal.mul_iInf_of_ne h0 ht]
    refine le_iInf fun hl => ?_
    refine (stagedNuExt_le H j (l.map (StagedTerm.scale c)) ?_).trans_eq ?_
    · rw [stagedListValue_scale, hl]
    · exact stagedListMass_scale H j c l

/-- Homogeneity of the presentation infimum. -/
theorem stagedNuExt_smul (w : Window) (H : ℝ) (j : ℕ) (c : ℂ) (y : PreparedCoords w) :
    stagedNuExt w H j (c • y) = ‖c‖ₑ * stagedNuExt w H j y := by
  by_cases hc : c = 0
  · subst hc
    simp [stagedNuExt_zero]
  · refine le_antisymm (stagedNuExt_smul_le w H j c y) ?_
    have h := stagedNuExt_smul_le w H j c⁻¹ (c • y)
    rw [inv_smul_smul₀ hc, enorm_inv hc] at h
    have h0 : ‖c‖ₑ ≠ 0 := by simpa using hc
    have ht : ‖c‖ₑ ≠ ⊤ := enorm_ne_top
    calc ‖c‖ₑ * stagedNuExt w H j y ≤ ‖c‖ₑ * (‖c‖ₑ⁻¹ * stagedNuExt w H j (c • y)) := by gcongr
      _ = stagedNuExt w H j (c • y) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- The mask of the low-mode positive even projection: nonempty monomials in the `φ`-block (the
infrared-mode generators; the `ξ`-block is substituted away) of even degree. No conservation
clause: the prepared jets are not translation invariant. -/
def stagedLowModeMask (w : Window) (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    Prop :=
  S.Nonempty ∧ (∀ l ∈ S, InPhiBlock l) ∧ Even S.card

/-- The low-mode positive even projection of the prepared coordinates: the `φ`-block part of
even degree `≥ 2`. -/
def stagedLowModeProjection (w : Window) : PreparedCoords w →ₗ[ℂ] PreparedCoords w :=
  open Classical in
  LinearMap.pi fun S => if stagedLowModeMask w S then LinearMap.proj S else 0

open Classical in
theorem stagedLowModeProjection_apply (w : Window) (y : PreparedCoords w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    stagedLowModeProjection w y S = if stagedLowModeMask w S then y S else 0 := by
  unfold stagedLowModeProjection
  by_cases h : stagedLowModeMask w S <;> simp [h]

theorem stagedLowModeProjection_idem (w : Window) (y : PreparedCoords w) :
    stagedLowModeProjection w (stagedLowModeProjection w y) = stagedLowModeProjection w y := by
  classical
  funext S
  simp only [stagedLowModeProjection_apply]
  by_cases h : stagedLowModeMask w S <;> simp [h]

/-- The spanning statement: every low-mode positive even projection has a finite-cost
presentation (Fourier inversion spans the mask, It is PROVEN for every `H` as
`packet9StagedPresentationSpans` in `FiniteWindowStagedMaskWords`; this `def` only
names the statement. -/
def Packet9StagedPresentationSpans (H : ℝ) : Prop :=
  ∀ (w : Window) (j : ℕ) (y : PreparedCoords w),
    stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤

/-- The staged presentation seminorm at stage `j`: the presentation infimum of the low-mode
positive even projection, under the spanning hypothesis. -/
def stagedSeminorm (w : Window) (H : ℝ) (j : ℕ)
    (hfin : ∀ y : PreparedCoords w, stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤) :
    Seminorm ℂ (PreparedCoords w) where
  toFun y := (stagedNuExt w H j (stagedLowModeProjection w y)).toReal
  map_zero' := by simp [stagedNuExt_zero]
  add_le' x y := by
    rw [map_add]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin x, hfin y⟩)
      (stagedNuExt_add_le w H j _ _)).trans_eq (ENNReal.toReal_add (hfin x) (hfin y))
  neg' x := by
    have h := stagedNuExt_smul w H j (-1) (stagedLowModeProjection w x)
    simp only [map_neg, enorm_neg, enorm_one, one_mul, neg_smul, one_smul] at h ⊢
    rw [h]
  smul' c x := by
    simp only [map_smul, stagedNuExt_smul]
    rw [ENNReal.toReal_mul, toReal_enorm]

theorem stagedSeminorm_apply (w : Window) (H : ℝ) (j : ℕ)
    (hfin : ∀ y : PreparedCoords w, stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤)
    (y : PreparedCoords w) :
    stagedSeminorm w H j hfin y = (stagedNuExt w H j (stagedLowModeProjection w y)).toReal :=
  rfl

/-- A finite-cost presentation of a vector fixed by the low-mode projection bounds its seminorm
by the cost. -/
theorem stagedSeminorm_le_of_presentation (w : Window) (H : ℝ) (j : ℕ)
    (hfin : ∀ y : PreparedCoords w, stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤)
    (l : List (StagedTerm w)) (hl : stagedListMass H j l ≠ ⊤)
    (hP : stagedLowModeProjection w (stagedListValue l) = stagedListValue l) :
    stagedSeminorm w H j hfin (stagedListValue l) ≤ (stagedListMass H j l).toReal := by
  rw [stagedSeminorm_apply, hP]
  exact ENNReal.toReal_mono hl (stagedNuExt_le H j l rfl)

/-- Under the spanning hypothesis, the stage-indexed staged seminorms form the family that fills
the `ν` slot of `Packet9StagedJetEstimates`. -/
theorem exists_stagedSeminorm {H : ℝ} (hspan : Packet9StagedPresentationSpans H) :
    ∃ ν : ∀ w : Window, ℕ → Seminorm ℂ (PreparedCoords w),
      ∀ w j y, ν w j y = (stagedNuExt w H j (stagedLowModeProjection w y)).toReal := by
  refine ⟨fun w j => stagedSeminorm w H j (hspan w j), ?_⟩
  intro w j y
  exact stagedSeminorm_apply w H j (hspan w j) y

/-- Non-vacuity: the root bound of order one pins every seminorm of the family from
below by the tested quantity; in particular a root derivative that does not vanish forces a
positive seminorm. -/
theorem packet9_rootBound_pins_seminorm (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (T : ℕ → Set (PreparedCoords w)) (ν : ℕ → Seminorm ℂ (PreparedCoords w)) (r : ℕ → ℝ)
    (j : ℕ) (hroot : Packet9PreparedRootBounds w g F T ν r j)
    (y : PreparedCoords w) (hy : y ∈ T j) :
    ‖iteratedFDeriv ℂ 1 (packet9PreparedShellRoot w g j
      (packet9PreparedShellCoordinates w g F j 0))
      (packet9PreparedShellCoordinates w g F j 0) (fun _ => y)‖ ≤ r 1 * ν j y := by
  simpa using hroot 1 le_rfl (fun _ => y) (fun _ => hy)

theorem packet9_rootBound_pos_of_ne_zero (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (T : ℕ → Set (PreparedCoords w)) (ν : ℕ → Seminorm ℂ (PreparedCoords w)) (r : ℕ → ℝ)
    (j : ℕ) (hroot : Packet9PreparedRootBounds w g F T ν r j)
    (y : PreparedCoords w) (hy : y ∈ T j)
    (hne : iteratedFDeriv ℂ 1 (packet9PreparedShellRoot w g j
      (packet9PreparedShellCoordinates w g F j 0))
      (packet9PreparedShellCoordinates w g F j 0) (fun _ => y) ≠ 0) :
    0 < ν j y := by
  have h := packet9_rootBound_pins_seminorm w g F T ν r j hroot y hy
  have hpos : 0 < ‖iteratedFDeriv ℂ 1 (packet9PreparedShellRoot w g j
      (packet9PreparedShellCoordinates w g F j 0))
      (packet9PreparedShellCoordinates w g F j 0) (fun _ => y)‖ := norm_pos_iff.2 hne
  by_contra hν
  have hν0 : ν j y = 0 := le_antisymm (not_lt.1 hν) (apply_nonneg _ _)
  rw [hν0, mul_zero] at h
  exact absurd hpos (not_lt.2 h)

/-! ### The carry: scale halving and field division -/

/-- The field division `rescaleEven a` in coordinates: the degree-`2k` coordinates are multiplied
by `a^k`. -/
def stagedFieldDivision (w : Window) (a : ℂ) : PreparedCoords w →ₗ[ℂ] PreparedCoords w :=
  LinearMap.pi fun S => (a ^ (S.card / 2)) • LinearMap.proj S

theorem stagedFieldDivision_apply (w : Window) (a : ℂ) (y : PreparedCoords w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    stagedFieldDivision w a y S = a ^ (S.card / 2) * y S := by
  simp [stagedFieldDivision]

/-- The field division acts on a term as the scalar `a^{f/2}` on its coefficient. -/
theorem StagedTerm.fieldDivision_value {w : Window} (a : ℂ) (t : StagedTerm w) :
    stagedFieldDivision w a t.value = (t.scale (a ^ (t.f / 2))).value := by
  funext S
  rw [stagedFieldDivision_apply]
  by_cases hS : S.card = t.f
  · rw [hS]
    exact (mul_assoc _ _ _).symm
  · rw [t.value_apply_of_card_ne S hS, (t.scale (a ^ (t.f / 2))).value_apply_of_card_ne S hS,
      mul_zero]

theorem stagedLowModeProjection_fieldDivision (w : Window) (a : ℂ) (y : PreparedCoords w) :
    stagedLowModeProjection w (stagedFieldDivision w a y) =
      stagedFieldDivision w a (stagedLowModeProjection w y) := by
  classical
  funext S
  rw [stagedLowModeProjection_apply, stagedFieldDivision_apply, stagedFieldDivision_apply,
    stagedLowModeProjection_apply]
  by_cases h : stagedLowModeMask w S <;> simp [h]

/-- The real inequality behind the carry: for `d ≥ 1` leg pairs, scale halving and a field
division `(1+z)⁻¹` with `‖z‖ ≤ 1/201` cost at most `201/400`. -/
theorem stagedCarry_real (H s : ℝ) (hH : 0 ≤ H) (hs : 0 < s) (d b : ℕ) (hd : 1 ≤ d) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201) :
    ‖((1 + z)⁻¹) ^ d‖ * ((H * Real.sqrt (s / 2)) ^ (d + d) * (s / 2) ^ b) ≤
      201 / 400 * ((H * Real.sqrt s) ^ (d + d) * s ^ b) := by
  have h1 : (200 / 201 : ℝ) ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h2 : ‖(1 + z)⁻¹‖ / 2 ≤ 201 / 400 := by
    rw [norm_inv]
    have : ‖1 + z‖⁻¹ ≤ 201 / 200 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hm0 : 0 ≤ ‖(1 + z)⁻¹‖ / 2 := by positivity
  have hmd : (‖(1 + z)⁻¹‖ / 2) ^ d ≤ 201 / 400 :=
    (pow_le_pow_of_le_one hm0 (by linarith) hd).trans (by simpa using h2)
  have hb : ((1 : ℝ) / 2) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have e1 : (H * Real.sqrt (s / 2)) ^ (d + d) = ((1 : ℝ) / 2) ^ d * (H * Real.sqrt s) ^ (d + d) := by
    have hA : (H * Real.sqrt (s / 2)) ^ (d + d) = (H ^ 2 * (s / 2)) ^ d := by
      rw [← two_mul, pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
    have hB : (H * Real.sqrt s) ^ (d + d) = (H ^ 2 * s) ^ d := by
      rw [← two_mul, pow_mul, mul_pow, Real.sq_sqrt hs.le]
    rw [hA, hB, ← mul_pow]
    congr 1
    ring
  have e2 : (s / 2) ^ b = ((1 : ℝ) / 2) ^ b * s ^ b := by
    rw [← mul_pow]; congr 1; ring
  have hnn : 0 ≤ (H * Real.sqrt s) ^ (d + d) * s ^ b := by positivity
  calc ‖((1 + z)⁻¹) ^ d‖ * ((H * Real.sqrt (s / 2)) ^ (d + d) * (s / 2) ^ b)
      = (‖(1 + z)⁻¹‖ / 2) ^ d * ((1 : ℝ) / 2) ^ b * ((H * Real.sqrt s) ^ (d + d) * s ^ b) := by
        rw [norm_pow, e1, e2, div_eq_mul_inv ‖(1 + z)⁻¹‖ 2, mul_pow]
        simp only [one_div]
        ring
    _ ≤ 201 / 400 * 1 * ((H * Real.sqrt s) ^ (d + d) * s ^ b) := by gcongr
    _ = _ := by ring

/-- The carry bound for one term: the term, rescaled by the field division and read at the next
stage, costs at most `201/400` of the term. -/
theorem StagedTerm.mass_carry_le {w : Window} (H : ℝ) (hH : 0 ≤ H) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201) (t : StagedTerm w) :
    (t.scale (((1 + z)⁻¹) ^ (t.f / 2))).mass H (j + 1) ≤
      ENNReal.ofReal (201 / 400) * t.mass H j := by
  obtain ⟨d, hd⟩ := t.even_f
  have hd1 : 1 ≤ d := by have := t.two_le; omega
  have hfd : t.f / 2 = d := by omega
  have hreal := stagedCarry_real H (stagedScale j) hH (stagedScale_pos j) d
    (ordinaryJetOrder t.dirs) hd1 z hz
  have hkey : ‖((1 + z)⁻¹) ^ d‖ₑ * ENNReal.ofReal ((H * Real.sqrt (stagedScale (j + 1))) ^ t.f *
        (stagedScale (j + 1)) ^ ordinaryJetOrder t.dirs) ≤
      ENNReal.ofReal (201 / 400) * ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ t.f *
        (stagedScale j) ^ ordinaryJetOrder t.dirs) := by
    have hpow (x : ℝ) : x ^ t.f = x ^ (d + d) := by rw [hd]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num), stagedScale_succ]
    simp only [hpow]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [StagedTerm.mass_scale, hfd]
  unfold StagedTerm.mass
  calc ‖((1 + z)⁻¹) ^ d‖ₑ * (‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (stagedScale (j + 1))) ^ t.f *
        (stagedScale (j + 1)) ^ ordinaryJetOrder t.dirs) * t.kernel.variation Set.univ))
      = ‖t.coeff‖ₑ * ((‖((1 + z)⁻¹) ^ d‖ₑ * ENNReal.ofReal ((H * Real.sqrt (stagedScale (j + 1))) ^ t.f *
        (stagedScale (j + 1)) ^ ordinaryJetOrder t.dirs)) * t.kernel.variation Set.univ) := by ring
    _ ≤ ‖t.coeff‖ₑ * ((ENNReal.ofReal (201 / 400) * ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ t.f *
        (stagedScale j) ^ ordinaryJetOrder t.dirs)) * t.kernel.variation Set.univ) := by gcongr
    _ = _ := by ring

theorem stagedFieldDivision_listValue {w : Window} (a : ℂ) (l : List (StagedTerm w)) :
    stagedListValue (l.map fun t => t.scale (a ^ (t.f / 2))) =
      stagedFieldDivision w a (stagedListValue l) := by
  induction l with
  | nil => simp [stagedListValue]
  | cons t l ih =>
    simp only [stagedListValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ← StagedTerm.fieldDivision_value, ← ih]

theorem stagedListMass_carry_le {w : Window} (H : ℝ) (hH : 0 ≤ H) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201) (l : List (StagedTerm w)) :
    stagedListMass H (j + 1) (l.map fun t => t.scale (((1 + z)⁻¹) ^ (t.f / 2))) ≤
      ENNReal.ofReal (201 / 400) * stagedListMass H j l := by
  induction l with
  | nil => simp [stagedListMass]
  | cons t l ih =>
    simp only [stagedListMass, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add]
    exact add_le_add (StagedTerm.mass_carry_le H hH j z hz t) ih

/-- The carry bound for the presentation infimum: `ν_{j+1}(R y) ≤ (201/400) ν_j(y)` for the
field division `R = rescaleEven (1+z)⁻¹`, `‖z‖ ≤ 1/201`, `H ≥ 0`. -/
theorem stagedNuExt_fieldDivision_le (w : Window) (H : ℝ) (hH : 0 ≤ H) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201) (y : PreparedCoords w) :
    stagedNuExt w H (j + 1) (stagedFieldDivision w (1 + z)⁻¹ y) ≤
      ENNReal.ofReal (201 / 400) * stagedNuExt w H j y := by
  have h0 : ENNReal.ofReal (201 / 400) ≠ 0 := by simp
  have ht : ENNReal.ofReal (201 / 400) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold stagedNuExt
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  refine le_iInf fun l => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  refine le_iInf fun hl => ?_
  refine (stagedNuExt_le H (j + 1) (l.map fun t => t.scale (((1 + z)⁻¹) ^ (t.f / 2))) ?_).trans
    (stagedListMass_carry_le H hH j z hz l)
  rw [stagedFieldDivision_listValue, hl]

/-- The carry bound for the staged seminorms: scale halving and field division
`(1+z)⁻¹`, `‖z‖ ≤ 1/201`, contract by `201/400`. -/
theorem stagedSeminorm_fieldDivision_le (w : Window) (H : ℝ) (hH : 0 ≤ H) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201)
    (hfin : ∀ y : PreparedCoords w, stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤)
    (hfin' : ∀ y : PreparedCoords w, stagedNuExt w H (j + 1) (stagedLowModeProjection w y) ≠ ⊤)
    (y : PreparedCoords w) :
    stagedSeminorm w H (j + 1) hfin' (stagedFieldDivision w (1 + z)⁻¹ y) ≤
      201 / 400 * stagedSeminorm w H j hfin y := by
  rw [stagedSeminorm_apply, stagedSeminorm_apply, stagedLowModeProjection_fieldDivision]
  have h := stagedNuExt_fieldDivision_le w H hH j z hz (stagedLowModeProjection w y)
  have hne : ENNReal.ofReal (201 / 400) * stagedNuExt w H j (stagedLowModeProjection w y) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)
  have := ENNReal.toReal_mono hne h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

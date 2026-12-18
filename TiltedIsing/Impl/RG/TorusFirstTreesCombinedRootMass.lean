-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesConstantRooting
public import TiltedIsing.Impl.RG.TorusFirstTreesSourceBounds
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # Constant root comparison with the actual torus free-source coefficients

The interaction support and free-source edges carry separate root masses
(the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG
open Lozenge

/-- Original interaction patterns and genuine free-source edges are distinct
input labels even when they have the same spatial support. -/
abbrev TorusFirstTreesInput (T : RGTorusShape) (F : Finset (RGTorusEdgeOrbit T)) :=
  RGTorusPattern T ⊕ {e // e ∈ F}

/-- The physical quotient support of an interaction or a source input. -/
noncomputable def torusFirstTreesInputSupport {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} :
    TorusFirstTreesInput T F → Finset (QuotientHexVertex (rgPeriodLattice T.basis))
  | .inl P => rgTorusPatternSupport P
  | .inr e => rgTorusEdgeOrbitSupport e.val

/-- For the free-source input the scalar is the actual edge coefficient
times its source increment. A uniform factor pays its two field slots. -/
noncomputable def torusFirstTreesCombinedActivity {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (interaction : RGTorusPattern T → ℝ≥0∞) (K : ℝ≥0∞) :
    TorusFirstTreesInput T F → ℝ≥0∞
  | .inl P => interaction P
  | .inr e => K * ENNReal.ofReal
      ‖rgBerezinEdgeCoefficient T w y e.val * (Complex.exp (A e.val) - 1)‖

private theorem edgeSupport_card {T : RGTorusShape} (e : RGTorusEdgeOrbit T) :
    (rgTorusEdgeOrbitSupport e).card = 2 := by
  have hw : (rgTorusEdgeWhiteEndpoint e).2 = false := by
    simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]
  have hne : e.1.val ≠ rgTorusEdgeWhiteEndpoint e := by
    intro h
    have hc := congrArg Prod.snd h
    simp [hw, e.1.2] at hc
  simp [rgTorusEdgeOrbitSupport, hne]

private theorem combinedActivity_rootMass_le
    {T : RGTorusShape} (F : Finset (RGTorusEdgeOrbit T)) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (interaction : RGTorusPattern T → ℝ≥0∞) (u : ℝ) (hu : 0 ≤ u) (δ K : ℝ≥0∞)
    (hi : ∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (rgTorusPatternSupport P) else 0) ≤ δ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let E := K * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * u))
    (∑' p : TorusFirstTreesInput T F, if x ∈ torusFirstTreesInputSupport p then
      torusFirstTreesCombinedActivity w y A interaction K p *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (torusFirstTreesInputSupport p) else 0) ≤
      δ + ∑ e ∈ F, if x ∈ rgTorusEdgeOrbitSupport e then E else 0 := by
  intro E
  let V := QuotientHexVertex (rgPeriodLattice T.basis)
  let j (x : V) := ∑ e ∈ F, if x ∈ rgTorusEdgeOrbitSupport e then E else 0
  have hexp (e : RGTorusEdgeOrbit T) :
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (rgTorusEdgeOrbitSupport e) = ENNReal.ofReal (Real.exp (2 * u)) := by
    rw [firstTreeExpWeight_ofReal u hu, edgeSupport_card]
    norm_num [mul_comm]
  have hedge :
      (∑' e : {e // e ∈ F}, if x ∈ rgTorusEdgeOrbitSupport e.val then
        (K * ENNReal.ofReal
          ‖rgBerezinEdgeCoefficient T w y e.val * (Complex.exp (A e.val) - 1)‖) *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
            (rgTorusEdgeOrbitSupport e.val) else 0) ≤ j x := by
    unfold j
    rw [tsum_fintype, ← Finset.sum_attach F]
    change (∑ e ∈ F.attach, _) ≤ _
    apply Finset.sum_le_sum
    intro e _
    by_cases h : x ∈ rgTorusEdgeOrbitSupport e.val
    · simp only [h, ite_true, hexp]
      have hs := rgFreeSourceEdgeBound (rgBerezinEdgeCoefficient T w y e.val)
        (A e.val) ρ (rgBerezinEdgeCoefficient_norm_le_one w y hy T e.val)
        (hA _ e.property) hρ hρ₁
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hs) bot_le) bot_le
    · simp [h]
  rw [tsum_fintype, Fintype.sum_sum_type]
  simp only [torusFirstTreesInputSupport, torusFirstTreesCombinedActivity]
  have h := add_le_add (hi x) hedge
  rw [tsum_fintype, tsum_fintype] at h
  refine le_trans ?_ h
  apply le_of_eq
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;>
    intro P _ <;> split_ifs with hmem <;> simp [hmem]

/-- Combined positive support-tree bounds with the free quadratic source
included in the descendant activity. The source incidence contributes
at most three edges at any quotient triangle. -/
theorem torusFirstTrees_combinedRootedSeries_le_of_interactionRooted
    {T : RGTorusShape} (F : Finset (RGTorusEdgeOrbit T)) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (interaction : RGTorusPattern T → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ K : ℝ≥0∞)
    (hrow : ∀ x, (∑' z, k x z) ≤ G)
    (hi : ∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (rgTorusPatternSupport P) else 0) ≤ δ) :
    let E := K * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * u))
    ∀ x, firstTreePatternSeries (torusFirstTreesInputSupport (F := F))
      (torusFirstTreesCombinedActivity w y A interaction K) k x ≤
      (δ + 3 * E) / (1 - 4 * (G * (δ + 3 * E) / ENNReal.ofReal u)) := by
  intro E x
  let V := QuotientHexVertex (rgPeriodLattice T.basis)
  letI : Finite V := T.quotient_finite
  letI : Countable V := inferInstance
  apply firstTreePatternSeries_bound _ _ _ u hu G _ hrow
  intro z
  have h := combinedActivity_rootMass_le F w y hy A ρ hρ hρ₁ hA interaction u hu.le δ K hi z
  have hj : (∑ e ∈ F, if z ∈ rgTorusEdgeOrbitSupport e then E else 0) ≤ 3 * E := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast torusFirstTrees_freeSource_incident_card F z) bot_le
  have hbound := h.trans (add_le_add_right hj δ)
  convert hbound using 1
  apply tsum_congr
  intro p
  split_ifs <;> rfl

/-- In the combined positive support-tree majorant, rooting in the interaction
costs the torus volume and rooting in the source part costs the number of
specified source edges. The uniform rate for nonroot vertices uses the
degree-three incidence bound. -/
theorem torusFirstTrees_combinedWindowSeries_le_of_interactionRooted
    {T : RGTorusShape} (F : Finset (RGTorusEdgeOrbit T)) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (interaction : RGTorusPattern T → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ K : ℝ≥0∞)
    (hrow : ∀ x, (∑' z, k x z) ≤ G)
    (hi : ∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (rgTorusPatternSupport P) else 0) ≤ δ) :
    let V := QuotientHexVertex (rgPeriodLattice T.basis)
    letI : Finite V := T.quotient_finite
    letI : Fintype V := Fintype.ofFinite _
    let E := K * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * u))
    firstTreeWindowPatternSeries (torusFirstTreesInputSupport (F := F))
      (torusFirstTreesCombinedActivity w y A interaction K) k ≤
      ((Fintype.card V : ℝ≥0∞) * δ + (F.card : ℝ≥0∞) * (2 * E)) /
        (1 - 4 * (G * (δ + 3 * E) / ENNReal.ofReal u)) := by
  let V := QuotientHexVertex (rgPeriodLattice T.basis)
  letI : Finite V := T.quotient_finite
  letI : Fintype V := Fintype.ofFinite _
  let E := K * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * u))
  let j (x : V) := ∑ e ∈ F, if x ∈ rgTorusEdgeOrbitSupport e then E else 0
  have hj (x : V) : j x ≤ 3 * E := by
    dsimp [j]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast torusFirstTrees_freeSource_incident_card F x) bot_le
  have hJ : (∑ x : V, j x) ≤ (F.card : ℝ≥0∞) * (2 * E) := by
    unfold j
    rw [Finset.sum_comm]
    apply le_of_eq
    calc
      _ = ∑ _e ∈ F, 2 * E := by
        apply Finset.sum_congr rfl
        intro e _
        have hfilter : (Finset.univ.filter fun x : V => x ∈ rgTorusEdgeOrbitSupport e) =
            rgTorusEdgeOrbitSupport e := by
          ext x
          simp
        rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, edgeSupport_card]
        norm_num
      _ = _ := by simp [nsmul_eq_mul]
  refine torusFirstTrees_windowSeries_le_separateRootMasses _ _ k ?_ u hu G (δ + 3 * E)
    hrow (fun _ => δ) j _ _ ?_ (by simp [nsmul_eq_mul]) hJ
  · intro p
    cases p with
    | inl P =>
      obtain ⟨e, he⟩ := P.property.1
      exact ⟨e.1.val, Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩⟩
    | inr e => exact ⟨e.val.1.val, by simp [torusFirstTreesInputSupport, rgTorusEdgeOrbitSupport]⟩
  · intro x
    have h := combinedActivity_rootMass_le F w y hy A ρ hρ hρ₁ hA interaction u hu.le δ K hi x
    have hlocal : (∑' p : TorusFirstTreesInput T F, if x ∈ torusFirstTreesInputSupport p then
        torusFirstTreesCombinedActivity w y A interaction K p *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
            (torusFirstTreesInputSupport p) else 0) ≤ δ + j x := h
    refine ⟨?_, ?_⟩
    · convert hlocal.trans (add_le_add_right (hj x) δ) using 1
      apply tsum_congr
      intro p
      split_ifs <;> rfl
    · convert hlocal using 1
      apply tsum_congr
      intro p
      split_ifs <;> rfl

end TiltedIsing.Impl.RG

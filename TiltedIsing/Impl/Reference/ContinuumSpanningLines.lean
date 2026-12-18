-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumShellMass
public import TiltedIsing.Impl.Reference.ContinuumShellDeterminant
public import TiltedIsing.Impl.RG.ReferencePlanarTreeIntegral
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import TiltedIsing.Impl.RG.ReferencePlanarPlacedSteinerWeight
import TiltedIsing.Impl.RG.ReferenceUVSteinerTuples
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! # Root-pinned spanning lines on the absorbed planar shell -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Integrate the weighted line costs on a pinned tree. The individual
line budgets can include a displaced line or a derivative at one edge. -/
theorem planarSpanningLines_weighted_le (κ t : ℝ) (hκ : 0 ≤ κ)
    {r : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
    {O : Type*} [Fintype O] [Nonempty O]
    (root : Fin (r+1)) (rank : Fin (r+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (v : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i)
    (a : ∀ i : {i : Fin (r+1) // i ≠ root}, J (p i))
    (b : ∀ i : {i : Fin (r+1) // i ≠ root}, J i.val)
    (fwd : {i : Fin (r+1) // i ≠ root} → Bool)
    (L : {i : Fin (r+1) // i ≠ root} → (ℝ × ℝ) → ℝ≥0∞)
    (hL : ∀ i, Measurable (L i)) (M : {i : Fin (r+1) // i ≠ root} → ℝ≥0∞)
    (hmass : ∀ i, (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) * L i x) ≤ M i) :
    let I := {i : Fin (r+1) // i ≠ root}
    let x (y : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (k : J i) := v i k + y i
    let D (y : Fin (r+1) → ℝ × ℝ) (i : I) :=
      if fwd i then x y i.val (b i) - x y (p i) (a i) else x y (p i) (a i) - x y i.val (b i)
    (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x y (out o).1 (out o).2)) *
          ∏ i : I, L i (D y i) ∂referencePlanar_pinnedPi root) ≤
      (∏ i, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • v i k))) * ∏ i, M i := by
  classical
  intro I x D
  let W := ∏ i, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • v i k))
  let F (i : I) (q : ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • q) 0) * L i q
  let offset (i : I) :=
    if fwd i then v i.val (b i) - v (p i) (a i) else v (p i) (a i) - v i.val (b i)
  let G (i : I) (q : ℝ × ℝ) := F i ((if fwd i then q else -q) + offset i)
  have hF (i : I) : Measurable (F i) := by
    have hw : Continuous (fun q : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (t • q) 0) := by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop
    exact hw.measurable.ennreal_ofReal.mul (hL i)
  have hG (i : I) : Measurable (G i) := by
    unfold G
    apply (hF i).comp
    split_ifs <;> fun_prop
  have hD (y : Fin (r+1) → ℝ × ℝ) (i : I) :
      F i (D y i) = G i (y i.val - y (p i)) := by
    unfold D G x offset
    split_ifs <;> congr 1 <;> abel
  have hW (y : Fin (r+1) → ℝ × ℝ) :
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x y (out o).1 (out o).2)) ≤
        W * ∏ i, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • D y i) 0) := by
    have h := referencePlanar_placedSteinerWeight_le_tree κ t hκ root rank hr p hp v y out a b fwd
    have hi (i : Fin (r+1)) : 0 ≤ referenceUV_steinerTupleWeight κ (fun k => t • v i k) := by
      unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
      positivity
    have he (i : I) : 0 ≤ referenceUV_steinerEdgeWeight κ (t • D y i) 0 := by
      unfold referenceUV_steinerEdgeWeight
      positivity
    have hh : ENNReal.ofReal (referenceUV_steinerTupleWeight κ
        (fun o => t • x y (out o).1 (out o).2)) ≤
        ENNReal.ofReal ((∏ i, referenceUV_steinerTupleWeight κ (fun k => t • v i k)) *
          ∏ i : I, referenceUV_steinerEdgeWeight κ (t • D y i) 0) := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hi i),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hi i),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => he i)] at hh
    exact hh
  have hmassG (i : I) : ∫⁻ q, G i q ≤ M i := by
    have hi : (∫⁻ q, G i q) = ∫⁻ q, F i q := by
      unfold G
      split_ifs
      · exact lintegral_add_right_eq_self (F i) _
      · calc
          _ = ∫⁻ q : ℝ × ℝ, F i (q + offset i) :=
            (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).lintegral_comp
              (show Measurable (fun q => F i (q + offset i)) from
                (hF i).comp (measurable_id.add_const _))
          _ = _ := lintegral_add_right_eq_self (F i) _
    rw [hi]
    exact hmass i
  have hprod : Measurable (fun y : Fin (r+1) → ℝ × ℝ =>
      ∏ i : I, G i (y i.val - y (p i))) :=
    Finset.measurable_prod _ fun i _ => (hG i).comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))
  calc
    _ ≤ ∫⁻ y, W * ∏ i : I, G i (y i.val - y (p i)) ∂referencePlanar_pinnedPi root := by
      apply lintegral_mono
      intro y
      refine (mul_le_mul' (hW y) le_rfl).trans_eq ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      exact congrArg (W * ·) (Finset.prod_congr rfl fun i _ => hD y i)
    _ = W * ∏ i : I, ∫⁻ q, G i q := by
      rw [lintegral_const_mul W hprod, referencePlanar_pinnedTree_lintegral root rank p hp G hG]
    _ ≤ W * ∏ i : I, M i :=
      mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => hmassG i)

/-- The spatial part of a fixed planar tree placement, with the source
block pinned at the root. The black and white slots and the orientation
of each contraction are kept at their actual lifted positions. Input
weights are evaluated on the blocks' relative coordinates. -/
theorem absorbedPlanarShell_spanningLines_weighted_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {r : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
        {O : Type*} [Fintype O] [Nonempty O]
        (root : Fin (r+1)) (rank : Fin (r+1) → ℕ)
        (_hr : ∀ i, i ≠ root → rank root < rank i)
        (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (_hp : ∀ i, rank (p i) < rank i.val)
        (v : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i)
        (a : ∀ i : {i : Fin (r+1) // i ≠ root}, J (p i))
        (b : ∀ i : {i : Fin (r+1) // i ≠ root}, J i.val)
        (fwd : {i : Fin (r+1) // i ≠ root} → Bool)
        (χ ψ : {i : Fin (r+1) // i ≠ root} → ℤˣ),
        let I := {i : Fin (r+1) // i ≠ root}
        let x (y : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (k : J i) := v i k + y i
        let C (y : Fin (r+1) → ℝ × ℝ) (i : I) :=
          if fwd i then
            -absorbedPlanarShellEntry P c j z (χ i, x y i.val (b i)) (ψ i, x y (p i) (a i))
          else
            -absorbedPlanarShellEntry P c j z (χ i, x y (p i) (a i)) (ψ i, x y i.val (b i))
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ
                  (fun o => t • x y (out o).1 (out o).2)) *
            ∏ i : I, ‖C y i‖ₑ ∂referencePlanar_pinnedPi root) ≤
          (∏ i, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • v i k))) *
            ENNReal.ofReal (B / ((2 : ℝ) ^ j)⁻¹) ^ r := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := absorbedPlanarShell_weightedMass P hc
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz κ t hκ hk ht hts r J _ O _ _ root rank hr p hp v out a b fwd χ ψ I x C
  let M := ENNReal.ofReal (B / ((2 : ℝ) ^ j)⁻¹)
  let D (y : Fin (r+1) → ℝ × ℝ) (i : I) :=
    if fwd i then x y i.val (b i) - x y (p i) (a i) else x y (p i) (a i) - x y i.val (b i)
  let L (i : I) (q : ℝ × ℝ) := ‖shellInverseFourierInterpolation (P.shellMultiplier c j z (χ i)) q‖ₑ
  have hL (i : I) : Measurable (L i) :=
    (P.continuous_planarShell_scale c hc j (hz.trans_lt (by norm_num)) (χ i)).measurable.enorm
  have hC (y : Fin (r+1) → ℝ × ℝ) (i : I) : ‖C y i‖ₑ ≤ L i (D y i) := by
    by_cases h : χ i = ψ i <;> cases hi : fwd i <;>
      simp [C, D, L, h, hi, absorbedPlanarShellEntry]
  refine (lintegral_mono (fun y => mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => hC y i))).trans ?_
  refine (planarSpanningLines_weighted_le κ t hκ root rank hr p hp v out a b fwd L hL
    (fun _ => M) (fun i => hmass j z hz (χ i) κ t hκ hk ht hts)).trans_eq ?_
  have : Unique {i : Fin (r+1) // i = root} :=
    ⟨⟨root, rfl⟩, fun i => Subtype.ext i.2⟩
  have hI : Fintype.card I = r := by simp [I, Fintype.card_subtype_compl]
  rw [Finset.prod_const, Finset.card_univ, hI]

/-- One differentiated spanning line costs one fewer inverse power of
 the receiving radius in the pinned placement integral. The displacement
 derivative is evaluated at the same position that enters the Steiner weight. -/
theorem absorbedPlanarShell_markedSpanningLines_weighted_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {r : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
        {O : Type*} [Fintype O] [Nonempty O]
        (root : Fin (r+1)) (rank : Fin (r+1) → ℕ)
        (_hr : ∀ i, i ≠ root → rank root < rank i)
        (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (_hp : ∀ i, rank (p i) < rank i.val)
        (v : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i)
        (a : ∀ i : {i : Fin (r+1) // i ≠ root}, J (p i))
        (b : ∀ i : {i : Fin (r+1) // i ≠ root}, J i.val)
        (fwd : {i : Fin (r+1) // i ≠ root} → Bool)
        (χ : {i : Fin (r+1) // i ≠ root} → ℤˣ)
        (mark : {i : Fin (r+1) // i ≠ root}),
        let I := {i : Fin (r+1) // i ≠ root}
        let x (y : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (k : J i) := v i k + y i
        let D (y : Fin (r+1) → ℝ × ℝ) (i : I) :=
          if fwd i then x y i.val (b i) - x y (p i) (a i) else x y (p i) (a i) - x y i.val (b i)
        let G (i : I) := shellInverseFourierInterpolation (P.shellMultiplier c j z (χ i))
        let L (i : I) (q : ℝ × ℝ) := if i = mark then ‖fderiv ℝ (G i) q‖ₑ else ‖G i q‖ₑ
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x y (out o).1 (out o).2)) *
          ∏ i : I, L i (D y i) ∂referencePlanar_pinnedPi root) ≤
          (∏ i, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • v i k))) *
            (ENNReal.ofReal B * ENNReal.ofReal (B / ((2 : ℝ) ^ j)⁻¹) ^ (r - 1)) := by
  classical
  obtain ⟨A, κA, hA, hκA, hline⟩ := absorbedPlanarShell_weightedMass P hc
  obtain ⟨D₁, κD, hD₁, hκD, hderiv⟩ := absorbedPlanarShell_fderiv_weightedMass P hc
  let B := max A D₁
  refine ⟨B, min κA κD, hA.trans_le (le_max_left ..), lt_min hκA hκD, ?_⟩
  intro j z hz κ t hκ hk ht hts r J _ O _ _ root rank hr p hp v out a b fwd χ mark I x D G L
  let s := ((2 : ℝ) ^ j)⁻¹
  let M (i : I) := if i = mark then ENNReal.ofReal B else ENNReal.ofReal (B / s)
  have hL (i : I) : Measurable (L i) := by
    by_cases hi : i = mark
    · simp only [L, ite_eq_left hi]
      exact (measurable_fderiv ℝ (G i)).enorm
    · simp only [L, ite_eq_right hi]
      exact (P.continuous_planarShell_scale c hc j (hz.trans_lt (by norm_num)) (χ i)).measurable.enorm
  have hM (i : I) : (∫⁻ q, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • q) 0) * L i q) ≤ M i := by
    by_cases hi : i = mark
    · simp only [L, M, ite_eq_left hi]
      exact (hderiv j z hz (χ i) κ t hκ (hk.trans (min_le_right ..)) ht hts).trans
        (ENNReal.ofReal_le_ofReal (le_max_right ..))
    · simp only [L, M, ite_eq_right hi]
      exact (hline j z hz (χ i) κ t hκ (hk.trans (min_le_left ..)) ht hts).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)))
  refine (planarSpanningLines_weighted_le κ t hκ root rank hr p hp v out a b fwd L hL M hM).trans_eq ?_
  have : Unique {i : Fin (r+1) // i = root} :=
    ⟨⟨root, rfl⟩, fun i => Subtype.ext i.2⟩
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ mark)]
  simp only [M, ite_eq_left rfl]
  rw [show (∏ i ∈ Finset.univ.erase mark, if i = mark then ENNReal.ofReal B else ENNReal.ofReal (B / s)) =
      ∏ _i ∈ Finset.univ.erase mark, ENNReal.ofReal (B / s) by
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)]
  simp [s]

end TiltedIsing.Impl.Reference.Packet7R1

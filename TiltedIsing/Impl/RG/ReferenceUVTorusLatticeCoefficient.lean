-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import Mathlib.Tactic

/-! # The reference coefficients in lattice units

§5.7.1 [`sec:sharp-source-flow`] (the finitely many earlier shells are included in the initial
kernels, and a fixed change of length units puts the first infrared cutoff at one),
Lemma 5.19 [`lem:all-order-reference-sampling`] (the adapted cutoff `χ(Aq/s_0)`), §5.7.2 [`sec:height-covariance`] (the reference
potential in adapted coordinates).

The reference model is defined in adapted units, where the scale-`0`
cutoff retains momenta of norm at most `2`. On a lattice whose initial
infrared scale `s_0` satisfies `2^{-t} ≤ s_0`, the same model in lattice
units is the stretch by `λ = 2^t`: side `λ L`, potential
`λ^{-2} v(·/λ)` (`referenceUV_dilatedPotential L hL t v`), and its
scale-`0` coefficients become the coefficients at reference scale `-t`,
whose retained momenta have norm at most `2^{1-t} ≤ 2 s_0`. This file
proves the exact identity: the lattice-unit coefficient of even degree
`f` is `λ^{f/2-2}` times the pushforward of the adapted-unit coefficient
under `y ↦ λ y`.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem vmap_map' {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : VectorMeasure X ℂ) {f : X → Y} {g : Y → Z} (hf : Measurable f)
    (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  ext A hA
  rw [VectorMeasure.map_apply _ hg hA, VectorMeasure.map_apply _ hf (hg hA),
    VectorMeasure.map_apply _ (hg.comp hf) hA]
  rfl

/-- A bare selection has at most as many retained slots as the action has
field slots. -/
theorem referenceUV_bareSelections_eq_empty {r q f : ℕ} (hf : 4 * r + 2 * q < f) :
    referenceUV_bareSelections r q f = ∅ := by
  classical
  have hN : Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) =
      4 * r + 2 * q := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_add]
    have h₁ : ∀ i : Fin r, referenceUV_bareDegree r q (Fin.castAdd q i) = 4 := fun i => by
      simp [referenceUV_bareDegree, i.isLt]
    have h₂ : ∀ i : Fin q, referenceUV_bareDegree r q (Fin.natAdd r i) = 2 := fun i => by
      simp [referenceUV_bareDegree]
    simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  have h := (Finset.mem_filter.mp hs).2.2
  have hle : firstTreeRoleCount (referenceUV_bareRole s) .external ≤ 4 * r + 2 * q := by
    unfold firstTreeRoleCount
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fin, hN]
  omega

/-- The coefficient family vanishes above the number of field slots. -/
theorem referenceUV_torusCoefficient_eq_zero_of_lt {r q f : ℕ} (hf : 4 * r + 2 * q < f)
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j = 0 := by
  have hz (χ' : Fin q → Bool) (α' : Fin f → Bool × Bool) (j' : Fin f ⊕ Fin q) :
      referenceUV_torusOrderedCoefficient (r := r) L hL v χ' α' M h n j' = 0 := by
    unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
    have he : (Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ' s = α')) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro s _
      obtain ⟨x, hx⟩ := s
      rw [referenceUV_bareSelections_eq_empty hf] at hx
      simp at hx
    rw [he, Finset.sum_empty, smul_zero]
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp only [hz, VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]

/-- The lattice factor `λ^{f/2-2}`, `λ = 2^t`, of a coefficient of degree `f`. -/
@[expose] noncomputable def referenceUV_latticeFactor (t f : ℕ) : ℝ :=
  ((2 : ℝ) ^ t) ^ (f / 2) / ((2 : ℝ) ^ t) ^ 2

theorem referenceUV_latticeFactor_pos (t f : ℕ) : 0 < referenceUV_latticeFactor t f := by
  unfold referenceUV_latticeFactor
  positivity

/-- In the source-free sector at order `r ≥ 1` and even degree `f ≤ 4r`, the
dilation factor is the inverse of the lattice factor. -/
theorem referenceUV_dilationFactor_mul_latticeFactor {r f : ℕ} (hr : 1 ≤ r) (hf : Even f)
    (hfr : f ≤ 4 * r) (t : ℕ) :
    referenceUV_dilationFactor r 0 f (t : ℤ) * referenceUV_latticeFactor t f = 1 := by
  obtain ⟨m, rfl⟩ := hf
  obtain ⟨a, ha⟩ : ∃ a, 2 * r = a + m := ⟨2 * r - m, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, 2 * r = b + 1 := ⟨2 * r - 1, by omega⟩
  have hm : (m + m) / 2 = m := by omega
  have hk : (4 * r + 2 * 0 - (m + m)) / 2 = a := by omega
  have h2r : 2 * r + 0 - 1 = b := by omega
  unfold referenceUV_dilationFactor referenceUV_latticeFactor
  rw [hk, h2r, hm, zpow_natCast]
  set x : ℝ := (2 : ℝ) ^ t with hx
  have hx0 : x ≠ 0 := by positivity
  have e1 : x ^ a * x ^ m = (x ^ 2) ^ r := by rw [← pow_add, ← ha, pow_mul]
  have e2 : (x ^ 2) ^ b * x ^ 2 = (x ^ 2) ^ r * (x ^ 2) ^ r := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hx2 : (x ^ 2) ^ b * x ^ 2 ≠ 0 := by positivity
  calc x ^ a * (((x⁻¹) ^ 2) ^ b * (x ^ 2) ^ r) * (x ^ m / x ^ 2)
      = (x ^ a * x ^ m) * (x ^ 2) ^ r / ((x ^ 2) ^ b * x ^ 2) := by
        rw [inv_pow, inv_pow]
        field_simp
    _ = 1 := by
      rw [e1, e2]
      exact div_self (by positivity)

/-- **The lattice-unit reference coefficient.** For `λ = 2^t`, the
source-free coefficient of even degree `f` and order `r ≥ 1` of the
reference model in lattice units (side `λ L`, potential
`referenceUV_dilatedPotential L hL t v`, reference scale `-t`, upper
cutoff `N`, `N` integrated shells) is `λ^{f/2-2}` times the pushforward under
`y ↦ λ y` of the adapted-unit coefficient (side `L`, scale `0`, `N` shells). -/
theorem referenceUV_torusCoefficient_lattice {r f : ℕ} (hr : 1 ≤ r) (hf : Even f)
    (L : ℝ) (hL : 0 < L) (t : ℕ) (hL' : 0 < (2 : ℝ) ^ t * L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (B : ℝ) (hB : ∀ z, ‖v z‖ ≤ B)
    (α : Fin f → Bool × Bool) (N : ℕ) (j : Fin f ⊕ Fin 0) :
    referenceUV_torusCoefficient (r := r) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_dilatedPotential L hL (t : ℤ) v) (Fin.elim0 : Fin 0 → Bool) α N
          (-(t : ℤ)) N j =
      (referenceUV_latticeFactor t f : ℂ) •
        (referenceUV_torusCoefficient (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α N 0 N j).map
          (fun y => (2 : ℝ) ^ t • y) := by
  by_cases hfr : f ≤ 4 * r
  · have hL'' : 0 < (2 : ℝ) ^ (t : ℤ) * L := by rw [zpow_natCast]; exact hL'
    have H := referenceUV_torusCoefficient_dilate (r := r) (q := 0) (f := f) L hL (t : ℤ) hL''
      v hv B hB (N + t) N (by push_cast; ring) 0 N Fin.elim0 α j
    rw [referenceUV_torusCoefficient_eq_of_ambient L hL v _ α (N + t) N 0 N
      (by push_cast; omega) (by push_cast; omega)] at H
    have hE : Measurable (fun y : (Fin f ⊕ Fin 0) → ℝ × ℝ => (2 : ℝ) ^ t • y) :=
      measurable_const_smul _
    have hc : Measurable (referenceUV_outputContraction (I := Fin f ⊕ Fin 0) (t : ℤ)) :=
      referenceUV_outputContraction_measurable _
    have hid : (fun y : (Fin f ⊕ Fin 0) → ℝ × ℝ => (2 : ℝ) ^ t • y) ∘
        referenceUV_outputContraction (t : ℤ) = id := by
      funext y
      simp only [referenceUV_outputContraction, Function.comp_apply, zpow_natCast, smul_smul,
        id_eq]
      rw [mul_inv_cancel₀ (by positivity), one_smul]
    rw [H, VectorMeasure.map_smul (M := ℂ) (R := ℂ), vmap_map' _ hc hE, hid,
      VectorMeasure.map_id, smul_smul]
    have hk := referenceUV_dilationFactor_mul_latticeFactor hr hf hfr t
    have hk' : (referenceUV_latticeFactor t f : ℂ) *
        (referenceUV_dilationFactor r 0 f (t : ℤ) : ℂ) = 1 := by
      rw [mul_comm]; exact_mod_cast hk
    rw [hk', one_smul]
    simp only [zero_sub, Nat.cast_ofNat]
    rfl
  · have h0 : 4 * r + 2 * 0 < f := by omega
    rw [referenceUV_torusCoefficient_eq_zero_of_lt h0 L hL, VectorMeasure.map_zero, smul_zero]
    exact referenceUV_torusCoefficient_eq_zero_of_lt h0 _ _ _ _ _ _ _ _ _

end TiltedIsing.Impl.RG

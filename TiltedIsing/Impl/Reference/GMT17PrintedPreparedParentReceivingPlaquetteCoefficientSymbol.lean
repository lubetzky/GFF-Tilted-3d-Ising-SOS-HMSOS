-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCoefficientReflection
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCoefficientSupport
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTest
import Mathlib.Tactic

/-! # The shell-one plaquette's diagonal symbol is its receiving stencil -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

/-- The signed sum of the raw, field-normalized one-pair addresses on
the actual shell-zero plaquette. -/
@[expose] noncomputable def printedPreparedPlaquetteRawQuadratic
    (D : InfraredShellData) (a z : ℝ) : JetKernel chartCellFermi :=
  JetKernel.finSum fun i : PrintedPreparedPlaquetteOnePair =>
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize (1 + (z : ℂ))

private theorem rawQuadratic_diagonal_zero_of_outside
    (D : InfraredShellData) (a z : ℝ) (w : Fin 2) (m : Fin 2 → JetMultiIndex) (x : Position)
    (h : ¬ (m = (fun _ => JetMultiIndex.zero) ∧
      (x = 0 ∨ x = (-1, -1) ∨ x = (0, -1) ∨ x = (-1, 0)))) :
    (printedPreparedPlaquetteRawQuadratic D a z).value 2
      (fun j => (jetQuadraticLabels w j, m j)) ![0,x] = 0 := by
  unfold printedPreparedPlaquetteRawQuadratic
  change (∑ i : PrintedPreparedPlaquetteOnePair, _) = 0
  exact Finset.sum_eq_zero fun i _ => by
    by_contra hi
    exact h (printedPreparedPlaquette_normalizedOnePair_diagonal_support D a z i w m x hi)

private theorem rawQuadratic_diagonal_reflect
    (D : InfraredShellData) (a z : ℝ) (w : Fin 2) (x : Position) :
    let K := printedPreparedPlaquetteRawQuadratic D a z
    K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,-x - (1,1)] =
      -K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,x] := by
  intro K
  let α := jetQuadraticWord w JetMultiIndex.zero
  let X : Fin 2 → Position := ![0,x]
  have hcolors : ∀ b : Fin 2,
      ((jetQuadraticWord b JetMultiIndex.zero 0).1.val % 2 = 0) ∧
      ((jetQuadraticWord b JetMultiIndex.zero 1).1.val % 2 = 1) := by decide
  have h₀ : (α 0).1.val % 2 = 0 := (hcolors w).1
  have h₁ : (α 1).1.val % 2 = 1 := (hcolors w).2
  have hX : (fun j => printedPreparedPlaquetteReflectSite (α j).1 (X j)) = ![0,-x - (1,1)] := by
    funext j
    fin_cases j
    · change -X 0 - ((↑((α 0).1.val % 2) : ℤ), (↑((α 0).1.val % 2) : ℤ)) = (0 : Position)
      simp [X, h₀]
    · change -X 1 - ((↑((α 1).1.val % 2) : ℤ), (↑((α 1).1.val % 2) : ℤ)) = -x - (1,1)
      simp [X, h₁]
  have H := printedPreparedPlaquette_sum_onePair_value_reflect D a z α X
  rw [hX] at H
  exact H

private theorem diagonal_sineRow_of_support (F : Position → ℂ)
    (hs : ∀ x, ¬ (x = 0 ∨ x = (-1, -1) ∨ x = (0, -1) ∨ x = (-1, 0)) → F x = 0)
    (hr : ∀ x, F (-x - (1,1)) = -F x) :
    F = preparedParentPrintedSineRow (-2 * Complex.I * F 0) (-2 * Complex.I * F (0,-1)) := by
  have ha : F (-1,-1) = -F 0 := hr 0
  have hb : F (-1,0) = -F (0,-1) := by
    simpa only [show -((0, -1) : Position) - (1,1) = (-1,0) by decide] using hr (0,-1)
  funext x
  by_cases h : x = 0 ∨ x = (-1, -1) ∨ x = (0, -1) ∨ x = (-1, 0)
  swap
  · push Not at h
    rcases h with ⟨h₀, h₁, h₂, h₃⟩
    rw [hs x (by simp [h₀, h₁, h₂, h₃])]
    simp [preparedParentPrintedSineRow, h₀, h₁, h₂, h₃]
  rcases h with rfl | rfl | rfl | rfl
  all_goals
    simp only [ha, hb, preparedParentPrintedSineRow]
    norm_num [show (0 : Position) ≠ (-1,-1) by decide,
      show (0 : Position) ≠ (0,-1) by decide, show (0 : Position) ≠ (-1,0) by decide]
    <;> ring_nf <;> simp [Complex.I_sq]

private theorem stencil_zero_mass_eq_sineRow (D : InfraredShellData) (u s : Fin 2 → ℂ) :
    let l (b c : Fin 2) := if c = 0 then (u b + s b) / 2 else (u b - s b) / 2
    preparedParentPrintedQuadraticStencil D 1 (fun _ => 0) l =
      preparedParentQuadraticRow (fun b => preparedParentPrintedSineRow (u b) (s b)) := by
  intro l
  unfold preparedParentPrintedQuadraticStencil
  apply congrArg preparedParentQuadraticRow
  funext b x
  have hu : l b 0 + l b 1 = u b := by simp [l]; ring
  have hs : l b 0 - l b 1 = s b := by simp [l]; ring
  simp only [mul_zero, sub_zero, zero_mul, zero_add]
  rw [hu, hs]

private theorem rawQuadratic_value_diagonal
    (D : InfraredShellData) (a z : ℝ) (b : Fin 2) (m : Fin 2 → JetMultiIndex) (x : Position) :
    let K := printedPreparedPlaquetteRawQuadratic D a z
    let F (x : Position) := K.value 2 (jetQuadraticWord b JetMultiIndex.zero) ![0,x]
    K.value 2 (fun j => (jetQuadraticLabels b j, m j)) ![0,x] =
      if m = fun _ => JetMultiIndex.zero then
        preparedParentPrintedSineRow (-2 * Complex.I * F 0) (-2 * Complex.I * F (0,-1)) x
      else 0 := by
  intro K F
  split_ifs with hm
  · have hw : (fun j => (jetQuadraticLabels b j, (JetMultiIndex.zero : JetMultiIndex))) =
        jetQuadraticWord b JetMultiIndex.zero := by funext j; fin_cases j <;> rfl
    have hz (y : Position)
        (hy : ¬ (y = 0 ∨ y = (-1,-1) ∨ y = (0,-1) ∨ y = (-1,0))) : F y = 0 := by
      have H := rawQuadratic_diagonal_zero_of_outside D a z b (fun _ => JetMultiIndex.zero)
        y (fun H => hy H.2)
      change K.value 2 (jetQuadraticWord b JetMultiIndex.zero) ![0,y] = 0
      rw [← hw]
      exact H
    have hr (y : Position) : F (-y - (1,1)) = -F y :=
      rawQuadratic_diagonal_reflect D a z b y
    have hF := diagonal_sineRow_of_support F hz hr
    rw [hm, hw]
    exact congrFun hF x
  · exact rawQuadratic_diagonal_zero_of_outside D a z b m x (fun h => hm h.1)

private theorem rawQuadratic_symbol_diagonal_sineRow
    (D : InfraredShellData) (a z : ℝ) (b : Fin 2) (p : Fin 2 → Momentum) :
    let K := printedPreparedPlaquetteRawQuadratic D a z
    let F (w : Fin 2) (x : Position) := K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,x]
    let J := preparedParentQuadraticRow fun w =>
      preparedParentPrintedSineRow (-2 * Complex.I * F w 0) (-2 * Complex.I * F w (0,-1))
    K.symbol 1 (jetQuadraticLabels b) p = J.symbol 1 (jetQuadraticLabels b) p := by
  intro K F J
  unfold JetKernel.symbol
  refine Finset.sum_congr rfl fun m _ => congrArg (· * jetWordMultiplier _ m p) ?_
  apply tsum_congr
  intro x
  have hx : x.val = ![0,x.val 1] := by
    funext j
    fin_cases j
    · exact x.property
    · rfl
  apply congrArg (· * _)
  have H := rawQuadratic_value_diagonal D a z b m (x.val 1)
  change K.value 2 (fun j => (jetQuadraticLabels b j, m j)) x.val = _
  dsimp only [J]
  rw [preparedParentQuadraticRow_value]
  have hpos : x.val 1 - x.val 0 = x.val 1 := by
    rw [x.property]
    exact sub_zero _
  rw [hpos]
  conv_lhs => rw [hx]
  exact H

private theorem readout_quadratic_congr
    (K J : JetKernel chartCellFermi) (t : ℝ)
    (h : ∀ (b : Fin 2) (q : Fin 2 → Momentum),
      K.symbol 1 (jetQuadraticLabels b) q = J.symbol 1 (jetQuadraticLabels b) q) :
    (K.localReadout t).nu = (J.localReadout t).nu ∧
      (K.localReadout t).slope = (J.localReadout t).slope := by
  constructor
  · funext b
    change K.symbol 1 (jetQuadraticLabels b) 0 / (t : ℂ) =
      J.symbol 1 (jetQuadraticLabels b) 0 / (t : ℂ)
    rw [h]
  · funext b c
    change deriv (fun x : ℝ => K.symbol 1 (jetQuadraticLabels b)
      (fun _ => x • jetMomentumBasis c)) 0 =
      deriv (fun x : ℝ => J.symbol 1 (jetQuadraticLabels b)
        (fun _ => x • jetMomentumBasis c)) 0
    simp_rw [h]

/-- The raw signed plaquette on the diagonal equals the printed
receiver's local stencil with the raw kernel's own value and both first
derivatives. Both pairs of opposite physical edges are already paired
in the signed coefficient before the slope is read. -/
theorem printedPreparedPlaquette_rawQuadratic_symbol_eq_stencil
    (D : InfraredShellData) (a z : ℝ) (w : Fin 2) (q : Momentum) :
    let K := printedPreparedPlaquetteRawQuadratic D a z
    let t := infraredScale D 1
    let v := K.localReadout t
    K.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      (preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope).symbol 1
        (jetQuadraticLabels w) (fun _ => q) := by
  intro K t v
  let F (b : Fin 2) (x : Position) := K.value 2 (jetQuadraticWord b JetMultiIndex.zero) ![0,x]
  let u (b : Fin 2) := -2 * Complex.I * F b 0
  let s (b : Fin 2) := -2 * Complex.I * F b (0,-1)
  let l (b c : Fin 2) := if c = 0 then (u b + s b) / 2 else (u b - s b) / 2
  let J := preparedParentPrintedQuadraticStencil D 1 (fun _ => 0) l
  have hrow : J = preparedParentQuadraticRow
      (fun b => preparedParentPrintedSineRow (u b) (s b)) := stencil_zero_mass_eq_sineRow D u s
  have hsym (b : Fin 2) (p : Fin 2 → Momentum) :
      K.symbol 1 (jetQuadraticLabels b) p = J.symbol 1 (jetQuadraticLabels b) p := by
    rw [hrow]
    exact rawQuadratic_symbol_diagonal_sineRow D a z b p
  have hJ : J.localReadout t = ⟨0, l, 0⟩ := by
    simpa only [Pi.zero_apply, mul_zero] using preparedParentPrintedQuadraticStencil_localReadout D 1 0 l
  obtain ⟨hn, hs⟩ := readout_quadratic_congr K J t hsym
  rw [hJ] at hn hs
  change v.nu = 0 at hn
  change v.slope = l at hs
  rw [hn, hs]
  simpa only [Pi.zero_apply, mul_zero] using hsym w (fun _ => q)

end TiltedIsing.Impl.Reference.GMT17Printed

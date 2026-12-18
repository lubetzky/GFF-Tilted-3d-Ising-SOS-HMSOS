-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import Mathlib.Tactic

/-! # Joint signed ordinary and kinetic coefficient indices at shell zero -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Positive even ordinary words keep their bare-coupling order and
their ordered colours. The two kinetic words are separate terms of
degree two. -/
abbrev NativeCenteredZeroIndex :=
  (Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)) ⊕ ℤˣ

/-- Exterior degree of one term of the signed incoming series. -/
@[expose] def nativeCenteredZeroDegree : NativeCenteredZeroIndex → ℕ
  | .inl v => v.1.val
  | .inr _ => 2

/-- Ordered colours on the original native retained carrier. -/
@[expose] def nativeCenteredZeroColors (i : NativeCenteredZeroIndex) :
    Fin (nativeCenteredZeroDegree i) → Bool × Bool :=
  match i with
  | .inl v => v.2.2
  | .inr w => fun (l : Fin 2) => (decide (w = 1), l = 0)

/-- Apply the incoming field division to each signed word. The kinetic
terms carry the subtraction sign and occur only once. -/
@[expose] noncomputable def nativeCenteredZeroMeasure (z γ : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (i : NativeCenteredZeroIndex) :
    VectorMeasure ((Fin (nativeCenteredZeroDegree i) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  match i with
  | .inl v => ((1+z)⁻¹ ^ (v.1.val/2) * γ^(v.2.1+1)) • U v.1.val v.1.property.1 v.2.2 (v.2.1+1)
  | .inr w => (-(1+z)⁻¹) • K w

private theorem centeredVariation_smul {X : Type*} [MeasurableSpace X]
    (a : ℂ) (μ : VectorMeasure X ℂ) :
    (a • μ).variation Set.univ = ‖a‖ₑ * μ.variation Set.univ := by
  rw [VectorMeasure.variation_smul]
  rfl

/-- The variation of the flattened series is bounded by the ordinary
and kinetic masses with exactly the original degree weights. -/
theorem nativeCenteredZeroMeasure_mass_le (z γ : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ρ : ℝ) :
    let V := nativeCenteredZeroMeasure z γ U K
    let M (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
        ∑ β, (U f hf β (r+1)).variation Set.univ
      else 0
    (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation Set.univ) ≤
      (∑' f : ℕ, ENNReal.ofReal (ρ^f) * M f) +
        ENNReal.ofReal (ρ^2) * (‖(1+z)⁻¹‖ₑ * ∑ w, (K w).variation Set.univ) := by
  classical
  intro V M
  let A (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
    (V l).variation Set.univ
  rw [show (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
    (V l).variation Set.univ) = ∑' l, A l from rfl, ENNReal.summable.tsum_sum ENNReal.summable]
  apply add_le_add
  · rw [ENNReal.tsum_sigma']
    let F := {f : ℕ // 2 ≤ f ∧ Even f}
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
      (f := (Subtype.val : F → ℕ)) Subtype.val_injective
      (fun f : ℕ => ENNReal.ofReal (ρ^f) * M f))
    apply ENNReal.tsum_le_tsum
    intro f
    rw [ENNReal.tsum_prod']
    have hw (r : ℕ) (β : Fin f.val → Bool × Bool) :
        A (.inl ⟨f,(r,β)⟩) = ENNReal.ofReal (ρ^f.val) *
          (‖(1+z)⁻¹ ^ (f.val/2) * γ^(r+1)‖ₑ * (U f.val f.property.1 β (r+1)).variation Set.univ) := by
      change ENNReal.ofReal (ρ^f.val) *
        (((1+z)⁻¹ ^ (f.val/2) * γ^(r+1)) • U f.val f.property.1 β (r+1)).variation Set.univ = _
      rw [centeredVariation_smul]
    simp_rw [hw, tsum_fintype, ← Finset.mul_sum, ENNReal.tsum_mul_left]
    simp only [M, dite_eq_left f.property.1, le_refl]
  · have hw (w : ℤˣ) : A (.inr w) = ENNReal.ofReal (ρ^2) *
        (‖(1+z)⁻¹‖ₑ * (K w).variation Set.univ) := by
      change ENNReal.ofReal (ρ^2) * ((-(1+z)⁻¹) • K w).variation Set.univ = _
      rw [centeredVariation_smul, enorm_neg]
    rw [tsum_fintype]
    simp_rw [hw, ← Finset.mul_sum]
    exact le_rfl

private theorem centeredZero_tsum_eq_of_degree
    (C : NativeCenteredZeroIndex → ℂ) (hC : Summable C)
    (f : {d : ℕ // 2 ≤ d ∧ Even d})
    (hoff : ∀ l : NativeCenteredZeroIndex, nativeCenteredZeroDegree l ≠ f.val → C l = 0) :
    (∑' l, C l) = (∑' r : ℕ, ∑ β, C (.inl ⟨f,(r,β)⟩)) + ∑ w : ℤˣ, C (.inr w) := by
  let F := {d : ℕ // 2 ≤ d ∧ Even d}
  let O := Σ d : F, ℕ × (Fin d.val → Bool × Bool)
  let X (l : O) := C (.inl l)
  let Y (w : ℤˣ) := C (.inr w)
  have hX : Summable X := hC.comp_injective Sum.inl_injective
  have hY : Summable Y := (hasSum_fintype _).summable
  have hsplit : (∑' l, C l) = (∑' l, X l) + (∑' w, Y w) := hX.tsum_sum hY
  rw [hsplit, tsum_fintype (f := Y)]
  congr 1
  rw [hX.tsum_sigma]
  rw [tsum_eq_single f]
  · have h := hX.sigma_factor f
    rw [h.tsum_prod' (fun r => (hasSum_fintype _).summable)]
    simp only [tsum_fintype, X]
  · intro u hu
    have hz (p : ℕ × (Fin u.val → Bool × Bool)) : X ⟨u,p⟩ = 0 :=
      hoff (.inl ⟨u,p⟩) (fun H => hu (Subtype.ext H))
    simp only [hz, tsum_zero]

/-- The input series over individual ordered words has absolute
coordinate sums. Each positive even coordinate has the signed sum
of the original shell-zero coupling orders. -/
theorem nativeCenteredZeroMeasure_hasSum_of_orders
    (c L T : ℝ) [Fact (0 < T)] (a z γ : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ f hf β r, IsFiniteMeasure (U f hf β (r+1)).variation]
    (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ w, IsFiniteMeasure (K w).variation]
    (J : Alg (irDim c L)) :
    let V := nativeCenteredZeroMeasure z γ U K
    (∑' l, (V l).variation Set.univ) < ⊤ →
    (∀ u : Finset (Fin (4*irDim c L)), (2 ≤ u.card ∧ Even u.card) →
      HasSum (fun r => (basis _).coord u (nativeCenteredZeroPairedOrder c L T a z γ U K r))
        ((basis _).coord u J)) →
    (∀ u : Finset (Fin (4*irDim c L)), ¬ (2 ≤ u.card ∧ Even u.card) → (basis _).coord u J = 0) →
    let Y (l : NativeCenteredZeroIndex) :=
      nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (V l)
    (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
      (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) := by
  classical
  intro V hmass hJ hzero Y
  let F := {f : ℕ // 2 ≤ f ∧ Even f}
  haveI hV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation := by
    refine ⟨lt_of_le_of_lt ?_ hmass⟩
    exact ENNReal.le_tsum (f := fun l => (V l).variation Set.univ) l
  have hs (u : Finset (Fin (4*irDim c L))) :
      Summable (fun l => ‖(basis _).coord u (Y l)‖) := by
    obtain ⟨B, hB, H⟩ := nativeCenteredPairedWord_coord_le_variation c L T a u
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum fun l => H (nativeCenteredZeroColors l) (V l)).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hB hmass
  refine ⟨hs, fun u => ?_⟩
  let b := basis (irDim c L)
  let C (l : NativeCenteredZeroIndex) := b.coord u (Y l)
  have hOff (l : NativeCenteredZeroIndex) (hl : nativeCenteredZeroDegree l ≠ u.card) :
      C l = 0 := by
    simpa only [dite_eq_right hl] using
      nativeCenteredPairedWord_coord c L T a (nativeCenteredZeroColors l) (V l) u
  by_cases hu : 2 ≤ u.card ∧ Even u.card
  · let f : F := ⟨u.card, hu⟩
    let ordinary (r : ℕ) := ((1+z)⁻¹ ^ (u.card/2) * γ^(r+1)) * ∑ β,
      b.coord u (nativeCenteredPairedWord c L T a β (U u.card hu.1 β (r+1)))
    let kinetic := ∑ w : ℤˣ, C (.inr w)
    have hterm (r : ℕ) :
        b.coord u (nativeCenteredZeroPairedOrder c L T a z γ U K r) =
          ordinary r + if r = 0 then kinetic else 0 := by
      have hlarge : u.card < 4*irDim c L+1 :=
        Nat.lt_succ_of_le (by simpa using Finset.card_le_univ u)
      unfold nativeCenteredZeroPairedOrder
      rw [map_sub, map_sum]
      have hs (d : ℕ) (hd : d ≠ u.card) :
          b.coord u (if hf : 2 ≤ d then ((1+z)⁻¹ ^ (d/2) * γ^(r+1)) •
            ∑ β, nativeCenteredPairedWord c L T a β (U d hf β (r+1)) else 0) = 0 := by
        split_ifs with h
        · have ho (β : Fin d → Bool × Bool) :
              b.coord u (nativeCenteredPairedWord c L T a β (U d h β (r+1))) = 0 := by
              simpa only [dite_eq_right hd] using
                nativeCenteredPairedWord_coord c L T a β (U d h β (r+1)) u
          simp only [map_smul, map_sum, ho, Finset.sum_const_zero, smul_zero]
        · exact map_zero _
      rw [Finset.sum_eq_single u.card (fun d _ hd => hs d hd)
        (fun h => (h (Finset.mem_range.mpr hlarge)).elim)]
      have hk (w : ℤˣ) : C (.inr w) =
          (-(1+z)⁻¹) * b.coord u (nativeCenteredPairedWord c L T a
            (fun l => (decide (w = 1), l = 0)) (K w)) := by
        let β : Fin 2 → Bool × Bool := fun l => (decide (w = 1), l = 0)
        change b.coord u (nativeCenteredPairedWord c L T a β (-(1+z)⁻¹ • K w)) =
          (-(1+z)⁻¹) * b.coord u (nativeCenteredPairedWord c L T a β (K w))
        rw [nativeCenteredPairedWord_smul c L T a β (K w), map_smul, smul_eq_mul]
      by_cases hr : r = 0
      · simp only [dite_eq_left hu.1, hr, ite_true, map_smul, map_sum, smul_eq_mul, ordinary, kinetic, hk,
          neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, sub_eq_add_neg]
      · simp only [dite_eq_left hu.1, hr, ite_false, map_zero, sub_zero, add_zero,
          map_smul,map_sum,smul_eq_mul,ordinary]
    have hOrd (r : ℕ) : ordinary r = ∑ β, C (.inl ⟨f,(r,β)⟩) := by
      simp only [ordinary,C,Y,V,f,nativeCenteredZeroColors,nativeCenteredZeroMeasure,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      let a₀ := (1+z)⁻¹ ^ (u.card/2) * γ^(r+1)
      let U₀ := U u.card hu.1 β (r+1)
      change a₀ * b.coord u (nativeCenteredPairedWord c L T a β U₀) =
        b.coord u (nativeCenteredPairedWord c L T a β (a₀ • U₀))
      rw [nativeCenteredPairedWord_smul c L T a β U₀ a₀, map_smul, smul_eq_mul]
    have hsum : Summable C := (hs u).of_norm
    have htsum := centeredZero_tsum_eq_of_degree C hsum f hOff
    simp_rw [← hOrd] at htsum
    have hOrdSum : HasSum ordinary (b.coord u J - kinetic) := by
      have h := (hJ u hu).sub (hasSum_ite_eq (0 : ℕ) kinetic)
      apply h.congr_fun
      intro r
      rw [hterm, add_sub_cancel_right]
    have ht : (∑' l, C l) = b.coord u J :=
      htsum.trans (by rw [hOrdSum.tsum_eq, sub_add_cancel])
    exact ht ▸ hsum.hasSum
  · have hz (l : NativeCenteredZeroIndex) : C l = 0 := by
      apply hOff l
      intro h
      apply hu
      rw [← h]
      cases l with
      | inl v => exact v.1.property
      | inr w => exact ⟨le_rfl, by change Even 2; decide⟩
    change HasSum C (b.coord u J)
    rw [show C = 0 from funext hz, hzero u hu]
    exact hasSum_zero

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryBranchSplit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedCut
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import TiltedIsing.Impl.Reference.PositionTorusDiracTrim

/-! # Charging uncontracted ordinary cuts to the irrelevant incoming mass -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Each incoming word has at most one uncontracted cut. The relevant
atomic words contribute zero to its Taylor branches, so the sharp
carry allowance only multiplies the irrelevant mass on the incoming table. -/
theorem selectedFiniteWindowGroupedOrdinaryCarry_le_irrelevant_of_atomicContacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2*L
      let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
      let dirs (v : SelectedScalarInputWord) := selectedPlaneDirections ∘ v.2
      let alloc : Fin 0 → Fin 1 := Fin.elim0
      let V (v : SelectedScalarInputWord) := U v.1.val (finiteWindowAllocationDegree alloc 0) v.2
        (fun l => Fin.elim0 ((finiteWindowAllocationSlots alloc).symm ⟨0,l⟩))
      let irr (v : SelectedScalarInputWord) := 3 ≤ v.1.val/2 + ordinaryJetOrder (dirs v)
      κ ≥ 0 → κ ≤ κ₀ → ρ ≥ 0 → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      1 < R*T → ‖(1+zAt w g (j+1))⁻¹‖ ≤ 201/200 →
      (∀ v, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(V v).variation) < ⊤) →
      (∀ v, ¬ irr v → ∃ c, V v = VectorMeasure.dirac 0 c) →
      (∑' p : FiniteWindowGroupedCutIndex 0, if (finiteWindowGroupedCut p.1 p.2).pairs = 0 then
        finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U p else 0) ≤
        (51/100 : ℝ≥0∞) * ∑' v, nativeJetMass T κ ρ R R (dirs v) (if irr v then V v else 0) := by
  classical
  obtain ⟨κ₀,hκ₀,H⟩ := selectedFiniteWindowUncontractedCut_trimMass_le P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j L hL N κ ρ U D w R T ht hrt dirs alloc V irr hκ hκ' hρ hz hSide hRT hζ hV hAtom
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  have hR : 0 < R := by dsimp only [R]; positivity
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) ht.out⟩
  let G := nativePositionTrimGeometryT T R hR
  let C := {p : FiniteWindowGroupedCutIndex 0 | (finiteWindowGroupedCut p.1 p.2).pairs = 0}
  let select (p : C) : SelectedScalarInputWord := p.val.1 0
  have hInj : Function.Injective select := by
    rintro ⟨⟨p,S⟩,hp⟩ ⟨⟨q,Z⟩,hq⟩ he
    have h : p = q := funext fun k => by rw [Fin.eq_zero k]; exact he
    subst q
    have hSZ : S = Z := by
      apply Subtype.ext
      funext k
      exact ((finiteWindowGroupedCut p S).slots_eq_univ_of_pairs_eq_zero hp k).trans
        ((finiteWindowGroupedCut p Z).slots_eq_univ_of_pairs_eq_zero hq k).symm
    subst Z
    rfl
  let cap (v : SelectedScalarInputWord) :=
    nativeJetMass T κ ρ R R (dirs v) (if irr v then V v else 0)
  have hRow (p : C) : finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U p.val ≤
      (51/100 : ℝ≥0∞) * cap (select p) := by
    let K := finiteWindowGroupedCut p.val.1 p.val.2
    have hK : K.pairs = 0 := p.property
    let d := K.directions (fun k => dirs (p.val.1 k))
    let trim := nativePositionTrimOfPositiveAtMostTwo d K.degree_even K.degree_pos (Nat.zero_le 2)
    let src (k : Fin 1) := finiteWindowAllocationDegree alloc k
    let keep := finiteWindowAllocationSlots alloc
    let X (k : Fin 1) := U (p.val.1 k).1.val (src k) (p.val.1 k).2
      (fun l => Fin.elim0 (keep.symm ⟨k,l⟩))
    have hsrc : src 0 = 0 := Fintype.card_of_isEmpty
    let ν := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.val.1 p.val.2
    have hFin0 (v : SelectedScalarInputWord) : IsFiniteMeasure (V v).variation := by
      let : Nonempty (Slots v.1.val (src 0)) := ⟨.inl ⟨0,v.1.property.2⟩⟩
      constructor
      rw [← lintegral_one]
      refine (lintegral_mono (g := fun y : Pos v.1.val (src 0) =>
        referenceUV_torusSteinerWeight (R*T) κ (R • y)) ?_).trans_lt (hV v)
      exact fun y => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ _
    let (k : Fin 1) : IsFiniteMeasure (X k).variation := by
      rw [Fin.eq_zero k]
      exact hFin0 (select p)
    have hν : ν = K.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
        0 (fun k => dirs (p.val.1 k)) keep X (fun _ => 1) 1 := by
      simp only [ν, finiteWindowGroupedCutMeasure, Nat.cast_zero, zero_add, inv_one,
        K, D, w, alloc, dirs, src, keep, X]
    by_cases hv : irr (select p)
    · have h := H i g j L hL N κ ρ hκ hκ' hz hSide hρ hRT hζ (m := 0)
        (Nat.zero_le 2) K hK (fun k => dirs (p.val.1 k))
        (fun k l => selectedPlaneDirections_length_le_two ((p.val.1 k).2 l))
        (fun k => (p.val.1 k).1.property.2) hsrc keep X (hV (select p)) (hAtom (select p))
      change (∑' b : trim.Branch, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b)
        ((1+zAt w g (j+1))⁻¹ ^ (K.degree/2) • trim.measure G ν b)) ≤ _
      rw [hν]
      simpa only [cap, ite_eq_left hv] using h
    · obtain ⟨c,hc⟩ := hAtom (select p) hv
      have hDirac := K.coefficient_torus_oneVertex_dirac hK D (zAt w g j) j L
        (fun k => dirs (p.val.1 k)) keep X c hc
      have hd : ordinaryJetOrder d = ordinaryJetOrder (dirs (select p)) := by
        let : IsEmpty (Fin K.pairs) := Fin.isEmpty_iff.mpr hK
        have hh := K.pick.sum_comp (fun k : Σ k : Fin 1, Fin (p.val.1 k).1.val =>
          (dirs (p.val.1 k.1) k.2).length)
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
          Fintype.sum_sigma, Fin.sum_univ_one] at hh
        exact hh
      have hf : K.degree = (select p).1.val := by
        rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK,
          Finset.card_univ, Fintype.card_fin]
      have hRelevant : ¬ 3 ≤ K.degree/2 + (ordinaryJetOrder d + 0) := by
        simpa only [hf, hd, add_zero] using hv
      have hZero (b : trim.Branch) : trim.measure G ν b = 0 := by
        rw [hν, hDirac]
        exact nativePositionTorusTrim_measure_dirac_eq_zero trim hRelevant T R hR hRT _ b
      change (∑' b : trim.Branch, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b)
        ((1+zAt w g (j+1))⁻¹ ^ (K.degree/2) • trim.measure G ν b)) ≤ _
      simp only [hZero, smul_zero, nativeJetMass, VectorMeasure.variation_zero, lintegral_zero_measure,
        mul_zero, tsum_zero, zero_le]
  calc
    _ = ∑' p : C, finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U p.val := by
      rw [tsum_subtype]
      exact tsum_congr fun p => by
        by_cases h : (finiteWindowGroupedCut p.1 p.2).pairs = 0
        · rw [if_pos h, Set.indicator_of_mem (show p ∈ C from h)]
        · rw [if_neg h, Set.indicator_of_notMem (show p ∉ C from h)]
    _ ≤ ∑' p : C, (51/100 : ℝ≥0∞) * cap (select p) := ENNReal.tsum_le_tsum hRow
    _ ≤ (51/100 : ℝ≥0∞) * ∑' v, cap v := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hInj cap)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTestedIncrementLimit
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIdentity
import Mathlib.Tactic

/-! # Common incoming blocks for a tested planar shell increment -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- The exact shell increment can be grouped by the common incoming
block families before taking any limits. The empty band and the
single shell use the same lower cutoff for every incoming coefficient. -/
theorem referencePlanar_torusShellIncrement_eq_blockDifferences
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (hM : h + (N : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    let block (l : ℤ) (s : ℕ) (S : A) :=
      referenceUV_torusShellBlockContraction L hL M l s N v S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α
    referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+N) j -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h N j =
        ∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          (block (h-1) 1 S - block h 0 S) := by
  classical
  intro A block
  have hstep : h - 1 + ((1 : ℕ) : ℤ) + (N : ℤ) ≤ M := by omega
  have hcarry := referenceUV_torusCoefficient_eq_pinnedShellContraction (r := r) L hL M h 0 N
    (by simpa using hM) v hv χ u j α
  simp only [zero_add] at hcarry
  rw [referenceUV_torusCoefficient_eq_pinnedShellContraction (r := r) L hL M (h-1) 1 N hstep v hv χ u j α,
    hcarry]
  simp only [referenceUV_torusConnectedShellContraction, ← smul_sub, ← map_sub,
    ← Finset.sum_sub_distrib, map_sum, Finset.smul_sum]
  rfl

/-- Pairing the common-block representation on any fixed signed output
chart converges to the actual planar fixed-cutoff shell increment. -/
theorem referencePlanar_widthShellBlockDifferences_wrappedPair_tendsto
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (N : ℕ) (hM : h + (N : ℤ) ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    let T (k : ℕ) :=
      let R := referencePlanar_side k / w
      let hR := div_pos (referencePlanar_side_pos k) hw
      let L := w * R
      let hL := mul_pos hw hR
      letI : Fact (0 < L) := ⟨hL⟩
      let v := referencePlanar_widthTorusPotential R w hR hw
      let block (l : ℤ) (s : ℕ) (S : A) :=
        referenceUV_torusShellBlockContraction L hL M l s N v S.val
          (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α
      ∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          (block (h-1) 1 S - block h 0 S)
    let P := referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+N) j -
      referencePlanar_widthCoefficient (r := r) w χ α h N j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun k => ∫ᵛ x, F x ∂[mul; referenceUV_wrappedCoefficientReanchor L₀ j (T k)])
      atTop (𝓝 (∫ᵛ x, F x ∂[mul; referenceUV_wrappedCoefficientReanchor L₀ j P])) := by
  intro A T P mul
  have hlim := referencePlanar_widthShellIncrement_wrappedPair_tendsto (r := r) w hw M h N hM
    χ u α j L₀ F hF B hB
  dsimp only at hlim
  refine hlim.congr' ?_
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
  let R := referencePlanar_side k / w
  have hR : 0 < R := div_pos (referencePlanar_side_pos k) hw
  let L := w * R
  have hL : 0 < L := mul_pos hw hR
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  let v := referencePlanar_widthTorusPotential R w hR hw
  have hv : Continuous v := (hpot R hR ((one_le_div hw).2 hk)).continuous
  have he := referenceUV_torusCoefficient_shellIncrement_eq (r := r) L hL M h N hM v hv χ u α j
  have hb := referencePlanar_torusShellIncrement_eq_blockDifferences (r := r) L hL M h N hM v hv χ u α j
  rw [← he, hb]

open Grassmann in
open scoped Classical in
/-- At each occupied block family the same placements occur in the
single shell and the carry. Only balanced placements with a contracted
pair survive the subtraction. The polarization multiplier is unchanged. -/
theorem referencePlanar_torusBlockDifference_eq_activePlacements
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (N : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
      layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    referenceUV_torusShellBlockContraction L hL M (h-1) 1 N v S layout χ u α -
      referenceUV_torusShellBlockContraction L hL M h 0 N v S layout χ u α =
      if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
        weight • ∑ β : ∀ i, Fin (F i) → Bool × Bool,
          ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
            if hκ : referenceUV_hasUniquePlacementLabels κ then
              let e := referenceUV_placedSlotEquiv κ hκ
              if (∀ a, α a = β (e a).1 (e a).2.val) ∧
                (¬ ∀ i j, (κ i j).isSome) ∧
                firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
                  firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
                let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
                let τ := referenceUV_coefficientProduct (fun i =>
                  referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M h N (j i))
                let D := fun (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) =>
                  (monomialBasis d).coord u (gaussianCovarianceJointCumulant
                    (-referenceUV_bandCovariance L hL (h-1) h M)
                    (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
                (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
                  (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
              else 0
            else 0
      else 0 := by
  classical
  intro b ι R Q F T χ' E weight
  have : Nonempty (Fin b) := ⟨ι.symm ⟨hS.choose, hS.choose_spec⟩⟩
  have hstep : h - 1 + ((1 : ℕ) : ℤ) = h := by omega
  unfold referenceUV_torusShellBlockContraction
  dsimp only
  simp only [hstep, Nat.cast_zero, add_zero]
  split_ifs with hocc
  swap
  · exact sub_self 0
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro β _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro κ _
  by_cases hκ : referenceUV_hasUniquePlacementLabels κ
  · simp only [dif_pos hκ]
    let e := referenceUV_placedSlotEquiv κ hκ
    by_cases hc : ∀ a, α a = β (e a).1 (e a).2.val
    · rw [if_pos hc, if_pos hc]
      let active : Prop := (∀ a, α a = β (e a).1 (e a).2.val) ∧
        (¬ ∀ i j, (κ i j).isSome) ∧
        firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
          firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
      change _ = if active then _ else 0
      let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
      let τ := referenceUV_coefficientProduct (fun i =>
        referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M h N (j i))
      let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T
      have hsub := referenceUV_torusPlacedPushforward_sub_emptyBand L hL M (h-1) h 1
        β κ E (fun i => (hocc i).2) u τ keep
      dsimp only at hsub
      rw [hstep] at hsub
      by_cases hall : ∀ i j, (κ i j).isSome
      · rw [if_pos hall] at hsub
        rw [if_neg (show ¬active from fun ha => ha.2.1 hall)]
        exact hsub
      · rw [if_neg hall] at hsub
        by_cases hbal : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
        · rw [if_pos (show active from ⟨hc, hall, hbal⟩)]
          exact hsub
        · have hd : (fun x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ =>
              (monomialBasis d).coord u (gaussianCovarianceJointCumulant
                (-referenceUV_bandCovariance L hL (h-1) h M)
                (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))) = 0 := by
            funext x
            have hz := referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced L hL M
              (h-1) 1 β κ E x hbal
            rw [hstep] at hz
            simp only [hz, map_zero, Pi.zero_apply]
          rw [if_neg (show ¬active from fun ha => hbal ha.2.2)]
          rw [hsub, hd, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]
    · simp [e, hc]
  · simp [hκ]

end TiltedIsing.Impl.RG

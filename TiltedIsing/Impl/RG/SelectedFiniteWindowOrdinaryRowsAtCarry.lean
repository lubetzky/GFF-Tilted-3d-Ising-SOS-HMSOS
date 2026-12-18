-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowCarryBranchPrice

/-! # The uncontracted ordinary carry at the evaluation period -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem ordinaryTrim_eq {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (x y : NativePositionTrim f 0 dirs) : x = y := by
  cases x <;> cases y <;> first | rfl | omega

/-- The uncontracted cut spends only the irrelevant cap of the actual
prepared table. Relevant atoms have zero Taylor remainder at the
evaluation period, with the ratios still taken from the fixed window. -/
theorem rowsAt_uncontractedBranches_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g L S : ℝ) (hL : 0 < L) (hS : 0 < S) (N j : ℕ) (κ ρ : ℝ)
      (B A : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T := packet7InitialRadius D/2*S
      let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hS
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
      let z := zAt w g j
      let ζ := 1+zAt w g (j+1)
      let U := finiteWindowOrdinaryAsPlaneWords v
      let I := FiniteWindowGroupedCutIndex 0
      let K (k : I) := finiteWindowGroupedCut k.1 k.2
      let trim (k : I) := (K k).trim (fun l => selectedPlaneDirections ∘ (k.1 l).2)
        (nativePositionSourceDegree_le 0)
      let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j S) U k
      0 ≤ κ → κ ≤ κ₀ → 0 < ρ → ‖z‖ ≤ 1/2 → 1 ≤ R*S → 1 < R*T → ‖ζ⁻¹‖ ≤ 201/200 →
      B+A < ⊤ → RowsAt w g κ ρ j S hS B A v →
      (∑' k : I, if (K k).pairs = 0 then
         ∑' l : (trim k).Branch, nativeJetMass T κ ρ (R/2) (R/2) ((trim k).directions l)
           (ζ⁻¹ ^ ((K k).degree / 2) • (trim k).measure (nativePositionTrimGeometryT T R hR) (ν k) l)
       else 0) ≤ (51/100 : ℝ≥0∞) * B := by
  classical
  obtain ⟨κ₀,hκ₀,H⟩ := selectedFiniteWindowUncontractedCut_branch_mass_le_of_preparedPrice P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g L S hL hS N j κ ρ B A v D w R hR T hT z ζ U I K trim ν
    hκ hκ₀' hρ hz hSide hSize hζ hBA hv
  have hRT : 0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius w.D/2*S) := mul_pos hR hT
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨hRT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let index (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  let dirs (y : SectorWord 0) := selectedPlaneDirections ∘ y.2.1
  let irr (y : SectorWord 0) := 3 ≤ y.1/2 + ordinaryJetOrder (dirs y)
  let inputMass (y : SectorWord 0) := nativeJetMass T κ ρ R R (dirs y) (v y)
  let cap (y : SectorWord 0) := nativeJetMass T κ ρ R R (dirs y) (if irr y then v y else 0)
  have hMass : (∑' y, inputMass y) ≤ B+A := by
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT, nativeJetFamilyMass, inputMass, dirs] using hv.1
  have hCap : (∑' y, cap y) ≤ B := by
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT, nativeJetFamilyMass, cap, dirs, irr] using hv.2.1
  let C := {k : I // (K k).pairs = 0}
  let pick (k : C) := index (k.val.1 0)
  have hPick : Function.Injective pick := by
    rintro ⟨⟨p,Q⟩,hp⟩ ⟨⟨q,V⟩,hq⟩ h
    have hIndex : Function.Injective index := by
      rintro ⟨⟨f,hf⟩,α⟩ ⟨⟨f',hf'⟩,β⟩ hh
      have hn : f = f' := congrArg Sigma.fst hh
      subst f'
      have hβ : α = β := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)
      subst β
      rfl
    have hpq : p 0 = q 0 := hIndex h
    have he : p = q := funext fun k => by rw [Fin.eq_zero k]; exact hpq
    subst q
    have hQV : Q = V := by
      apply Subtype.ext
      funext k
      exact ((finiteWindowGroupedCut p Q).slots_eq_univ_of_pairs_eq_zero hp k).trans
        ((finiteWindowGroupedCut p V).slots_eq_univ_of_pairs_eq_zero hq k).symm
    subst V
    rfl
  let mass (k : I) := ∑' l : (trim k).Branch, nativeJetMass T κ ρ (R/2) (R/2) ((trim k).directions l)
    (ζ⁻¹ ^ ((K k).degree / 2) • (trim k).measure (nativePositionTrimGeometryT T R hR) (ν k) l)
  have hRow (p : C) : mass p.val ≤ (51/100 : ℝ≥0∞) * cap (pick p) := by
    let Y (k : Fin 1) := v (index (p.val.1 k))
    have hFinite (k : Fin 1) : IsFiniteMeasure (Y k).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR (p.val.1 k).1.property.2
        (dirs (index (p.val.1 k))) (Y k)
        (((ENNReal.le_tsum (index (p.val.1 k))).trans hMass).trans_lt hBA)
    letI := hFinite
    have hV : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(Y 0).variation) < ⊤ := by
      have h := ((ENNReal.le_tsum (f := inputMass) (pick p)).trans hMass).trans_lt hBA
      unfold inputMass nativeJetMass at h
      exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hAtom (h : ¬ irr (pick p)) : ∃ c, Y 0 = VectorMeasure.dirac 0 c :=
      ⟨_, hv.2.2.2.1 (pick p) h⟩
    let d := (K p.val).directions (fun k => dirs (index (p.val.1 k)))
    have hDegree : (K p.val).degree = (pick p).1 := by
      rw [(K p.val).degree_eq, Fin.sum_univ_one, (K p.val).slots_eq_univ_of_pairs_eq_zero p.property,
        Finset.card_univ, Fintype.card_fin]
    have hOrder : ordinaryJetOrder d = ordinaryJetOrder (dirs (pick p)) := by
      letI : IsEmpty (Fin (K p.val).pairs) := Fin.isEmpty_iff.mpr p.property
      have hh := (K p.val).pick.sum_comp (fun k : Σ k : Fin 1, Fin (p.val.1 k).1.val =>
        (dirs (index (p.val.1 k.1)) k.2).length)
      simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fin.sum_univ_one,Finset.univ_eq_empty,
        Finset.sum_empty,zero_add] at hh
      exact hh
    have hCost := H i z ζ j S hS κ ρ hκ hκ₀' hz hSide hρ.le hSize hζ (m := 0) (Nat.zero_le 2)
      (K p.val) p.property (fun k => dirs (index (p.val.1 k)))
      (fun k l => selectedPlaneDirections_length_le_two ((p.val.1 k).2 l))
      (fun k => (p.val.1 k).1.property.2) rfl Fin.elim0 Y hV
      (fun h => hAtom (by simpa only [irr,add_zero] using h)) (inputMass (pick p)) le_rfl
    have hTrim : nativePositionTrimOfPositiveAtMostTwo d (K p.val).degree_even
        (K p.val).degree_pos (Nat.zero_le 2) = trim p.val := ordinaryTrim_eq _ _
    have hν : ν p.val = (K p.val).coefficient (selectedTorusGeometryAtRatio D z j S)
        0 (fun k => dirs (index (p.val.1 k))) (Fin.elim0 : Fin 0 → Σ _ : Fin 1, Fin 0)
        Y (fun _ => 1) 1 := by
      simp only [ν, finiteWindowGroupedOrdinaryCutAt, Nat.cast_zero, zero_add, inv_one,
        U, finiteWindowOrdinaryAsPlaneWords, K, dirs, index, Y]
    let cost (τ : NativePositionTrim (K p.val).degree 0 d) :=
      ∀ l : τ.Branch, nativeJetMass T κ ρ (R/2) (R/2) (τ.directions l)
        (ζ⁻¹ ^ ((K p.val).degree / 2) • τ.measure (nativePositionTrimGeometryT T R hR) (ν p.val) l)
          ≤ finiteWindowCarryBranchPrice τ (inputMass (pick p)) l
    have hCost' : cost (nativePositionTrimOfPositiveAtMostTwo d (K p.val).degree_even
        (K p.val).degree_pos (Nat.zero_le 2)) := by
      unfold cost
      rw [hν]
      exact hCost
    rw [hTrim] at hCost'
    have hPoint (l : (trim p.val).Branch) :
        nativeJetMass T κ ρ (R/2) (R/2) ((trim p.val).directions l)
          (ζ⁻¹ ^ ((K p.val).degree / 2) • (trim p.val).measure (nativePositionTrimGeometryT T R hR) (ν p.val) l)
        ≤ finiteWindowCarryBranchPrice (trim p.val) (cap (pick p)) l := by
      have he :
          (3 ≤ (K p.val).degree/2 + (ordinaryJetOrder d + 0)) ↔ irr (pick p) := by
        simp only [hDegree,hOrder,add_zero,irr]
      by_cases h : irr (pick p)
      · simpa only [cap, inputMass, if_pos h] using hCost' l
      · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
        simpa only [finiteWindowCarryBranchPrice, ite_eq_right (he.not.mpr h)] using hCost' l
    refine (ENNReal.tsum_le_tsum hPoint).trans ?_
    have hBound := finiteWindowCarryBranchPrice_tsum_le
      (fun _ : Unit => trim p.val) (fun _ => cap (pick p))
    rw [ENNReal.tsum_sigma', tsum_fintype (fun _ : Unit => cap (pick p)), Fintype.sum_unique,
      tsum_fintype (fun _ : Unit => ∑' l, finiteWindowCarryBranchPrice (trim p.val) (cap (pick p)) l),
      Fintype.sum_unique] at hBound
    exact hBound
  calc
    _ = ∑' k : C, mass k.val := by
      let A : Set I := {k | (K k).pairs = 0}
      calc
        _ = ∑' k, A.indicator mass k := by
          apply tsum_congr
          intro k
          change (if (K k).pairs = 0 then mass k else 0) = A.indicator mass k
          by_cases hk : (K k).pairs = 0
          · exact (ite_eq_left hk).trans (Set.indicator_of_mem (show k ∈ A from hk) mass).symm
          · exact (ite_eq_right hk).trans (Set.indicator_of_notMem (show k ∉ A from hk) mass).symm
        _ = _ := (tsum_subtype (s := A) (f := mass)).symm
    _ ≤ ∑' k : C, (51/100 : ℝ≥0∞) * cap (pick k) := ENNReal.tsum_le_tsum hRow
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl ((ENNReal.tsum_comp_le_tsum_of_injective hPick cap).trans hCap)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

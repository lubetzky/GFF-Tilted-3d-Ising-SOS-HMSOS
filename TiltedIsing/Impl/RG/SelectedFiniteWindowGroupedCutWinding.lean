-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRetainedPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowSignedSubsetWindingMass
import Mathlib.Tactic

/-! # Winding prices on the grouped ordinary cuts -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At each grouped ordinary cut the signed difference on a common
lifted input costs its retained-cut price times one winding factor. -/
theorem finiteWindowGroupedOrdinaryCut_winding_le_of_retainedPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B Γ C η c κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 1 ≤ R*L → 0 ≤ a →
      ∀ {r : ℕ} (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞)
        (p : FiniteWindowGroupedCutIndex r),
        (∀ k, M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k)) < ⊤) →
        (∀ k, (∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x)
          ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
            M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
        let K := finiteWindowGroupedCut p.1 p.2
        let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
        let νT := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L) U p
        let νP := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p
        nativeJetMass T κ a R R (K.directions dirs) (νT-νP) ≤
          ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))) *
            finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.1 p.2 := by
  obtain ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηCap, hc, hκ₀, H⟩ :=
    selectedWindowRetainedSubset_signedWinding_engineeringMass P ηmax hηmax
  refine ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηCap, hc, hκ₀, ?_⟩
  intro i z κ a j L hL D T R hκ hcap hz hrL ha r U M p hM hU K dirs νT νP
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let word (k : Fin (r+1)) := U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0
  let M' (k : Fin (r+1)) := M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))
  let W' (k : Fin (r+1)) :=
    ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂(word k).variation
  have hSlots (k : Fin (r+1)) : Nonempty (Fin (p.1 k).1.val ⊕ Fin 0) :=
    ⟨.inl ⟨0, (p.1 k).1.property.2⟩⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (word k).variation := by
    let := hSlots k
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le (κ+η)
      (by positivity) (R • x)).trans_lt ((hU k).trans_lt (hM k))
  have hDefect := H i z j hz L hrL κ hκ hcap K 0 dirs
    (fun k l => selectedPlaneDirections_length_le_two ((p.1 k).2 l))
    (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0) (fun _ => 1) ((r+1 : ℂ)⁻¹) a ha word
    (fun k => (hU k).trans_lt (hM k)) hSlots
  have hWeight :
      ENNReal.ofReal (a^K.degree*(Real.sqrt R)^K.degree*
          R^(ordinaryJetOrder (K.directions dirs)+0) / R^2) =
        ENNReal.ofReal (1/R^2) *
          ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/R^2)]
    congr 1
    simp only [mul_pow, Nat.add_zero]
    ring
  unfold nativeJetMass
  rw [hWeight, mul_assoc]
  refine (mul_le_mul' le_rfl hDefect).trans ?_
  unfold finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice
  simp only [pow_zero, one_pow, Finset.prod_const_one, mul_one]
  have hProd : (∏ k, W' k) ≤ ∏ k, M' k := Finset.prod_le_prod fun k _ => hU k
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' (mul_le_mul' hProd le_rfl) le_rfl))).trans_eq ?_
  dsimp only [M', R, K, dirs, finiteWindowRetainedCutFactor]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

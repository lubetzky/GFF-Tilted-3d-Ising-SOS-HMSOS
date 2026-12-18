-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRetainedPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass
public import TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant

/-! # The retained-cut prices in the cutoff-free native convention -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 PlaneContract

private theorem allocatedCut_zero_eq_ordinaryCut
    {r : ℕ} (p : FiniteWindowGroupedCutIndex r) (G : NativePositionShellGeometry)
    (U : SelectedPlaneWords) (alloc : Fin 0 → Fin (r+1)) :
    let K := finiteWindowGroupedCut p.1 p.2
    let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
    let keep := finiteWindowAllocationSlots alloc
    K.coefficient G 0 dirs keep
        (fun k => U (p.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.1 k).2
          (fun l => Fin.elim0 (keep.symm ⟨k,l⟩))) (fun _ => 1) ((r+1 : ℂ)⁻¹) =
      finiteWindowGroupedOrdinaryCutAt G U p := by
  intro K dirs keep
  let cut (m : Fin (r+1) → ℕ) :=
    K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ k, Fin (m k))
      (fun k => U (p.1 k).1.val (m k) (p.1 k).2 (fun _ => 0)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
  have hKeep : (keep : Fin 0 → Σ k, Fin (finiteWindowAllocationDegree alloc k)) = Fin.elim0 :=
    funext fun x => x.elim0
  have hColor (k : Fin (r+1)) :
      (fun l => (Fin.elim0 (keep.symm ⟨k,l⟩) : Fin 3)) = fun _ => 0 :=
    funext fun l => Fin.elim0 (keep.symm ⟨k,l⟩)
  have hZero (k : Fin (r+1)) : finiteWindowAllocationDegree alloc k = 0 := Fintype.card_eq_zero
  have hOrdColor : (fun _ : Fin 0 => (0 : Fin 3)) = Fin.elim0 := funext fun x => x.elim0
  calc
    _ = cut (finiteWindowAllocationDegree alloc) := by
      change K.coefficient G 0 dirs (↑keep) _ _ _ = _
      rw [hKeep]
      exact congrArg (fun V => K.coefficient G 0 dirs Fin.elim0 V (fun _ => 1) ((r+1 : ℂ)⁻¹))
        (funext fun k => congrArg (U (p.1 k).1.val _ (p.1 k).2) (hColor k))
    _ = cut (fun _ => 0) := congrArg cut (funext hZero)
    _ = _ := by
      unfold cut finiteWindowGroupedOrdinaryCutAt
      exact congrArg
        (fun V => K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ k, Fin 0)
          V (fun _ => 1) ((r+1 : ℂ)⁻¹))
        (funext fun k => congrArg (U (p.1 k).1.val 0 (p.1 k).2) hOrdColor)

/-- At the native ratio the same ordinary word price bounds the
cutoff-free retained cut and gives it finite total variation. -/
theorem finiteWindowGroupedNativeCut_mass_le_of_retainedPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ a : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let hT : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let hRT : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖nativeStepRatio D g j‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ a →
      ∀ {r : ℕ} (p : FiniteWindowGroupedCutIndex r) (U : SelectedPlaneWords)
        (M : PlaneInputIndex → ℝ≥0∞),
        (∀ q, M q < ⊤) →
        (letI : Fact (0 < R*T) := hRT
         ∀ q, torusReceivingWordMass T κ j U q ≤ M q) →
        letI : Fact (0 < T) := hT
        letI : Fact (0 < R*T) := hRT
        let K := finiteWindowGroupedCut p.1 p.2
        let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
        let ν := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryT D g j L) U p
        IsFiniteMeasure ν.variation ∧ nativeJetMass T κ a R R (K.directions dirs) ν ≤
          finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.1 p.2 := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i g κ a j L hL D T R hT hRT hκ hκcap hz hSize ha r p U M hM hU K dirs ν
  let : Fact (0 < T) := hT
  let : Fact (0 < R*T) := hRT
  let alloc : Fin 0 → Fin (r+1) := Fin.elim0
  let z := nativeStepRatio D g j
  let G := selectedTorusGeometryAtRatio D z j L
  let keep := finiteWindowAllocationSlots alloc
  let cut := K.coefficient G 0 dirs keep
        (fun k => U (p.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.1 k).2
          (fun l => Fin.elim0 (keep.symm ⟨k,l⟩))) (fun _ => 1) ((r+1 : ℂ)⁻¹)
  have hBound : IsFiniteMeasure cut.variation ∧ nativeJetMass T κ a R R (K.directions dirs) cut ≤ _ :=
    H i z κ a j L hL hκ hκcap hz hSize ha U M Fin.elim0 alloc p.1 p.2
      (fun _ => hM _) (fun _ => hU _)
  have hCut : cut = ν := by
    have h := allocatedCut_zero_eq_ordinaryCut p G U alloc
    have hG : G = nativePositionShellGeometryT D g j L := selectedTorusGeometryAtRatio_native D g j L
    exact h.trans (congrArg (fun geometry => finiteWindowGroupedOrdinaryCutAt geometry U p) hG)
  rw [hCut] at hBound
  exact hBound

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedContactWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactBudget

/-! # Signed ordinary contact prices through the joint stop -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- After the kinetic cancellation, the compensated plane contact price
is exactly the signed quartic price in receiving units. -/
theorem finiteWindowAuxiliaryPlaneContactBudget_eq_quartic_of_cancellation
    (w : Window) (g ρ : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    let R := ((2 : ℝ)^j)⁻¹
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let B (l : NativePositionLocalLabel 0) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U l p
    let A (l : NativePositionLocalLabel 0) := B l - finiteWindowKineticContacts z' 0 l
    let slope (χ : Bool) (a : Fin 2) := B (nativePositionKineticLabel χ a)
    (∀ p : Σ r, FiniteWindowGroupedCutIndex r,
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      PlaneFlavourNeutral w.D K.colors ∨
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) U p.2 = 0) →
    (∀ χ : Bool, A (.inl (nativePositionLocalPairColors χ, none)) = 0) →
    A (nativePositionKineticLabel true 1) = 0 →
    (∀ χ : Bool, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) →
    slope false 1 = -slope true 1 →
    (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2)
      (nativePositionLocalWordLabels.directions 0 l)) * ‖A l‖ₑ) =
      ENNReal.ofReal (ρ^4) * ‖B (.inr nativePositionLocalQuarticColors)‖ₑ := by
  intro R z z' B A slope hNeutral hBare hCanonical hRotate hReflect
  have hSlopes := finiteWindowAuxiliaryPlaneSlopes_eq_kinetic_of_symmetries w g j U
    (sub_eq_zero.mp hCanonical) hRotate hReflect
  have hZero (p : Bool × Fin 2) : A (nativePositionKineticLabel p.1 p.2) = 0 :=
    sub_eq_zero.mpr (hSlopes p.1 p.2)
  rw [finiteWindowAuxiliaryPlaneContactBudget_eq_quartic_add_slopes w g ρ j U hNeutral hBare]
  change ENNReal.ofReal (ρ^4) * ‖B (.inr nativePositionLocalQuarticColors) - 0‖ₑ +
    ENNReal.ofReal (ρ^2) * ∑ p : Bool × Fin 2, ‖A (nativePositionKineticLabel p.1 p.2)‖ₑ = _
  simp only [hZero, sub_zero, enorm_zero, Finset.sum_const_zero, mul_zero, add_zero]

/-- A signed discrepancy budget between pretrim series and a uniform plane
pretrim price give a cumulative contact error through the joint stop.
The Taylor wrap factors are summed before being charged to the price. -/
theorem finiteWindow_sum_contactWinding_le
    (w : Window) (H : ℕ) (hH : H ≤ jointStop w) {d S : ℝ} (hd : 0 < d) (hS : w.L ≤ S)
    (E D P : ℕ → ℝ≥0∞) (bD bP : ℝ≥0∞)
    (hD : (∑ j ∈ Finset.range H, D j) ≤ bD)
    (hP : ∀ j < H, P j ≤ bP) :
    let T := packet7InitialRadius w.D/2*S
    let wind (j : ℕ) :=
      let R := ((2 : ℝ)^j)⁻¹
      ENNReal.ofReal (Real.exp (-2*d*Real.sqrt (R*(T/4)))) +
        ENNReal.ofReal (Real.exp (-2*d*(Real.sqrt (R*T/2)-1)))
    (∀ j < H, E j ≤ 192 * (D j + 3*(wind j*P j))) →
    (∑ j ∈ Finset.range H, E j) ≤
      192 * (bD + 3*(ENNReal.ofReal ((1+Real.exp (2*d))/(4*d^2))*bP)) := by
  intro T wind hE
  have hWind : (∑ j ∈ Finset.range H, wind j) ≤
      ENNReal.ofReal ((1+Real.exp (2*d))/(4*d^2)) := by
    let e (j : ℕ) := Real.exp (-2*d*Real.sqrt (((2 : ℝ)^j)⁻¹*(T/4))) +
      Real.exp (-2*d*(Real.sqrt (((2 : ℝ)^j)⁻¹*T/2)-1))
    have he (j : ℕ) : wind j = ENNReal.ofReal (e j) := by
      dsimp only [wind, e]
      rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    simp_rw [he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    exact finiteWindow_sum_contactWrap_le w H hH hd hS
  calc
    _ ≤ ∑ j ∈ Finset.range H, 192 * (D j + 3*(wind j*bP)) := by
      exact Finset.sum_le_sum fun j hj =>
        (hE j (Finset.mem_range.mp hj)).trans
          (mul_le_mul' le_rfl (add_le_add le_rfl
            (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hP j (Finset.mem_range.mp hj))))))
    _ = 192 * ((∑ j ∈ Finset.range H, D j) + 3*((∑ j ∈ Finset.range H, wind j)*bP)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add hD (mul_le_mul' le_rfl (mul_le_mul' hWind le_rfl)))

/-- On the physical rows the running contact bound charges the signed
pretrim difference and Taylor wrap, plus the single running plane
quartic. The outgoing kinetic subtraction is shared by the two series. -/
theorem p267RunningContactsBoundAt_of_winding_and_cancelledPlaneSlopes
    (w : Window) (g κ κ' ρ S : ℝ) (hS : 0 < S) (j : ℕ)
    (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ)
    (V : ∀ y : SectorWord 0, VM y.1 0) (U : SelectedPlaneWords)
    (bInput bWind bPlane bQuartic : ℝ≥0∞)
    (hInput : bInput < ⊤) (hWind : bWind < ⊤) (hPlane : bPlane < ⊤) :
    let T := packet7InitialRadius w.D/2*S
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hS⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let tor (Y : SelectedPlaneWords) (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j S) Y p.2
    let plane (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) U p.2
    let mass := nativeJetFamilyMass (fun p => (K p).degree) T κ a R R dirs
    let P := nativeJetPlaneFamilyMass (fun p => (K p).degree) κ' a R R dirs plane
    let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
    let B (l : NativePositionLocalLabel 0) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z ζ j U l p
    let A (l : NativePositionLocalLabel 0) := B l - finiteWindowKineticContacts z' 0 l
    let slope (χ : Bool) (ax : Fin 2) := B (nativePositionKineticLabel χ ax)
    ζ ≠ 0 → mass (tor (finiteWindowOrdinaryAsPlaneWords V)) < ⊤ →
    mass (tor (finiteWindowOrdinaryAsPlaneWords V) - tor U) ≤ bInput →
    mass (tor U - plane) ≤ bWind → P ≤ bPlane →
    (∀ p, PlaneFlavourNeutral w.D (K p).colors ∨ plane p = 0) →
    (∀ χ : Bool, A (.inl (nativePositionLocalPairColors χ, none)) = 0) →
    A (nativePositionKineticLabel true 1) = 0 →
    (∀ χ : Bool, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) →
    slope false 1 = -slope true 1 →
    ENNReal.ofReal (ρ^4) * ‖B (.inr nativePositionLocalQuarticColors)‖ₑ ≤ bQuartic →
    P267RunningContactsBoundAt w g κ ρ S hS j V
      ((Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞) *
        (192 * (bInput + bWind + 3*(wind*bPlane))) + bQuartic) := by
  intro T R z z' ζ a I K dirs tor plane mass P wind B A slope
    hζ hTor hMoved hWound hP hNeutral hBare hCanonical hRotate hReflect hQuartic
  refine p267RunningContactsBoundAt_of_groupedPretrimMass w g κ κ' ρ S hS j hκ hκ' hρ
    V U bInput bWind _ hInput hWind hζ hTor (hP.trans_lt hPlane) hMoved hWound ?_
  rw [finiteWindowAuxiliaryPlaneContactBudget_eq_quartic_of_cancellation w g ρ j U
    hNeutral hBare hCanonical hRotate hReflect]
  exact add_le_add
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hP))))) hQuartic

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedContactWinding
import TiltedIsing.Impl.Reference.PositionContactVariation

/-! # The winding defect of the restored contact atoms -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Restoring both signed contact series with the same kinetic
subtraction leaves just the contact difference. Its full outgoing
engineering mass pays the pretrim defect and one plane winding term. -/
theorem ordinaryRestoredContactAtoms_windingMass_le_of_pretrim
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {I : Type*} (f : I → ℕ) (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
      (colors : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
      (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
      (T R ρ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
      (hR : 0 < R) (hρ : 0 < ρ) (ζ : ℂ) (hζ : ζ ≠ 0)
      (U V : ∀ i, VM (f i) 0) (kinetic : NativePositionLocalLabel 0 → ℂ),
      let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
      let M := nativeJetFamilyMass (m := 0) f T κ a R R dirs
      let P := nativeJetPlaneFamilyMass f κ' a R R dirs V
      let labels := nativePositionLocalWordLabels
      let atom (G : NativePositionTrimGeometry) (Y : ∀ i, VM (f i) 0) (l : NativePositionLocalLabel 0) :
          VM (labels.degree 0 l) 0 :=
        VectorMeasure.dirac 0 ((∑' i, nativePositionContactAmplitude (m := 0) (trim i) G (colors i) ζ (Y i) l) -
          kinetic l)
      M U < ⊤ → M (U-V) < ⊤ → P < ⊤ →
      nativeJetFamilyMass (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
        (atom (nativePositionTrimGeometryT T R hR) U - atom nativePositionTrimGeometryP V) ≤
      C * (M (U-V) + ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T)))*P) := by
  classical
  let d := κ'-κ
  let K := ENNReal.ofReal (1+Real.exp (2*d))
  let n := (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞)
  refine ⟨n*192*(1+3*K), by finiteness, ?_⟩
  intro I f hf hp colors dirs trim T R ρ _ _ _ hR hρ ζ hζ U V kinetic a M P labels atom hU hDef hP
  let tor (l : NativePositionLocalLabel 0) := ∑' i, nativePositionContactAmplitude (m := 0) (trim i) (nativePositionTrimGeometryT T R hR)
    (colors i) ζ (U i) l
  let plane (l : NativePositionLocalLabel 0) := ∑' i, nativePositionContactAmplitude (m := 0) (trim i) nativePositionTrimGeometryP
    (colors i) ζ (V i) l
  let u : ∀ m, NativePositionLocalLabel m → ℂ :=
    Fin.cases (fun l => tor l - kinetic l) (fun _ _ => 0)
  let v : ∀ m, NativePositionLocalLabel m → ℂ :=
    Fin.cases (fun l => plane l - kinetic l) (fun _ _ => 0)
  let W := ENNReal.ofReal (Real.exp (-d*Real.sqrt (R*T)))
  let W' := ENNReal.ofReal (Real.exp (-2*d*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*d*(Real.sqrt (R*T/2)-1)))
  have hd : 0 < d := sub_pos.mpr hκ'
  have hWrap : W' ≤ K*W := by
    dsimp only [W', K, W]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hRT : 0 ≤ R*T := (Fact.out : 0 < R*T).le
    have hQuarter : Real.sqrt (R*(T/4)) = Real.sqrt (R*T)/2 := by
      rw [show R*(T/4) = R*T/4 by ring, Real.sqrt_div hRT]
      norm_num
    have hHalf : Real.sqrt (R*T)/2 ≤ Real.sqrt (R*T/2) := by
      rw [← hQuarter]
      apply Real.sqrt_le_sqrt
      linarith only [show R*(T/4) = R*T/4 by ring, hRT]
    rw [hQuarter, show -2*d*(Real.sqrt (R*T)/2) = -d*Real.sqrt (R*T) by ring,
      add_mul, one_mul, ← Real.exp_add]
    refine add_le_add le_rfl (Real.exp_le_exp.mpr ?_)
    have hMul := mul_le_mul_of_nonneg_left hHalf hd.le
    nlinarith only [hMul]
  have hEst := ordinaryContactSeries_winding_le_of_engineeringMass f hf hp colors dirs trim
    T R κ κ' ρ hR hκ hκ' hρ ζ hζ U V hU hDef hP
  change nativeJetFamilyMass (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
    (nativePositionContactAtoms labels u 0 - nativePositionContactAtoms labels v 0) ≤ _
  rw [nativePositionContactAtoms_torus_differenceMass_eq, tsum_fintype]
  let E (l : NativePositionLocalLabel 0) :=
    ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (labels.directions 0 l)) * ‖tor l-plane l‖ₑ
  have hE (l : NativePositionLocalLabel 0) : E l ≤ 192*(M (U-V)+3*(W'*P)) := (hEst l).2.2
  have hSub (l : NativePositionLocalLabel 0) : u 0 l - v 0 l = tor l - plane l := by
    change tor l - kinetic l - (plane l - kinetic l) = _
    abel
  simp only [hSub]
  change (∑ l, E l) ≤ n*192*(1+3*K)*(M (U-V)+W*P)
  calc
    _ ≤ n*(192*(M (U-V)+3*(W'*P))) := by
      simpa only [n, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul Finset.univ E _ (fun l _ => hE l))
    _ ≤ _ := by
      rw [mul_assoc n 192, mul_assoc n (192*(1+3*K)), mul_assoc (192 : ℝ≥0∞) (1+3*K)]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      calc
        _ ≤ M (U-V)+(3*K)*(W*P) := by
          refine add_le_add le_rfl ?_
          exact (mul_le_mul' le_rfl (mul_le_mul' hWrap le_rfl)).trans_eq (by ac_rfl)
        _ ≤ _ := by
          rw [add_mul, one_mul]
          exact add_le_add le_self_add (mul_le_mul' le_rfl le_add_self)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

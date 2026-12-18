-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedInputDifference
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedWindingBudget
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedContactWinding
import TiltedIsing.Impl.RG.WardPretrimWinding

/-! # Winding on the common grouped Taylor branches -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 WardMerger

/-- The full grouped outgoing Taylor family retains the signed
physical-to-plane pretrim defect and incurs one winding price on the
stronger plane table. The comparison uses the same finite-window
ratio on the two families at the same depth. -/
theorem finiteWindowGroupedOrdinaryTrim_windingMass_le_of_pretrim
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (w : Window) (g ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (U V : SelectedPlaneWords),
    let T := packet7InitialRadius w.D/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let z := zAt w g j
    let ζ := 1+zAt w g (j+1)
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let tor (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j w.L) U p.2
    let plane (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) V p.2
    let F := nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ tor
    let G := nativePositionTrimFamily trim nativePositionTrimGeometryP ζ plane
    let M := nativeJetFamilyMass f T κ a R R dirs
    let P := nativeJetPlaneFamilyMass f κ' a R R dirs
    let wind := ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T)))
    ζ ≠ 0 → M tor < ⊤ → P plane < ⊤ →
      nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
        T κ ρ (R/2) (R/2) (fun b => (trim b.1).directions b.2) (F-G) ≤
      C * (M (tor-plane) + wind * P plane) := by
  obtain ⟨C, hC, H⟩ := wardTrimFamily_windingMass_le_of_pretrim κ κ' hκ hκ'
  refine ⟨4*C, ENNReal.mul_lt_top (by norm_num) hC, ?_⟩
  intro w g ρ hρ j U V T R hR hT z ζ a I K f dirs trim tor plane F G M P wind
    hζ hM hP
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let torMass (p : I) :=
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor p).variation
  let planeMass (p : I) := ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(plane p).variation
  let Δ (p : I) := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor p-plane p).variation
  let u (p : I) := ENNReal.ofReal ((a*Real.sqrt R)^(f p)*R^(ordinaryJetOrder (dirs p)))
  let v (p : I) := ENNReal.ofReal (a^(f p)*(Real.sqrt R)^(f p)*R^(ordinaryJetOrder (dirs p))/R^2)
  have ha : 0 < a := mul_pos hρ
    (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have hv (p : I) : v p ≠ 0 := (ENNReal.ofReal_pos.mpr (by
    positivity : 0 < a^(f p)*(Real.sqrt R)^(f p)*R^(ordinaryJetOrder (dirs p))/R^2)).ne'
  have hTor (p : I) : torMass p < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun p => v p*torMass p) p).trans_lt hM).ne (hv p)
  have hPlane (p : I) : planeMass p < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun p => v p*planeMass p) p).trans_lt hP).ne (hv p)
  let slots (p : I) : Nonempty (Fin (f p) ⊕ Fin 0) := ⟨.inl ⟨0,(K p).degree_pos⟩⟩
  let (p : I) : IsFiniteMeasure (tor p).variation := ⟨by
    let := slots p
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le
      (R • x)).trans_lt (hTor p)⟩
  let (p : I) : IsFiniteMeasure (plane p).variation := ⟨by
    let := slots p
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ' (hκ.trans hκ').le
      (R • x)).trans_lt (hPlane p)⟩
  have h := H (m := 0) trim (fun p => (K p).degree_even) slots T R ρ hR hρ.le ζ tor plane hTor hPlane
  simp only [pow_zero, mul_one] at h
  change _ ≤ C * ENNReal.ofReal (4/R^2) *
    ((∑' p, u p*Δ p) + wind*(∑' p, u p*planeMass p)) at h
  have hScale (m : I → ℝ≥0∞) : ENNReal.ofReal (4/R^2) * (∑' p, u p*m p) =
      4 * ∑' p, v p*m p := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro p
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    dsimp only [u, v]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 4),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [mul_pow]
    ring
  have hM' : (∑' p, v p*Δ p) = M (tor-plane) := rfl
  have hP' : (∑' p, v p*planeMass p) = P plane := rfl
  have hScale' : ENNReal.ofReal (4/R^2) *
      ((∑' p, u p*Δ p) + wind*(∑' p, u p*planeMass p)) =
        4 * (M (tor-plane) + wind * P plane) := by
    calc
      _ = ENNReal.ofReal (4/R^2) * (∑' p, u p*Δ p) +
          wind*(ENNReal.ofReal (4/R^2) * (∑' p, u p*planeMass p)) := by rw [mul_add]; ac_rfl
      _ = _ := by rw [hScale, hScale, hM', hP', mul_add]; ac_rfl
  exact h.trans_eq (by rw [mul_assoc, hScale', ← mul_assoc, mul_comm C])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

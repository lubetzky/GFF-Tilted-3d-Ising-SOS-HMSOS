-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapFromRows
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapFromRows

/-! # The staged ordinary cap from a comparison of restored rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TwoRun TwoRun.PlaneContract

/-- A linear plane budget and a linear aligned input defect give the
staged cap on the actual full prepared-coordinate read. The comparison
charges the signed measure difference at the physical period. -/
theorem stagedOrdinaryNuExt_le_of_planeRows_and_inputDefect
    (w : Window) (H κ ρ : ℝ) (hH : 0 ≤ H) (hHρ : H ≤ ρ) (hκ : 0 ≤ κ)
    (j : ℕ) (g A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (u v : ∀ y : SectorWord 0, VM y.1 0) (a : PreparedCoords w)
    (hFinite : ∀ p : SelectedScalarInputWord, IsFiniteMeasure (u ⟨p.1.val,p.2,Fin.elim0⟩).variation)
    (hRead : ∀ i, HasSum (fun p : SelectedScalarInputWord => (basis _).coord i
      (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (u ⟨p.1.val,p.2,Fin.elim0⟩))) (a i))
    (hZero : ∀ p, p.1 = 0 → v p = 0) :
    let T := packet7InitialRadius w.D/2*w.L
    let R := stagedScale j
    letI : Fact (0 < R*T) :=
      ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
    let dirs (p : SectorWord 0) := selectedPlaneDirections ∘ p.2.1
    nativeJetFamilyMass (fun p : SectorWord 0 => p.1) T κ ρ R R dirs (u-v) ≤
      ENNReal.ofReal (B * |g|) →
    nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ R R dirs v ≤
      ENNReal.ofReal (A * |g|) →
    stagedOrdinaryNuExt w H κ j a ≤ ENNReal.ofReal ((A+B) * |g|) := by
  intro T R dirs hDef hPlane
  let : Fact (0 < R*T) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  let f (p : SectorWord 0) := p.1
  let M := nativeJetFamilyMass (m := 0) f T κ ρ R R dirs
  have hV : M v ≤ nativeJetPlaneFamilyMass f κ ρ R R dirs v := by
    unfold M nativeJetFamilyMass nativeJetPlaneFamilyMass
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p.1 = 0
    · simp [nativeJetMass, hZero p hp]
    · let : Nonempty (Fin (p.1) ⊕ Fin 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hp⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ (R • x))
  have hU : M u ≤ M (u-v) + M v := by
    have h := nativeJetFamilyMass_sub_le f T κ ρ R R dirs u v 0
    change M (u-0) ≤ M (u-v) + M (v-0) at h
    simpa only [sub_zero] using h
  refine (stagedCap_of_fullSectorMass w H κ ρ hH hHρ j u a hFinite hRead).trans
    (hU.trans ((add_le_add hDef (hV.trans hPlane)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

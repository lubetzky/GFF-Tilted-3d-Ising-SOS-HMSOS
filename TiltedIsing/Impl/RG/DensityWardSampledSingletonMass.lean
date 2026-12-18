-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledSeeds
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingUniform
import TiltedIsing.Impl.RG.DensityTransferNativeMovingSymmetry
import TiltedIsing.Impl.RG.DensityWardReceivingHistory
import TiltedIsing.Impl.RG.DensityWardSampledSingletonPlane
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.RG.DensityWardSampledTerminalPrice

public section

open Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The first untrimmed mark follows the one-source transfer, independently
of the second mark used in the joint history. -/
private theorem wardAbsorbedMarks_left_eq_nativeReceivingEvolution
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂
    (A j).1 = sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (A 0).1 := by
  intro A
  induction j with
  | zero => rw [sourceRemainderEvolution, LinearMap.id_apply]
  | succ j ih =>
    rw [sourceRemainderEvolution, ite_eq_left (Nat.zero_le j), LinearMap.comp_apply, ← ih]
    have hPair (t : ℕ) := nativeReceivingPairHistory_eq_wardAbsorbedMarks D g L w₁ w₂ a₁ a₂ t
    rw [← congrArg Prod.fst (hPair (j+1)), nativeReceivingPairHistory]
    change nativeReceivingTransfer D g L j
      (nativeReceivingPairHistory D g L (fun t => (A t).2.1) (A 0).1 (A 0).2.2 j).1 = _
    rw [hPair j]

/-- The two actual sampled singleton inputs of the separate Ward graph
have the same all-transfer weighted mass bound at their incoming field division. -/
theorem selectedWardSampledSingletons_movingRepresentations
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho)
    (degreeFloor spatialCap : ℝ) (hFloor : 0 ≤ degreeFloor) (hCap : 0 < spatialCap) :
    ∃ d κ ρ : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ spatialCap ∧ 0 < ρ ∧ degreeFloor ≤ ρ ∧
      ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖rho i w g‖ ≤ 1 →
        let D := packet7C3SelectedChart P i
        ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let window : Window := ⟨D, L, hL, 0⟩
          let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
          let divide := rescaleEven (m := irDim (packet7InitialRadius D) L) (nativeDivisor D g j)⁻¹
          (∀ n, (A n j).1 = (A (-n) j).2.1) ∧
          NativeMovingMarkedReceivingRep window κ ρ j (fun n => divide (A n j).1) B := by
  obtain ⟨d, κ, ρ, hd, hκ, hκcap, hρ, hρFloor, _, B, _, hB, hMass⟩ :=
    selectedNativeMovingMarkedMasses_of_proposition10 support hsupport hPrinted P hs
      degreeFloor spatialCap hFloor hCap hDisc
  obtain ⟨e, he, hSeed⟩ := selectedWardSampledSeeds_eq_nativeUVLimits P
  refine ⟨min d e, κ, ρ, lt_min hd he, hκ, hκcap, hρ, hρFloor, B, hB, ?_⟩
  intro i w g hg hRho D j
  obtain ⟨X, hX, hRows⟩ := hMass i w g (ball_subset_ball (min_le_left d e) hg) hRho
  filter_upwards [hX, hRows j, hSeed i g (ball_subset_ball (min_le_right d e) hg) w w] with
    L hXL hRowsL hSeedL
  intro hL window a A divide
  obtain ⟨_, _, hLimits⟩ := hSeedL
  have leftSeed (n : ℤ × ℤ) : (A n 0).1 = X L n := by
    apply (basis _).ext_elem
    intro v
    exact tendsto_nhds_unique ((hLimits n).1 v) (hXL.2 n v)
  have rightSeed (n : ℤ × ℤ) : (A (-n) 0).2.1 = X L n := by
    apply (basis _).ext_elem
    intro v
    have hRight := (hLimits (-n)).2.1 v
    rw [neg_neg] at hRight
    exact tendsto_nhds_unique hRight (hXL.2 n v)
  let Y := sourceRemainderEvolution (nativeReceivingTransferByTransfer D g L) 0 j (X L)
  have left (n : ℤ × ℤ) : (A n j).1 = Y n := by
    rw [show Y n = _ from nativeReceivingTransferByTransfer_evolution_apply D g L (X L) n j,
      show (A n j).1 = _ from wardAbsorbedMarks_left_eq_nativeReceivingEvolution
        D g L w w (a n) (a (-n)) j, leftSeed]
  have right (n : ℤ × ℤ) : (A (-n) j).2.1 = Y n := by
    rw [show Y n = _ from nativeReceivingTransferByTransfer_evolution_apply D g L (X L) n j,
      show (A (-n) j).2.1 = _ from wardAbsorbedMarks_right_eq_nativeReceivingEvolution
        D g L w w (a (-n)) (a (-(-n))) j, rightSeed]
  refine ⟨fun n => (left n).trans (right n).symm, ?_⟩
  simp only [left]
  exact (hRowsL hL).2

private theorem nativeReceivingEvolution_preserves_even_and_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L T : ℝ) (n : ℤ × ℤ)
    (x : Alg (irDim (packet7InitialRadius D) L))
    (hTransfer : ∀ j z y, nativeOrdinaryTranslate (packet7InitialRadius D) L T z
      (nativeReceivingTransfer D g L j y) = nativeReceivingTransfer D g L j
        (nativeOrdinaryTranslate (packet7InitialRadius D) L T z y))
    (hx : parityMap _ x = x)
    (hChar : ∀ z, nativeOrdinaryTranslate (packet7InitialRadius D) L T z x =
      finiteWindowTransferCharacter T z n • x) (j : ℕ) :
    let Y := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j x
    parityMap _ Y = Y ∧ ∀ z, nativeOrdinaryTranslate (packet7InitialRadius D) L T z Y =
      finiteWindowTransferCharacter T z n • Y := by
  induction j with
  | zero =>
    simp only [sourceRemainderEvolution, LinearMap.id_apply]
    exact ⟨hx, hChar⟩
  | succ j ih =>
    simp only [sourceRemainderEvolution, ite_eq_left (Nat.zero_le j), LinearMap.comp_apply]
    refine ⟨parityMap_nativeReceivingTransfer D g L j ih.1, fun z => ?_⟩
    rw [hTransfer j z, ih.2 z, map_smul]

/-- The actual separate singleton marks preserve the parity and transfer
character required by the signed masked shell read at every depth. -/
theorem selectedWardSampledSingletons_even_and_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) d → ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop,
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := c/2*L
        let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
        let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
        ∀ j n, (A n j).1 = (A (-n) j).2.1 ∧ parityMap _ (A n j).1 = (A n j).1 ∧
          ∀ z, nativeOrdinaryTranslate c L T z (A n j).1 =
            finiteWindowTransferCharacter T z n • (A n j).1 := by
  obtain ⟨κT, κ, e, C, hκT, _, he, _, hSeed⟩ := selectedWardSampledSingletonWords_planeSeed P 1 le_rfl
  obtain ⟨δ, hδ, hTransfer⟩ := selectedReceivingTransfer_translate P
  refine ⟨min e δ, lt_min he hδ, ?_⟩
  intro i g hg w
  let D := packet7C3SelectedChart P i
  let c := packet7InitialRadius D
  have hc := packet7InitialRadius_half_pos D
  obtain ⟨U, _, _, _, _, _, _, _, hU⟩ := hSeed i g (ball_subset_ball (min_le_left ..) hg) w
  have hgδ : ‖g‖ < δ := mem_ball_zero_iff.mp (ball_subset_ball (min_le_right ..) hg)
  filter_upwards [hU w, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / (c/2))] with
    L hRead hL hFloor
  intro D' c' T a A j n
  have hT : 0 < c/2*L := mul_pos hc hL
  have hSide : 1 ≤ c/2*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hFloor
  let : Fact (0 < c/2*L) := ⟨hT⟩
  let : Fact (0 < (1 : ℝ)*(c/2*L)) := ⟨by simpa only [one_mul] using hT⟩
  obtain ⟨hMass, _, hRows⟩ := hRead hL
  let labels := nativeInitialColumnLabels (decide (w = 1))
  let window : Window := ⟨D, L, hL, 0⟩
  let (l : _) : IsFiniteMeasure (U L l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top (c/2*L) κT 1 1 1 hκT.le
      zero_lt_one zero_lt_one (labels.positive 1 l) (labels.directions 1 l) (U L l)
      ((ENNReal.le_tsum l).trans_lt (hMass.trans_lt (by finiteness)))
  have leftEvolution (t : ℕ) := wardAbsorbedMarks_left_eq_nativeReceivingEvolution D g L w w
    (a n) (a (-n)) t
  have rightEvolution (t : ℕ) := wardAbsorbedMarks_right_eq_nativeReceivingEvolution D g L w w
    (a (-n)) (a (-(-n))) t
  have seedEq : (A n 0).1 = (A (-n) 0).2.1 := by
    apply (basis _).ext_elem
    intro u
    exact ((hRows n u).1).unique (hRows n u).2.1
  have hEq : (A n j).1 = (A (-n) j).2.1 := by
    rw [show (A n j).1 = _ from leftEvolution j, show (A (-n) j).2.1 = _ from rightEvolution j,
      seedEq]
  refine ⟨hEq, ?_⟩
  have hSeedSym := nativeMovingMarked_even_and_translate_of_fullReads window
    (labels.degree 1) (labels.even 1) (labels.colors 1) (labels.directions 1) (U L) n (A n 0).1
    (fun l u hu => finiteWindowTransferWord_coord_eq_zero_of_not_all_phi window
      (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (U L l) u hu)
    (fun u => (hRows n u).1)
  rw [show (A n j).1 = _ from leftEvolution j]
  exact nativeReceivingEvolution_preserves_even_and_translate D g L T n (A n 0).1
    (fun k => hTransfer i g hgδ L hL hSide k T) hSeedSym.1 hSeedSym.2 j

end TiltedIsing.Impl.Reference.Packet7R1

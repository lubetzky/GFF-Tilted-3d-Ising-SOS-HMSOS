-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarrySum
import all TiltedIsing.Impl.Reference.GMT17NativeChartFourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # The common slow charge test on the printed placement fibres -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped ContDiff

/-- Use the inverse Majorana coefficient at this occurrence and translate
the packet by the charge's physical offset. The momentum variable is
the physical relative momentum on both sides. -/
noncomputable def preparedParentChargePacket {j : ℕ} (b : Packet j) (γ α : Fin 4) :
    Packet j where
  density p := chartMajoranaInverseEntry γ α *
    (positionCharacter p (chartCellSite α 0) * b.density p)
  smooth := by
    have hphase : ContDiff ℝ ∞ (fun p : Momentum => positionCharacter p (chartCellSite α 0)) := by
      unfold positionCharacter
      apply ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
      exact (Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const))).mul contDiff_const
    exact contDiff_const.mul (hphase.mul b.smooth)
  supported := by
    intro p hp
    apply b.supported
    intro hz
    exact hp (by simp [hz])

/-- The dual transformation inserts the same relative white-site
offset as the cell wave, on the original physical-space occurrence. -/
theorem preparedParentChargePacket_at {j : ℕ} (b : Packet j) (γ α : Fin 4) (x : Position) :
    packetAt (preparedParentChargePacket b γ α) x =
      chartMajoranaInverseEntry γ α * packetAt b (x - chartCellSite α 0) := by
  let c := chartMajoranaInverseEntry γ α
  let y := chartCellSite α 0
  have hphase (p : Momentum) : positionCharacter (-p) x * positionCharacter p y =
      positionCharacter (-p) (x - y) := by
    rw [positionCharacter, positionCharacter, ← Complex.exp_add, positionCharacter]
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub,
      Int.cast_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  unfold packetAt
  change _ * (∫ p, positionCharacter (-p) x * (c * (positionCharacter p y * b.density p))) =
    c * (_ * ∫ p, positionCharacter (-p) (x - y) * b.density p)
  have hfun (p : Momentum) :
      positionCharacter (-p) x * (c * (positionCharacter p y * b.density p)) =
        c * (positionCharacter (-p) (x - y) * b.density p) := by
    rw [← hphase]
    ring
  simp_rw [hfun, integral_const_mul]
  ring

/-- At a cell site the relative packet uses the cell Fourier transform
with the Jacobian one half and the same inverse Majorana coefficient. -/
theorem preparedParentChargePacket_at_cell {j : ℕ} (b : Packet j) (γ α : Fin 4) (x : Position) :
    packetAt (preparedParentChargePacket b γ α) (chartCellSite α x) =
      chartMajoranaInverseEntry γ α * ((((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ *
        ((1 / 2 : ℂ) * ∫ k : Momentum, positionCharacter k x * b.density (-chartCellMomentum k))) := by
  let f (k : Momentum) := positionCharacter k x * b.density (-chartCellMomentum k)
  have hsite : chartCellSite α x - chartCellSite α 0 = chartCellDisplacement x := by
    have he := chartCellSite_add α 0 x
    rw [zero_add] at he
    rw [he]
    abel
  have hf (p : Momentum) :
      f (-(p.1 + p.2, p.1 - p.2)) =
        positionCharacter (-p) (chartCellDisplacement x) * b.density p := by
    have hp : -chartCellMomentum (-(p.1 + p.2, p.1 - p.2)) = p := by
      apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
    simp only [f, hp]
    congr 1
    unfold positionCharacter chartCellDisplacement
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_add, Int.cast_sub,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hvol := chartCellFourier_integral f
  simp_rw [hf] at hvol
  rw [preparedParentChargePacket_at, hsite, packetAt, hvol]

/-- A charge probe resolves each original occurrence independently
into its four Majoranas. Its native conserving delta is evaluated
after this choice of colors. -/
noncomputable def preparedParentChargeProbe {j n : ℕ}
    (q : Probe j n) (γ : Fin n → Fin 4) : Probe j n where
  color := γ
  packet i := preparedParentChargePacket (q.packet i) (γ i) (q.color i)

/-- The printed placement fibre against the common physical slow
charge packets, in per-site density units. Its native slow tests
retain the color-dependent periodic conserving condition. -/
noncomputable def preparedParentChargeFibre (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1)))
    (τ : GN (j + 1) d) : ℂ :=
  ∑ γ : Fin (2 * (d + 1)) → Fin 4,
    preparedParentFoldedValue a j s d (preparedParentChargeProbe q γ) τ

/-- Transport the complete outer printed sum to charge probes. At each
fixed color word the complete placement fibre uses the D4 majorant
through `preparedParentFoldedValue_hasSum_of_step`. -/
theorem preparedParentChargeFibre_hasSum_of_step (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (U : Action (j + 2)) (hU : Functional.Step a (j + 1) s U)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    HasSum (preparedParentChargeFibre a j s d q)
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, U d (preparedParentChargeProbe q γ)) := by
  exact hasSum_sum (s := Finset.univ) fun γ _ =>
    preparedParentFoldedValue_hasSum_of_step a j s hZ hz U hU d (preparedParentChargeProbe q γ)

/-- At the second shell this transport preserves every nontrivial
printed placement fibre before the comparison with canonical addresses. -/
theorem preparedParentChargeFibre_second (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w, z)] i).2)
    (d : ℕ) (τ : ShellTree 1) (q : Probe 2 (2 * (d + 1))) :
    preparedParentChargeFibre a 0 ![(bareCoordinate a, 0), (w, z)] d q (.inr τ) =
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p, secondFoldedTerm a w z d τ (preparedParentChargeProbe q γ) p := by
  unfold preparedParentChargeFibre
  exact Finset.sum_congr rfl fun γ _ =>
    preparedParentFoldedValue_second_fibre a w z hz hZ hD d τ (preparedParentChargeProbe q γ)

end TiltedIsing.Impl.Reference.GMT17Printed

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferCenteredRows
public import TiltedIsing.Impl.RG.DensityTransferFirstRow
public import TiltedIsing.Impl.RG.DensityTransferWordRescale
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.SquareChartSourceDegree

/-! # Incoming field division on the two moving marked sectors -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem receivingProjection_rescale (c L : ℝ) (j : ℕ) (d : ℂ)
    (X : Alg (irDim c L)) :
    let Q := nativeReceivingLowModeProjection c L j
    Q (rescaleEven d X) = rescaleEven d (Q X) := by
  exact torus_rescale _ d X

/-- Field division preserves each ordered transfer in the masked read and
is paid for by the incoming degree reserve. -/
theorem nativeTransfer_dividedMass_and_hasSum_of_orderedRows
    (window : Window) (g : ℂ) (j : ℕ) (κ A ρ : ℝ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (hA : 0 ≤ A) (hReserve : A * Real.sqrt ‖(nativeDivisor window.D g j)⁻¹‖ ≤ ρ)
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (q : Fin m → ℤ × ℤ)
    (X : (Fin m → ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)) (B : ℝ≥0∞) :
    let D := window.D
    let L := window.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let ζ := (nativeDivisor D g j)⁻¹
    let Udiv (l : I) := ζ ^ (f l/2) • U l
    (nativeJetFamilyMass f T κ ρ R R dirs U ≤ B) →
    (∀ u, HasSum (fun l => (basis _).coord u (Q (finiteWindowTransferWord
      window (β l) (dirs l) q (U l)))) ((basis _).coord u (Q (X q)))) →
    nativeJetFamilyMass f T κ A R R dirs Udiv ≤ B ∧
    ∀ u, HasSum (fun l => (basis _).coord u (Q (finiteWindowTransferWord
      window (β l) (dirs l) q (Udiv l))))
      ((basis _).coord u (Q (rescaleEven ζ (X q)))) := by
  intro D L c T R Q ζ Udiv hMass hSum
  refine ⟨(nativePosition_scaledInputFamilyMass_le_of_degreeReserve f hf dirs T κ R A ρ
    hA ζ hReserve U).trans hMass, ?_⟩
  intro u
  rw [show Q (rescaleEven ζ (X q)) = rescaleEven ζ (Q (X q)) from
    receivingProjection_rescale c L j ζ (X q)]
  have hMul := (hSum u).mul_left (ζ ^ (u.card/2))
  rw [← coord_rescaleEven] at hMul
  apply hMul.congr_fun
  intro l
  rw [show Udiv l = ζ ^ (f l/2) • U l from rfl, finiteWindowTransferWord_rescale]
  rw [show Q (rescaleEven ζ _) = rescaleEven ζ (Q _) from receivingProjection_rescale c L j ζ _,
    coord_rescaleEven]

/-- Field division acts on the very measures used in the moving read.
Both engineering radii stay at the incoming shell scale, as in the
per-history bound for the two marked factors. -/
theorem nativeTransfer_dividedMass_and_hasSum_of_rows
    (window : Window) (g : ℂ) (j : ℕ) (κ A ρ : ℝ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (hA : 0 ≤ A) (hReserve : A * Real.sqrt ‖(nativeDivisor window.D g j)⁻¹‖ ≤ ρ)
    {I : Type*} (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)) (B : ℝ≥0∞) :
    let D := window.D
    let L := window.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let ζ := (nativeDivisor D g j)⁻¹
    let Udiv (l : I) := ζ ^ (f l/2) • U l
    (nativeJetFamilyMass f T κ ρ R R dirs U ≤ B) →
    (∀ n u, HasSum (fun l => (basis _).coord u (Q (finiteWindowTransferWord
      window (β l) (dirs l) (fun _ => n) (U l)))) ((basis _).coord u (Q (X n)))) →
    nativeJetFamilyMass f T κ A R R dirs Udiv ≤ B ∧
    ∀ n u, HasSum (fun l => (basis _).coord u (Q (finiteWindowTransferWord
      window (β l) (dirs l) (fun _ => n) (Udiv l))))
      ((basis _).coord u (Q (rescaleEven ζ (X n)))) := by
  intro D L c T R Q ζ Udiv hMass hSum
  have h (n : ℤ × ℤ) := nativeTransfer_dividedMass_and_hasSum_of_orderedRows
    window g j κ A ρ hA hReserve f hf β dirs U (fun _ => n) (fun q => X (q 0)) B
    hMass (hSum n)
  exact ⟨(h 0).1, fun n => (h n).2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

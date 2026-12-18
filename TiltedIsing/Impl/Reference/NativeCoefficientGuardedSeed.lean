-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCoefficientMaskedWord
import TiltedIsing.Impl.Reference.NativeCoefficientSeedMass
import Mathlib.Tactic

/-! # Depth one with a square-chart readout of the lattice coefficients -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters Packet7R1 TwoBlock

private theorem restoreBareRow {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (U.map (fun x => x ∘ Sum.inl)).map (fun x => Sum.elim x Fin.elim0) = U := by
  have hdrop : Measurable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => x ∘ Sum.inl) :=
    Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l)
  have hadd : Measurable (fun x : Fin f → ℝ × ℝ => Sum.elim x (Fin.elim0 : Fin 0 → ℝ × ℝ)) := by
    refine Measurable.of_eval fun l => ?_
    cases l with
    | inl l => exact measurable_pi_apply l
    | inr l => exact Fin.elim0 l
  apply VectorMeasure.ext
  intro S hS
  rw [VectorMeasure.map_apply _ hadd hS, VectorMeasure.map_apply _ hdrop (hadd hS)]
  congr 1
  ext x
  have h (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : Sum.elim (x ∘ Sum.inl) (Fin.elim0 : Fin 0 → ℝ × ℝ) = x := by
    funext j
    cases j with
    | inl j => rfl
    | inr j => exact Fin.elim0 j
  change Sum.elim (x ∘ Sum.inl) (Fin.elim0 : Fin 0 → ℝ × ℝ) ∈ S ↔ x ∈ S
  rw [h x]

/-- The depth-one signed carrier supplies the guarded, eventual coefficient
extraction with square-chart readout. Its mass uses the original physical
integer lattice. The square transport applies only in the paired word. -/
theorem packet7R1NativeFirstInput_guardedSquareLift
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ R : ℝ, 0 < R ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (ε : ℝ),
      0 < ε → g ∈ Metric.ball (0 : ℂ) R →
      let G := packet7C3SelectedChart P i
      (∀ k ≤ 1, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
      ∃ (Label : Type) (n : Label → ℕ)
        (β : ∀ a, Fin (n a + 1) → Bool × Bool)
        (dirs : ∀ a, Fin (n a + 1) → List (Fin 2))
        (κ ρ radius : ℝ) (amplitude : ℂ)
        (μ : ∀ L : ℝ, ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ),
        ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < (packet7InitialRadius G / 2)*L,
          let c := packet7InitialRadius G
          let Q := packet7C3Parameters G
          let T := c / 2 * L
          let _ : Fact (0 < T) := ⟨hT⟩
          let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
          let z := Q.scalarRatio (limitLocalValues c (V 1))
          let native := gmt20NativeShellInput Q c L z (V 1 L)
          let rows a := nativeOrdinaryPairedJetWord c L T amplitude (β a) (dirs a)
            (packet7C3SquareOccurrenceMeasure G (packet7C3NativeCoefficientLift G 1 n (μ L) a))
          nativeJetFamilyMassAt (fun a => n a + 1) T κ ρ radius radius dirs
            (packet7C3NativeCoefficientLift G 1 n (μ L)) < ⊤ ∧
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
            (∀ X, read (nativeReceivingLowModeProjection c L 1 X) = read X) →
            HasSum (fun a => read (rows a))
              (read (nativeReceivingLowModeProjection c L 1 native)) := by
  obtain ⟨R, hR, H⟩ := packet7R1NativeFirstInput_liftMass P
  refine ⟨R, hR, ?_⟩
  intro i g ε _ hg G _
  obtain ⟨I, n, β, U, he, hFinite, hpin, hPeriods⟩ := H i g hg
  let μ (L : ℝ) (a : I) := (U L a).map (fun x => x ∘ Sum.inl)
  let c := packet7InitialRadius G
  let r := infraredScale G.shell 1
  let e := Real.sqrt (1/2) / Real.sqrt r
  let amplitude : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
  refine ⟨I, n, β, fun _ _ => [], 0, e, r, amplitude, μ, ?_⟩
  filter_upwards [hPeriods, eventually_gt_atTop (0 : ℝ)] with L hL hPos
  intro hT c' Q T _ V z native rows
  let _ : Fact (0 < T) := ⟨hT⟩
  obtain ⟨hMass, hRead⟩ := hL hT
  refine ⟨hMass, fun read hInvariant => (hRead read hInvariant).congr_fun ?_⟩
  intro a
  let _ : IsFiniteMeasure (U L a).variation := hFinite L a
  let _ : IsFiniteMeasure (μ L a).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hdrop : Measurable (fun x : (Fin (n a+1) ⊕ Fin 0) → ℝ × ℝ => x ∘ Sum.inl) :=
    Measurable.of_eval fun k => measurable_pi_apply (Sum.inl k)
  have hp : ∀ᵐ x ∂(μ L a).variation, x 0 = 0 := by
    refine ae_mono VectorMeasure.variation_map_le ?_
    have hSet : MeasurableSet {x : Fin (n a+1) → ℝ × ℝ | x 0 = 0} :=
      (measurableSet_singleton (0 : ℝ × ℝ)).preimage (measurable_pi_apply 0)
    exact (ae_map_iff hdrop.aemeasurable hSet).mpr (hpin L a)
  have hw := packet7C3NativeCoefficientLift_receivingWord G 1 (n a) L hPos amplitude
    (he a) (β a) (μ L a) hp
  change nativeReceivingLowModeProjection c L 1 (rows a) =
    nativeReceivingLowModeProjection c L 1
      (nativeOrdinaryPairedJetWord c L T amplitude (β a) (fun _ => [])
        ((μ L a).map (fun x => Sum.elim x Fin.elim0))) at hw
  rw [restoreBareRow (U L a)] at hw
  rw [← hInvariant (rows a), hw, hInvariant]

/-- The actual depth-one extraction supplies the native coefficient
component of the selected guarded induction. -/
theorem packet7R1NativeFirstInput_coefficientLiftAt
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (ε : ℝ), 0 < ε →
        Packet7C3NativeCoefficientLiftAt.{0} (packet7C3SelectedChart P i) R ε g 1 := by
  obtain ⟨R, hR, hSeed⟩ := packet7R1NativeFirstInput_guardedSquareLift P
  refine ⟨R, hR, fun i g ε hε => ?_⟩
  exact ⟨hR, hε, hSeed i g ε hε⟩

end TiltedIsing.Impl.Reference

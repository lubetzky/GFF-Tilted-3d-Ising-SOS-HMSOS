-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRoutedShell
public import TiltedIsing.Impl.Reference.PlaneRoutedSumT
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOrderedIntegral
import Mathlib.Tactic

/-! # The ordered symbol of a selection datum at a retained degree `t > 0`

Step (b4-leaf). The `t`-form of
`coefficientRgReferenceOrderedSymbol_eq_routedIntegrals_of_shellControl` combined with
`packet7C3SelectedWickRoutedIntegral_eq_native_of_leafSymbols`: the normalized ordered symbol of the
contraction of one selection datum, whose retained degree `t` is not syntactically of the form
`n + 1`, is the Wick sign times `latticeRoutedSumT` with the leaves the symbols of the input
kernels. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- The ordered symbol at a retained degree `t > 0` that is not syntactically of the form `n + 1`. -/
@[expose] noncomputable def coefficientRgOrderedSymbolT {t : ℕ} (ht : 0 < t)
    (F : (Fin t → JetLeg) → (Fin t → ℤ × ℤ) → ℂ) (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) : ℂ :=
  match t, ht, F, α, u with
  | 0, h, _, _, _ => absurd h (lt_irrefl 0)
  | n + 1, _, F, α, u => coefficientRgOrderedSymbol F α u

theorem coefficientRgOrderedSymbolT_succ {n : ℕ} (F : (Fin (n + 1) → JetLeg) → (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ) :
    coefficientRgOrderedSymbolT (Nat.succ_pos n) F α u = coefficientRgOrderedSymbol F α u := rfl

/-- The normalized ordered symbol of one selection datum with retained degree `t > 0`, as the signed
sum of the native routed integrals of the matchings: the `t`-form of
`coefficientRgReferenceOrderedSymbol_eq_routedIntegrals_of_shellControl`, with the leaves the
symbols of the input kernels. -/
theorem coefficientRgOrderedSymbol_eq_latticeRoutedSumT
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
    {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
    (i : W.weights × DressedSourceParameter s.val b₀)
    (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q t : ℕ} (ht : 0 < t) (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (heven : ∀ v, Even (A.words v).length)
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel (packet7C3SelectedChart B i).shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hu : JetPhysicalCarrier (packet7C3SelectedChart B i).shell.p
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j) α u)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j) :
    let D := packet7C3SelectedChart B i
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun k => (c (Fin.cast (hd v).symm k)).1)
    coefficientRgOrderedSymbolT ht
        (jetKernelOneStepNormalizedContraction A g.value (jetKernelOneStepMaskedInput A M K)) α u =
      A.wickSign * latticeRoutedSumT D z j ht A α u d hd
        (fun v β p => (K v).symbol (d v + 1) β p) mask := by
  intro D g M
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [coefficientRgOrderedSymbolT_succ, coefficientRgReferenceOrderedSymbol_eq_routedIntegrals_of_shellControl D z j hz A heven α u d
    hd K mask S hκ hρ hK hExact hu, latticeRoutedSumT_succ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w _ => ?_
  exact packet7C3SelectedWickRoutedIntegral_eq_native_of_leafSymbols B i z j A σ w α u d hd K mask
    (fun v β p => (K v).symbol (d v + 1) β p) huA (fun _ _ _ _ _ _ => rfl)

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
public import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # Conservation of the moving source character by the native shell -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- At the complex coupling of the receiving shell, the native marked
transfer vanishes on a retained coordinate outside the input character. -/
theorem selectedNativeReceivingTransfer_coord_eq_zero_of_nonconserving
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (j : ℕ) (T : ℝ) (n : ℤ × ℤ)
        (x : Alg (irDim c L)),
        (∀ z, nativeOrdinaryTranslate c L T z x = finiteWindowTransferCharacter T z n • x) →
        ∀ u : Finset (Fin (4*irDim c L)), (∀ l ∈ u, InPhiBlock l) →
        (∃ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) ≠
          finiteWindowTransferCharacter T z n) →
        (basis _).coord u (nativeReceivingTransfer D g L j x) = 0 := by
  obtain ⟨d, hd, hEquiv⟩ := selectedReceivingTransfer_translate P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c L hL hSize j T n x hChar u hu ⟨z, hz⟩
  let y := nativeReceivingTransfer D g L j x
  have hY : nativeOrdinaryTranslate c L T z y = finiteWindowTransferCharacter T z n • y := by
    dsimp only [y]
    rw [hEquiv i g hg L hL hSize j T z x, hChar z, map_smul]
  have hPhase (l) (hl : l ∈ u) :
      nativeCenteredRetainedTranslation c L T z l = translationWeights c L T z l := by
    obtain ⟨k,p,rfl⟩ | ⟨k,p,rfl⟩ := phi_or_xi l
    · rw [nativeCenteredRetainedTranslation_phiIdx, translationWeights, chargeWeight_phi]
      cases p
      · simp [translationPhase, ← Complex.exp_neg, referenceDensityTorusRawFourierPhase]
        ring_nf
      · rfl
    · exact (notInPhi k p (hu _ hl)).elim
  have h := congrArg ((basis _).coord u) hY
  simp only [nativeOrdinaryTranslate, Module.Basis.coord_apply, repr_torus, map_smul,
    smul_eq_mul, Finsupp.smul_apply] at h
  rw [Finset.prod_congr rfl hPhase] at hz
  change (basis _).repr y u = 0
  by_contra hne
  exact hz (mul_right_cancel₀ hne h)

/-- On a retained coordinate with mismatched transfer, the actual
native successor and every word in its moving coefficient family
have zero read. -/
theorem selectedNativeReceivingTransfer_hasSum_of_nonconserving
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L → ∀ (j : ℕ) (n : ℤ × ℤ)
        (x : Alg (irDim c L)),
        (∀ z, nativeOrdinaryTranslate c L (c/2*L) z x =
          finiteWindowTransferCharacter (c/2*L) z n • x) →
        ∀ (u : Finset (Fin (4*irDim c L))), (∀ l ∈ u, InPhiBlock l) →
        (∃ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L (c/2*L) z l) ≠
          finiteWindowTransferCharacter (c/2*L) z n) →
        ∀ {I : Type*} (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2))
          (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
        let window : Window := ⟨D, L, hL, 0⟩
        HasSum (fun l => (basis _).coord u (finiteWindowTransferWord
          window (β l) (dirs l) (fun _ => n) (U l)))
          ((basis _).coord u (nativeReceivingTransfer D g L j x)) := by
  obtain ⟨d, hd, hZero⟩ := selectedNativeReceivingTransfer_coord_eq_zero_of_nonconserving P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c L hL hSize j n x hx u hu hMismatch I f hf β dirs U _ window
  rw [hZero i g hg L hL hSize j (c/2*L) n x hx u hu hMismatch]
  refine hasSum_zero.congr_fun fun l => ?_
  apply finiteWindowTransferWord_coord_eq_zero_of_nonconserving window (hf l) (β l)
    (dirs l) (fun _ : Fin 1 => n) (U l) u
  simpa only [Fin.prod_univ_one] using hMismatch

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

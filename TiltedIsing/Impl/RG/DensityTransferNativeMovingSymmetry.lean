-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeCharacter
public import TiltedIsing.Impl.RG.DensityTransferUnit
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # Parity and the prescribed character of a native moving marked row -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A moving source unit consists of pairs of odd generators. -/
theorem parityMap_nativeSourceUnitAtTransfer (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) (n : ℤ × ℤ) :
    parityMap _ (nativeSourceUnitAtTransfer D g w L j n) = nativeSourceUnitAtTransfer D g w L j n := by
  simp only [nativeSourceUnitAtTransfer, map_smul, map_sum, map_mul, parityMap_phiMode, neg_mul_neg]

/-- The native transfer followed by the zero-transfer probe subtraction
preserves parity and the assigned periodic character of each fibre. -/
theorem selectedNativeMovingRemainder_even_and_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ c/2*L →
      ∀ (j : ℕ) (w : ℤˣ) (X : (ℤ × ℤ) → Alg (irDim c L)),
      let T := c/2*L
      let τ := nativeReceivingTransfer D g L j
      let p := nativeOutgoingProbe D g w L (j+1) (τ (X 0))
      let Y n := τ (X n) - p • nativeSourceUnitAtTransfer D g w L (j+1) n
      (∀ n, parityMap _ (X n) = X n) →
      (∀ n z, nativeOrdinaryTranslate c L T z (X n) = finiteWindowTransferCharacter T z n • X n) →
      (∀ n, parityMap _ (Y n) = Y n) ∧
      (∀ n z, nativeOrdinaryTranslate c L T z (Y n) = finiteWindowTransferCharacter T z n • Y n) := by
  obtain ⟨δ, hδ, hTransfer⟩ := selectedReceivingTransfer_translate P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg D c L hL hSide j w X T τ p Y hEven hChar
  constructor
  · intro n
    dsimp only [Y, τ]
    rw [map_sub, map_smul, parityMap_nativeReceivingTransfer D g L j (hEven n),
      parityMap_nativeSourceUnitAtTransfer]
  · intro n z
    dsimp only [Y, τ]
    rw [map_sub, map_smul, hTransfer i g hg L hL hSide j T z (X n), hChar n, map_smul,
      nativeOrdinaryTranslate_nativeSourceUnitAtTransfer]
    change _ = finiteWindowTransferCharacter T z n • _
    rw [smul_sub, smul_comm p]
    rfl

private theorem nativeMovingMarked_even_and_translate_of_support
    (window : Window) {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ v, Even (f v))
    (β : ∀ v, Fin (f v) → Bool × Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation] (q : Fin m → ℤ × ℤ)
    (X : Alg (irDim (packet7InitialRadius window.D) window.L)) :
    let c := packet7InitialRadius window.D
    let L := window.L
    let T := c/2*L
    let F v := finiteWindowTransferWord window (β v) (dirs v) q (U v)
    (∀ v u, (¬∀ k ∈ u, InPhiBlock k) → (basis _).coord u (F v) = 0) →
    (∀ u, (∀ v, (basis _).coord u (F v) = 0) → (basis _).coord u X = 0) →
    parityMap _ X = X ∧
      ∀ z, nativeOrdinaryTranslate c L T z X = (∏ l, finiteWindowTransferCharacter T z (q l)) • X := by
  classical
  intro c L T F hPhi hZero
  let b := basis (irDim c L)
  constructor
  · apply b.ext_elem
    intro u
    have hParity : (b.coord u).comp (parityMap _).toLinearMap = ((-1 : ℂ)^u.card) • b.coord u := by
      apply b.ext
      intro v
      simp only [b, LinearMap.comp_apply, AlgHom.toLinearMap_apply, parityMap_basis,
        map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases h : v = u <;> simp [Finsupp.single_apply, h]
    have h := DFunLike.congr_fun hParity X
    change b.repr (parityMap _ X) u = _ at h
    rw [h]
    by_cases hEven : Even u.card
    · simp only [LinearMap.smul_apply, hEven.neg_one_pow, one_smul, Module.Basis.coord_apply]
    · have hX := hZero u fun v => finiteWindowTransferWord_coord_eq_zero_of_card_ne
        window (β v) (dirs v) q (U v) u (fun eq => hEven (eq ▸ hf v))
      change ((-1 : ℂ)^u.card) * b.coord u X = b.coord u X
      rw [hX, mul_zero]
  · intro z
    apply b.ext_elem
    intro u
    change b.repr (nativeOrdinaryTranslate c L T z X) u =
      b.repr ((∏ l, finiteWindowTransferCharacter T z (q l)) • X) u
    simp only [b, nativeOrdinaryTranslate, repr_torus, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hAll : ∀ k ∈ u, InPhiBlock k
    · have hPhase (l) (hl : l ∈ u) :
          nativeCenteredRetainedTranslation c L T z l = translationWeights c L T z l := by
        obtain ⟨k,p,rfl⟩ | ⟨k,p,rfl⟩ := phi_or_xi l
        · rw [nativeCenteredRetainedTranslation_phiIdx, translationWeights, chargeWeight_phi]
          cases p
          · simp [translationPhase, ← Complex.exp_neg, referenceDensityTorusRawFourierPhase]
            ring_nf
          · rfl
        · exact (notInPhi k p (hAll _ hl)).elim
      rw [← Finset.prod_congr rfl hPhase]
      by_cases hConserve : (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
          ∏ l, finiteWindowTransferCharacter T z (q l)
      · rw [hConserve]
      · have hX := hZero u fun v => finiteWindowTransferWord_coord_eq_zero_of_nonconserving window
          (hf v) (β v) (dirs v) q (U v) u ⟨z, hConserve⟩
        change (basis (irDim c L)).repr X u = 0 at hX
        rw [hX, mul_zero, mul_zero]
    · have hX := hZero u fun v => hPhi v u hAll
      change (basis (irDim c L)).repr X u = 0 at hX
      rw [hX, mul_zero, mul_zero]

/-- Full signed receiving reads determine both symmetries of the
moving marked insertion. The support condition concerns only
coordinates that contain a fluctuation generator. -/
theorem nativeMovingMarked_even_and_translate_of_fullReads
    (window : Window) {I : Type*} (f : I → ℕ) (hf : ∀ v, Even (f v))
    (β : ∀ v, Fin (f v) → Bool × Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation] (n : ℤ × ℤ)
    (X : Alg (irDim (packet7InitialRadius window.D) window.L)) :
    let c := packet7InitialRadius window.D
    let L := window.L
    let T := c/2*L
    let F v := finiteWindowTransferWord window (β v) (dirs v) (fun _ => n) (U v)
    (∀ v u, (¬∀ k ∈ u, InPhiBlock k) → (basis _).coord u (F v) = 0) →
    (∀ u, HasSum (fun v => (basis _).coord u (F v)) ((basis _).coord u X)) →
    parityMap _ X = X ∧
      ∀ z, nativeOrdinaryTranslate c L T z X = finiteWindowTransferCharacter T z n • X := by
  intro c L T F hPhi hRead
  simpa only [Fin.prod_univ_one] using
    nativeMovingMarked_even_and_translate_of_support window f hf β dirs U (fun _ : Fin 1 => n) X
      hPhi (fun u h => (hRead u).unique (hasSum_zero.congr_fun h))

/-- A masked signed read keeps the product of the ordered transfer
characters, and the parity, on the projected mark. -/
theorem nativeMovingMarked_even_and_translate_of_maskedReads
    (window : Window) {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ v, Even (f v))
    (β : ∀ v, Fin (f v) → Bool × Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation] (q : Fin m → ℤ × ℤ) (j : ℕ)
    (X : Alg (irDim (packet7InitialRadius window.D) window.L)) :
    let c := packet7InitialRadius window.D
    let L := window.L
    let T := c/2*L
    let Q := nativeReceivingLowModeProjection c L j
    let F v := finiteWindowTransferWord window (β v) (dirs v) q (U v)
    (∀ u, HasSum (fun v => (basis _).coord u (Q (F v))) ((basis _).coord u (Q X))) →
    parityMap _ (Q X) = Q X ∧
      ∀ z, nativeOrdinaryTranslate c L T z (Q X) =
        (∏ l, finiteWindowTransferCharacter T z (q l)) • Q X := by
  intro c L T Q F hRead
  refine nativeMovingMarked_even_and_translate_of_support window f hf β dirs U q (Q X)
    (fun v u hu => finiteWindowTransferWord_coord_eq_zero_of_not_all_phi window
      (β v) (dirs v) q (U v) u hu) ?_
  intro u hu
  obtain ⟨a, _, hQ⟩ := coord_receivingProjection c L j u
  refine (hRead u).unique (hasSum_zero.congr_fun fun v => ?_)
  change (basis _).coord u (Q (F v)) = 0
  rw [hQ, hu v, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

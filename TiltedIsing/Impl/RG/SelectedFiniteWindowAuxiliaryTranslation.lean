-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedPrepared
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import TiltedIsing.Impl.Reference.PositionWordSupport
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite

/-! # Translation conservation of the auxiliary ordinary history -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TwoRun

private theorem auxiliarySeed_translate (w : Window) (hL : 1 ≤ w.L) (g B : ℝ) (hB : 0 < B)
    (x : ℝ × ℝ) :
    let c := packet7InitialRadius w.D
    nativeOrdinaryTranslate c B (c/2*B) x (seed w g B) = seed w g B := by
  classical
  intro c
  let s := c/2
  let T := s*B
  have hs : 0 < s := packet7InitialRadius_half_pos w.D
  let hT : Fact (0 < T) := ⟨mul_pos hs hB⟩
  apply (basis (irDim c B)).ext_elem
  intro u
  change (basis _).repr (torus (translationWeights c B T x) (seed w g B)) u =
    (basis _).repr (seed w g B) u
  rw [repr_torus]
  by_cases hχ : (∏ l ∈ u, translationWeights c B T x l) = 1
  · rw [hχ, one_mul]
  have hu : u.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.prod_empty] at hχ
    exact hχ rfl
  have hZero (r : ℕ) : seedCoeff w B r u = 0 := by
    by_cases he : Even u.card
    · by_cases hPhi : ∀ l ∈ u, InPhiBlock l
      · have hChar (l : Fin (4*irDim c B)) (hl : l ∈ u) :
            nativeCenteredRetainedTranslation c B T x l = translationWeights c B T x l := by
          obtain ⟨i,p,rfl⟩ | ⟨i,p,rfl⟩ := phi_or_xi l
          · rw [nativeCenteredRetainedTranslation_phiIdx, translationWeights, chargeWeight_phi]
            cases p
            · simp [translationPhase, ← Complex.exp_neg, referenceDensityTorusRawFourierPhase]
              ring_nf
            · rfl
          · exact (notInPhi i p (hPhi _ hl)).elim
        let o : Slots u.card 0 := .inl ⟨0,Finset.card_pos.mpr hu⟩
        let hSlots : Nonempty (Slots u.card 0) := ⟨o⟩
        have hWeight (y : Pos u.card 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • y) = 1 := by
          simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
        have hFinite (β : Fin u.card → Bool × Bool) :
            IsFiniteMeasure (lift w r Fin.elim0 β o).plane.variation := by
          have h := finiteWindowLift_planarSteinerMass_lt_top w r hL he 0 0 Fin.elim0 β o
          simp only [hWeight, lintegral_one] at h
          exact ⟨h⟩
        apply finiteWindow_seedCoeff_eq_zero_of_nonneutral w B s hB hs r u hu he hFinite (s⁻¹ • x)
        rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
        exact fun h => hχ ((Finset.prod_congr rfl hChar).symm.trans h)
      · rw [finiteWindow_seedCoeff_eq_nativePairedWords w hL B s hB hs 1 one_ne_zero r u hu he]
        apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro β _
        rw [nativeSuccessorPairedJetCoord_eq_zero_of_not_all_phi c B T 1 u hPhi β, mul_zero]
    · exact finiteWindowSeedCoeff_eq_zero_of_odd w B r u (Nat.not_even_iff_odd.mp he)
  have hCoord : (basis _).repr (seed w g B) u = 0 := by
    have hRead : (basis _).repr (seed w g B) u =
        ∑' r, (g : ℂ)^r * seedCoeff w B r u := by
      simp [seed, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hRead]
    simp only [hZero, mul_zero, tsum_zero]
  rw [hCoord, mul_zero]

/-- The auxiliary ordinary potential is translation invariant at every
depth. The cutoff-dependent seed and the later ratios belong to the same
physical window throughout the auxiliary history. -/
theorem finiteWindowOrdinary_translate (w : Window) (hL : 1 ≤ w.L) (g B : ℝ) (hB : 0 < B)
    (j : ℕ) (x : ℝ × ℝ) :
    let c := packet7InitialRadius w.D
    nativeOrdinaryTranslate c B (c/2*B) x (ordinary w g j B) = ordinary w g j B := by
  intro c
  let T := c/2*B
  let P := packet7C3Parameters w.D
  induction j with
  | zero => exact auxiliarySeed_translate w hL g B hB x
  | succ j ih =>
    change nativeOrdinaryTranslate c B T x (logNormalized (partialWick
      (P.shellCovariance c B j (zAt w g j)) (expTrunc (substitute
        (gmt20NativeShellInput P c B (zAt w g j) (ordinary w g j B)))))) = _
    rw [nativeOrdinaryTranslate_log, nativeOrdinaryTranslate_integral,
      nativeOrdinaryTranslate_shellInput_of_fixed P c B T x (zAt w g j) _ ih]
    rfl

/-- At positive depth the auxiliary masked read on conserving coordinates
extends to every coordinate. The empty coordinate uses the scalar-zero
guard of the normalized auxiliary potential. -/
theorem finiteWindowAuxiliaryOrdinaryPrepared_hasSum_of_conserving
    (w : Window) (hL : 1 ≤ w.L) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (hScalar : scalarPart (ordinary w g (j+1) B) = 0)
    {I : Type*} (f : I → ℕ) (he : ∀ i, Even (f i)) (hf : ∀ i, 0 < f i)
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VM (f i) 0) [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let Q := nativeReceivingLowModeProjection c B (j+1)
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c B
      (zAt w g (j+1)) (ordinary w g (j+1) B)
    let read (u : Finset (Fin (4*irDim c B))) := (basis (irDim c B)).coord u
    let word (i : I) := finiteWindowTransferWord aux (β i) (dirs i) Fin.elim0 (U i)
    (∀ u, u.Nonempty → (∀ Y, read u (Q Y) = read u Y) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
      HasSum (fun i => read u (word i)) (read u (Q X))) →
    ∀ u, HasSum (fun i => read u (Q (word i))) (read u (Q X)) := by
  classical
  intro c T aux Q X read word hRead u
  obtain ⟨a, hCase, hMask⟩ := coord_receivingProjection c B (j+1) u
  rcases hCase with hZero | hOne
  · have hQ (A : Alg (irDim c B)) : read u (Q A) = 0 :=
      (hMask A).trans (by rw [hZero, zero_mul])
    simp only [hQ]
    exact hasSum_zero
  have hKeep (A : Alg (irDim c B)) : read u (Q A) = read u A :=
    (hMask A).trans (by rw [hOne, one_mul])
  have hZero (hX : read u X = 0) (hRows : ∀ i, read u (word i) = 0) :
      HasSum (fun i => read u (Q (word i))) (read u (Q X)) := by
    simp only [hKeep, hX, hRows]
    exact hasSum_zero
  by_cases hu : u.Nonempty
  · by_cases hNeutral : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1
    · exact (hRead u hu hKeep hNeutral).congr_fun fun i => hKeep _
    by_cases hPhi : ∀ l ∈ u, InPhiBlock l
    · have hX : ∀ x, nativeOrdinaryTranslate c B T x X = X := fun x =>
        nativeOrdinaryTranslate_shellInput_of_fixed _ _ _ _ _ _ _
          (finiteWindowOrdinary_translate w hL g B hB (j+1) x)
      refine hZero (not_ne_iff.mp (fun h => hNeutral
        (nativeOrdinaryTranslate_neutral_of_coord_ne_zero c B T X hX u hPhi h))) fun i => ?_
      refine finiteWindowTransferWord_coord_eq_zero_of_nonconserving aux (he i) (β i) (dirs i)
        Fin.elim0 (U i) u ?_
      simpa only [Fin.prod_univ_zero] using not_forall.mp hNeutral
    · have hX : phiProjection _ X = X := by
        apply phiProjection_shellInput
        change phiProjection _ (logNormalized (partialWick _ _)) = logNormalized (partialWick _ _)
        rw [phiProjection_log, phiProjection_partialWick]
      exact hZero (coord_eq_zero_of_phiProjection_fixed X hX u hPhi) (fun i =>
        finiteWindowTransferWord_coord_eq_zero_of_not_all_phi aux (β i) (dirs i) Fin.elim0 (U i) u hPhi)
  · have hu₀ := Finset.not_nonempty_iff_eq_empty.mp hu
    subst u
    refine hZero ?_ fun i =>
      finiteWindowTransferWord_coord_eq_zero_of_card_ne aux (β i) (dirs i) Fin.elim0 (U i)
        ∅ (by simpa using (hf i).ne)
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _ _ hScalar

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

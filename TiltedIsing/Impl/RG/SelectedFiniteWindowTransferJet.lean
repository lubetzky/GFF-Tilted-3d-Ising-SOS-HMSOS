-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Conservation of transfer on the prepared coordinate jets -/

public section

open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private noncomputable def diagonalEquiv {m : ℕ} (s : Fin m → ℂ) (hs : ∀ i, s i ≠ 0) :
    (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t i => s i * t i
      invFun := fun t i => (s i)⁻¹ * t i
      left_inv := fun t => funext fun i => by
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ (hs i), one_mul]
      right_inv := fun t => funext fun i => by
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ (hs i), one_mul]
      map_add' := fun t u => funext fun i => mul_add _ _ _
      map_smul' := fun z t => funext fun i => by
        change s i * (z * t i) = z * (s i * t i)
        ring }

private theorem iteratedFDeriv_character {m n : ℕ} (F : (Fin m → ℂ) → ℂ)
    (s : Fin m → ℂ) (hs : ∀ i, s i ≠ 0) (a : ℂ) (ha : a ≠ 0) (σ : Fin n → Fin m)
    (h : ∀ t, a * F t = F (fun i => s i * t i)) :
    (a - ∏ l, s (σ l)) * iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1) = 0 := by
  classical
  let S := diagonalEquiv s hs
  let E : ℂ ≃L[ℂ] ℂ :=
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => a * z
        invFun := fun z => a⁻¹ * z
        left_inv := fun z => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        right_inv := fun z => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun x y => by change a * (x*y) = x*(a*y); ring })
  have hComp : E ∘ F = F ∘ S := funext h
  have hRight : iteratedFDeriv ℂ n (F ∘ S) 0 =
      (iteratedFDeriv ℂ n F 0).compContinuousLinearMap fun _ => S.toContinuousLinearMap := by
    simpa only [Set.preimage_univ, iteratedFDerivWithin_univ, map_zero] using
      S.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (Set.mem_univ (S 0)) n
  have hv (i : Fin m) : S (Pi.single i 1) = s i • Pi.single i 1 := by
    ext j
    change s j * (Pi.single i 1 : Fin m → ℂ) j = s i * (Pi.single i 1 : Fin m → ℂ) j
    by_cases hji : j = i
    · subst j
      rfl
    · simp [Pi.single_eq_of_ne hji]
  have hEq := congrArg
    (fun G => iteratedFDeriv ℂ n G 0 (fun l => Pi.single (σ l) 1)) hComp
  rw [E.iteratedFDeriv_comp_left, hRight] at hEq
  change a * iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1) =
    iteratedFDeriv ℂ n F 0 (fun l => S (Pi.single (σ l) 1)) at hEq
  simp only [hv, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul] at hEq
  rw [sub_mul, hEq, sub_self]

/-- The ordinary, singly marked and doubly marked prepared coordinate
jets all obey the same transfer law. The marked positions are an
ordered list of directions `σ` in the finite source amplitudes. -/
theorem finiteWindow_preparedCoordinateJet_transfer
    (w : Window) (g : ℝ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (q : Fin m → ℤ × ℤ)
    (σ : Fin n → Fin m) (j : ℕ) (T : ℝ) (x : ℝ × ℝ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (hu : ∀ l ∈ u, InPhiBlock l) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let F (t : Fin m → ℂ) := (basis _).coord u
      (Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e =>
          t i * if e.2.1.val - e.1.val = q i then A i e else 0) j))))
    let v := iteratedFDeriv ℂ n F 0 (fun l => Pi.single (σ l) 1)
    v ≠ 0 →
      (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q (σ l)) := by
  classical
  intro c Q F v hv
  let a := ∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l
  let s (i : Fin m) := finiteWindowTransferCharacter T x (q i)
  have he (l : Fin (4*irDim c w.L)) (hl : l ∈ u) :
      nativeCenteredRetainedTranslation c w.L T x l = Packet7R1.translationWeights c w.L T x l := by
    obtain ⟨k,p,rfl⟩ | ⟨k,p,rfl⟩ := phi_or_xi l
    · rw [nativeCenteredRetainedTranslation_phiIdx, Packet7R1.translationWeights, chargeWeight_phi]
      cases p
      · simp [Packet7R1.translationPhase, ← Complex.exp_neg, referenceDensityTorusRawFourierPhase]
        ring_nf
      · rfl
    · exact (notInPhi k p (hu _ hl)).elim
  have ha : a ≠ 0 := by
    unfold a
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl
    rw [he l hl]
    obtain ⟨k,p,rfl⟩ | ⟨k,p,rfl⟩ := phi_or_xi l
    · rw [Packet7R1.translationWeights, chargeWeight_phi]
      split <;> simp only [ne_eq, Packet7R1.translationPhase, inv_eq_zero, Complex.exp_ne_zero, not_false_eq_true]
    · exact (notInPhi k p (hu _ hl)).elim
  have hs (i : Fin m) : s i ≠ 0 := Complex.exp_ne_zero _
  have hCov (t : Fin m → ℂ) : a * F t = F (fun i => s i * t i) := by
    have h := congrArg ((basis _).coord u)
      (finiteWindow_preparedAmplitude_translate_of_fixedTransfers w g J A q t j T x hModes)
    dsimp only at h
    simp only [Module.Basis.coord_apply, nativeOrdinaryTranslate, repr_torus] at h
    simpa only [F, a, s, Finset.prod_congr rfl he, Module.Basis.coord_apply] using h
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (iteratedFDeriv_character F s hs a ha σ hCov)).resolve_right hv)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

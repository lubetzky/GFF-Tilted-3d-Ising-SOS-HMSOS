-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardDressedStep
public import TiltedIsing.Impl.Reference.C3WardSelectedOrdinaryFixedStop
import all TiltedIsing.Impl.Reference.C3WardGuardedPrefix
import TiltedIsing.Impl.Reference.C3WardShellComposition
import TiltedIsing.Impl.Reference.C3WardEven
import Mathlib.Analysis.Complex.Polynomial.Basic
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Terminal vacuum transport along the absorbed C.3 history -/

public section

namespace TiltedIsing.Impl.Reference

open Filter TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The ordinary vacuum of a two-stage Gaussian integral factors into the
first vacuum and the integral of its normalized logarithm. -/
theorem packet7C3WardIntegrateMarks_ordinary_factor_of_vacuum {m : ℕ} (C D : Fin m → ℂ)
    (V : Alg m) (A : Alg m × Alg m × Alg m) :
    let W := packet7C3IntegrateMarks C V A
    let T := packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks
    let Q := packet7C3IntegrateMarks (C+D) V A
    scalarPart W.ordinary ≠ 0 →
    scalarPart Q.ordinary = scalarPart W.ordinary * scalarPart T.ordinary := by
  intro W T Q hW
  let E := (partialWick D).comp (substitute (m := m)).toLinearMap
  have hProd : W.ordinary = (scalarPart W.ordinary) • expTrunc (logNormalized W.ordinary) := by
    rw [expTrunc_logNormalized hW, smul_smul, mul_inv_cancel₀ hW, one_smul]
  have hQ : scalarPart Q.ordinary = scalarPart (E W.ordinary) := by
    have h := packet7C3WardPartialWick_convolution_scalar C D (expTrunc V)
    have hExp : substitute (expTrunc V) = expTrunc (substitute V) := by
      simp only [expTrunc, map_sum, map_smul, map_pow]
    simpa only [Q, E, W, packet7C3IntegrateMarks, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, hExp] using h.symm
  rw [hQ]
  conv_lhs => rw [hProd]
  rw [map_smul, map_smul, smul_eq_mul]
  congr 1
  have hExp : substitute (expTrunc (logNormalized W.ordinary)) =
      expTrunc (substitute (logNormalized W.ordinary)) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  change scalarPart (partialWick D (substitute (expTrunc (logNormalized W.ordinary)))) =
    scalarPart (partialWick D (expTrunc (substitute (logNormalized W.ordinary))))
  rw [hExp]

/-- Each guarded shell relates consecutive terminal vacua by its ordinary
vacuum and the kinetic determinant on the actual selected history. -/
theorem packet7C3WardTestedTerminal_vacuum_factor_of_shellGuard
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    let W := packet7C3WardAbsorbedWeight G g L j (A j)
    let T k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L k) (V k L) (A k)
    ‖z‖ < 1 → scalarPart (V j L) = 0 →
    (∀ S : Finset (Fin (4 * irDim c L)), ¬ Even S.card →
      (basis _).repr (V j L - K) S = 0 ∧ (basis _).repr (A j).1 S = 0 ∧
      (basis _).repr (A j).2.1 S = 0 ∧ (basis _).repr (A j).2.2 S = 0) →
    scalarPart W.ordinary ≠ 0 →
      scalarPart (T j).ordinary =
        (∏ i : Fin (irDim c L), (1 + z * (P.irCutoff c j (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ))) *
          scalarPart W.ordinary * scalarPart (T (j+1)).ordinary := by
  intro P c V z K A W T hz hV hEven hW
  let C := P.shellCovariance c L j z
  let D := packet7C3RetainedCovariance G L (j+1)
  let χ i := (P.irCutoff c j (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ)
  let δ := ∏ i, (1 + z * χ i)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1+z)⁻¹) (n := 2) (by decide)
  let R := torus (fun _ : Fin (4*irDim c L) => a)
  let Y := R (V j L - K)
  let B := (R (A j).1, R (A j).2.1, R (A j).2.2)
  let Q := packet7C3IntegrateMarks (C + D) Y B
  have hRescale (X : Alg (irDim c L))
      (he : ∀ S, ¬ Even S.card → (basis _).repr X S = 0) :
      rescaleEven (1+z)⁻¹ X = R X := by
    rw [← ha]
    exact packet7C3Ward_rescaleEven_eq_substitution a X he
  have hW' : W = packet7C3IntegrateMarks C Y B := by
    change packet7C3IntegrateMarks C (rescaleEven (1+z)⁻¹ (V j L-K))
      (rescaleEven (1+z)⁻¹ (A j).1, rescaleEven (1+z)⁻¹ (A j).2.1,
        rescaleEven (1+z)⁻¹ (A j).2.2) = _
    rw [hRescale _ (fun S h => (hEven S h).1),
      hRescale _ (fun S h => (hEven S h).2.1),
      hRescale _ (fun S h => (hEven S h).2.2.1),
      hRescale _ (fun S h => (hEven S h).2.2.2)]
  have hTNext : T (j+1) = packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks := by
    change packet7C3IntegrateMarks D (V (j+1) L) (A (j+1)) =
      packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks
    rw [packet7C3WardAbsorbedWeight_ordinary G g L j (A j)]
    rfl
  have hMoment (X : Alg (irDim c L)) :
      scalarPart (partialWick (packet7C3RetainedCovariance G L j)
        (expTrunc (substitute (V j L)) * substitute X)) =
        δ * scalarPart (partialWick (C+D) (expTrunc (substitute Y) * substitute (R X))) :=
    packet7C3WardDressedMoment_eq_of_fieldSubstitution G L hL j z a hz ha (V j L) X hV
  have h₀ : scalarPart (T j).ordinary = δ * scalarPart Q.ordinary := by
    simpa only [T, Q, packet7C3IntegrateMarks, map_one, mul_one] using hMoment 1
  have hFactor := packet7C3WardIntegrateMarks_ordinary_factor_of_vacuum C D Y B
  change scalarPart (T j).ordinary = δ * scalarPart W.ordinary * scalarPart (T (j+1)).ordinary
  calc
    _ = δ * scalarPart Q.ordinary := h₀
    _ = _ := by
      rw [hTNext, hW']
      rw [hW'] at hW
      rw [hFactor hW, mul_assoc]

/-- On the actual selected history, one initial retained vacuum and the
shell guards propagate the terminal vacuum through the entire fixed
prefix. The ordinary UV vacuum sets the initial scalar to zero. -/
theorem packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (H : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    let z k := P.scalarRatio (limitLocalValues c (V k))
    let W k := packet7C3WardAbsorbedWeight G g L k (A k)
    let T k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L k) (V k L) (A k)
    (∀ᶠ N : ℤ in atTop,
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    scalarPart (T 0).ordinary ≠ 0 →
    (∀ k < H, ‖z k‖ < 1 ∧ scalarPart (W k).ordinary ≠ 0) →
    Packet7C3WardRetainedGuards G g L ω₁ ω₂ a₁ a₂ H := by
  intro P c V A z W T hUv hStart hShell
  have hV (j : ℕ) (hj : j ≤ H) : scalarPart (V j L) = 0 := by
    cases j with
    | zero => exact wardRestart_scalar_zero_of_uvGuard P packet7C3UVProfile c packet7Gaussian g L hUv
    | succ j =>
      have hOrd := packet7C3WardAbsorbedWeight_ordinary G g L j (A j)
      exact (congrArg scalarPart hOrd).symm.trans (scalarPart_logNormalized (hShell j (by omega)).2)
  have hTerm (j : ℕ) (hj : j ≤ H) : scalarPart (T j).ordinary ≠ 0 := by
    induction j with
    | zero => exact hStart
    | succ j ih =>
      have hj' : j < H := by omega
      have hFactor := packet7C3WardTestedTerminal_vacuum_factor_of_shellGuard G g L hL ω₁ ω₂ a₁ a₂ j
        (hShell j hj').1 (hV j hj'.le) (packet7C3WardEvenIncomings G g L ω₁ ω₂ a₁ a₂ j)
        (hShell j hj').2
      intro hz
      rw [show scalarPart (T (j+1)).ordinary = 0 from hz, mul_zero] at hFactor
      exact (ih hj'.le) hFactor
  exact ⟨hShell, hTerm⟩

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardUVTransferSum
import all TiltedIsing.Impl.RG.SelectedFiniteWindowExteriorConservation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.PlaneCovarianceEntry

public section

open Finset
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.Reference.Packet7R1

open TwoBlock GMT20Parameters Packet3
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

private theorem wardMarkedWeight_translate
    {m : ℕ} (U : Alg m →ₐ[ℂ] Alg m) (W : Packet7C3MarkedWeight m) (a b : ℂ)
    (hScalar : ∀ Y, scalarPart (U Y) = scalarPart Y) :
    U W.ordinary = W.ordinary → U W.left = a • W.left →
    U W.right = b • W.right → U W.mixed = (a*b) • W.mixed →
    U W.normalizedMarks.1 = a • W.normalizedMarks.1 ∧
      U W.normalizedMarks.2.1 = b • W.normalizedMarks.2.1 ∧
      U W.normalizedMarks.2.2 = (a*b) • W.normalizedMarks.2.2 ∧
      U W.mixedLog = (a*b) • W.mixedLog := by
  intro hW hL hR hM
  let s := scalarPart W.ordinary
  let I := s⁻¹ • ∑ k ∈ range (4 * m + 1), (1 - s⁻¹ • W.ordinary) ^ k
  let F := LinearMap.mulLeft ℂ I
  let Z := LinearMap.id - (Algebra.linearMap ℂ (Alg m)).comp scalarPart
  have hI : U I = I := by simp only [I, map_smul, map_sum, map_pow, map_sub, map_one, hW]
  have hF (Y : Alg m) : U (F Y) = F (U Y) := by
    simp only [F, LinearMap.mulLeft_apply, map_mul, hI]
  have hZ (Y : Alg m) : U (Z Y) = Z (U Y) := by
    simp only [Z, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      Algebra.linearMap_apply, map_sub, AlgHom.commutes, hScalar]
  have hLog : U W.mixedLog = (a*b) • W.mixedLog := by
    change U (F W.mixed - F W.left * F W.right) = (a*b) • (F W.mixed - F W.left * F W.right)
    rw [map_sub, map_mul, hF, hF, hF, hM, hL, hR]
    simp only [map_smul, smul_mul_smul_comm, smul_sub]
  change U (Z (F W.left)) = a • Z (F W.left) ∧ U (Z (F W.right)) = b • Z (F W.right) ∧
    U (Z W.mixedLog) = (a*b) • Z W.mixedLog ∧ _
  simp only [hZ, hF, hL, hR, hLog, map_smul, and_self]

private theorem wardTestedDensity_single_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L T : ℝ) (N : ℤ)
    (w : ℤˣ) (p : ℤ × ℤ) (x : ℝ × ℝ) :
    let b := gmt20NativeUVRadius N
    let ρ := packet7C3WardTestedDensity D g L N w (Pi.single p 1)
    nativeOrdinaryTranslate b L T x ρ = finiteWindowTransferCharacter T x p • ρ := by
  classical
  intro b ρ
  have hMode :
      nativeOrdinaryTranslate b L T x (packet7C3WardDensityMode D L N w p) =
        finiteWindowTransferCharacter T x p • packet7C3WardDensityMode D L N w p := by
    unfold packet7C3WardDensityMode
    dsimp only
    simp only [map_smul, map_sum, Finset.smul_sum, smul_comm (finiteWindowTransferCharacter T x p)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rw [map_mul, nativeOrdinaryTranslate_phiMode, nativeOrdinaryTranslate_phiMode]
      simp only [Bool.false_eq_true, ite_false, ite_true, smul_mul_smul_comm]
      rw [← transferCharacter_eq_phase, h.1]
    · simp only [map_zero, smul_zero]
  unfold ρ packet7C3WardTestedDensity
  simp only [map_smul, map_sum, Finset.smul_sum, smul_comm (finiteWindowTransferCharacter T x p)]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q = p
  · subst q
    rw [hMode]
  · simp only [Pi.single_eq_of_ne h, zero_smul, smul_zero]

/-- At a finite UV cutoff, the normalized single marks carry their
ordered source characters and the normalized joint mark carries their product. -/
theorem wardUVNormalizedMarks_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L T : ℝ) (hL : 0 < L)
    (N : ℤ) (hb : packet7InitialRadius D ≤ gmt20NativeUVRadius N)
    (w₁ w₂ : ℤˣ) (p q : ℤ × ℤ) (x : ℝ × ℝ) :
    let c := packet7InitialRadius D
    let U := nativeOrdinaryTranslate c L T x
    let a := finiteWindowTransferCharacter T x p
    let b := finiteWindowTransferCharacter T x q
    let W := packet7C3WardUVWeight D g L N w₁ w₂ (Pi.single p 1) (Pi.single q 1)
    U W.normalizedMarks.1 = a • W.normalizedMarks.1 ∧
      U W.normalizedMarks.2.1 = b • W.normalizedMarks.2.1 ∧
      U W.normalizedMarks.2.2 = (a*b) • W.normalizedMarks.2.2 := by
  intro c U a b W
  let P := packet7C3Parameters D
  let B := gmt20NativeUVRadius N
  let A := nativeOrdinaryTranslate B L T x
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
  let F (Y : Alg (irDim B L)) := gmt20NativeRestrictModes B c L (partialWick C Y)
  have hc : 0 < c := packet7InitialRadius_pos D
  have hsub : irModes c L ⊆ irModes B L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hb.trans (le_planeNorm_of_not_mem_irModes
      (hc.trans_le hb) hL hm))) (Finset.mem_filter.mp hn).2
  have hF Y : U (F Y) = F (A Y) := by
    simp only [U, F, A, nativeOrdinaryTranslate_restrict B c L T x hsub, translate_partialWick]
  have hV : A (expTrunc (substitute V)) = expTrunc (substitute V) := by
    change nativeOrdinaryTranslate (gmt20NativeUVRadius N) L T x (expTrunc (substitute V)) = _
    rw [translate_expTrunc_substitute, nativeOrdinaryTranslate_vertex P packet7C3UVProfile
      packet7Gaussian g L T x N]
  have h₁ := wardTestedDensity_single_translate D g L T N w₁ p x
  have h₂ := wardTestedDensity_single_translate D g L T N w₂ q x
  dsimp only at h₁ h₂
  have hW : U W.ordinary = W.ordinary := by
    change U (F (expTrunc (substitute V))) = F (expTrunc (substitute V))
    rw [hF, hV]
  let S := expTrunc (substitute V)
  let X := substitute (packet7C3WardTestedDensity D g L N w₁ (Pi.single p 1))
  let Y := substitute (packet7C3WardTestedDensity D g L N w₂ (Pi.single q 1))
  have hX : A X = a • X := by
    change nativeOrdinaryTranslate (gmt20NativeUVRadius N) L T x (substitute _) = _
    rw [translate_substitute, h₁, map_smul]
  have hY : A Y = b • Y := by
    change nativeOrdinaryTranslate (gmt20NativeUVRadius N) L T x (substitute _) = _
    rw [translate_substitute, h₂, map_smul]
  have hL₁ : U W.left = a • W.left := by
    change U (F (S*X)) = a • F (S*X)
    rw [hF, map_mul A, hV, hX, mul_smul_comm]
    simp only [F, S, map_smul]
  have hL₂ : U W.right = b • W.right := by
    change U (F (S*Y)) = b • F (S*Y)
    rw [hF, map_mul A, hV, hY, mul_smul_comm]
    simp only [F, S, map_smul]
  have hM : U W.mixed = (a*b) • W.mixed := by
    change U (F (S*X*Y)) = (a*b) • F (S*X*Y)
    rw [hF, map_mul A, map_mul A, show A S = S from hV, hX, hY,
      show S * (a • X) = a • (S * X) from mul_smul_comm a S X, smul_mul_smul_comm]
    simp only [F, map_smul]
  obtain ⟨h₁, h₂, h₃, _⟩ := wardMarkedWeight_translate U W a b (scalar_translate c L T x) hW hL₁ hL₂ hM
  exact ⟨h₁, h₂, h₃⟩

private theorem wardAbsorbedWeight_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L T : ℝ) (j : ℕ) (x : ℝ × ℝ)
    (A : Alg (irDim (packet7InitialRadius D) L) × Alg (irDim (packet7InitialRadius D) L) ×
      Alg (irDim (packet7InitialRadius D) L)) (a b : ℂ) :
    let c := packet7InitialRadius D
    let U := nativeOrdinaryTranslate c L T x
    let W := packet7C3WardAbsorbedWeight D g L j A
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
    let z := P.scalarRatio (limitLocalValues c V)
    let X := gmt20NativeShellInput P c L z (V L)
    U X = X → U A.1 = a • A.1 → U A.2.1 = b • A.2.1 → U A.2.2 = (a*b) • A.2.2 →
    U W.normalizedMarks.1 = a • W.normalizedMarks.1 ∧
      U W.normalizedMarks.2.1 = b • W.normalizedMarks.2.1 ∧
      U W.normalizedMarks.2.2 = (a*b) • W.normalizedMarks.2.2 ∧
      U W.mixedLog = (a*b) • W.mixedLog := by
  intro c U W P V z X hX h₁ h₂ h₃
  let C := P.shellCovariance c L j z
  let S := expTrunc (substitute X)
  let Y := substitute (rescaleEven (1+z)⁻¹ A.1)
  let Z := substitute (rescaleEven (1+z)⁻¹ A.2.1)
  let J := substitute (rescaleEven (1+z)⁻¹ A.2.2)
  have hS : U S = S := by
    change nativeOrdinaryTranslate c L T x (expTrunc (substitute X)) = _
    rw [translate_expTrunc_substitute, show nativeOrdinaryTranslate c L T x X = X from hX]
  have hPrep (M : Alg (irDim c L)) (k : ℂ) (hM : U M = k • M) :
      U (substitute (rescaleEven (1+z)⁻¹ M)) = k • substitute (rescaleEven (1+z)⁻¹ M) := by
    change nativeOrdinaryTranslate c L T x _ = _
    rw [translate_substitute, translate_rescale, show nativeOrdinaryTranslate c L T x M = k • M from hM]
    simp only [map_smul]
  have hW : U W.ordinary = W.ordinary := by
    change nativeOrdinaryTranslate c L T x (partialWick C S) = _
    rw [translate_partialWick, show nativeOrdinaryTranslate c L T x S = S from hS]
    rfl
  have hLeft : U W.left = a • W.left := by
    change nativeOrdinaryTranslate c L T x (partialWick C (S*Y)) = a • partialWick C (S*Y)
    rw [translate_partialWick, map_mul, show nativeOrdinaryTranslate c L T x S = S from hS,
      show nativeOrdinaryTranslate c L T x Y = a • Y from hPrep A.1 a h₁, mul_smul_comm, map_smul]
  have hRight : U W.right = b • W.right := by
    change nativeOrdinaryTranslate c L T x (partialWick C (S*Z)) = b • partialWick C (S*Z)
    rw [translate_partialWick, map_mul, show nativeOrdinaryTranslate c L T x S = S from hS,
      show nativeOrdinaryTranslate c L T x Z = b • Z from hPrep A.2.1 b h₂, mul_smul_comm, map_smul]
  have hMixed : U W.mixed = (a*b) • W.mixed := by
    change nativeOrdinaryTranslate c L T x (partialWick C (S*(J+Y*Z))) =
      (a*b) • partialWick C (S*(J+Y*Z))
    rw [translate_partialWick, map_mul (nativeOrdinaryTranslate c L T x),
      map_add (nativeOrdinaryTranslate c L T x), map_mul (nativeOrdinaryTranslate c L T x),
      show nativeOrdinaryTranslate c L T x S = S from hS,
      show nativeOrdinaryTranslate c L T x Y = a • Y from hPrep A.1 a h₁,
      show nativeOrdinaryTranslate c L T x Z = b • Z from hPrep A.2.1 b h₂,
      show nativeOrdinaryTranslate c L T x J = (a*b) • J from hPrep A.2.2 (a*b) h₃,
      smul_mul_smul_comm, ← smul_add, mul_smul_comm, map_smul]
  exact wardMarkedWeight_translate U W a b (scalar_translate c L T x) hW hLeft hRight hMixed

/-- The absorbed shell retains the product of the two ordered source
characters when the cutoff-limit seed carries the corresponding characters. -/
theorem wardAbsorbedSingleton_translate_of_seed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L T : ℝ)
    (w₁ w₂ : ℤˣ) (p q : ℤ × ℤ) (j : ℕ) (x : ℝ × ℝ) :
    let c := packet7InitialRadius D
    let U := nativeOrdinaryTranslate c L T x
    let a := finiteWindowTransferCharacter T x p
    let b := finiteWindowTransferCharacter T x q
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ (Pi.single p 1) (Pi.single q 1)
    let P := packet7C3Parameters D
    let V k := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g k
    (∀ k z, U (gmt20NativeShellInput P c L z (V k L)) = gmt20NativeShellInput P c L z (V k L)) →
    (U (A 0).1 = a • (A 0).1 ∧ U (A 0).2.1 = b • (A 0).2.1 ∧
      U (A 0).2.2 = (a*b) • (A 0).2.2) →
    let Z := (packet7C3WardAbsorbedWeight D g L j (A j)).mixedLog
    U Z = (a*b) • Z := by
  intro c U a b A P V hOrd hZero Z
  have hStep k (h₁ : U (A k).1 = a • (A k).1) (h₂ : U (A k).2.1 = b • (A k).2.1)
      (h₃ : U (A k).2.2 = (a*b) • (A k).2.2) :=
    wardAbsorbedWeight_translate D g L T k x (A k) a b (hOrd k _) h₁ h₂ h₃
  have hMarks k : U (A k).1 = a • (A k).1 ∧ U (A k).2.1 = b • (A k).2.1 ∧
      U (A k).2.2 = (a*b) • (A k).2.2 := by
    induction k with
    | zero => exact hZero
    | succ k ih =>
      obtain ⟨h₁,h₂,h₃,_⟩ := hStep k ih.1 ih.2.1 ih.2.2
      exact ⟨h₁,h₂,h₃⟩
  exact (hStep j (hMarks j).1 (hMarks j).2.1 (hMarks j).2.2).2.2.2

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRepair
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# Finite-cutoff analyticity of the UV scalar

Prove the finite-cutoff logarithmic bridge at the concrete objects. The
argument tracks the finitely many Grassmann-basis coordinates, so it does not assume a normed
structure on the finite exterior algebra.
-/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51

noncomputable section

private def packet8UVCoordsAnalytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} (f : X → Alg m) (z : X) : Prop :=
  ∀ S : Finset (Fin (4 * m)),
    AnalyticAt ℂ (fun x => (basis m).coord S (f x)) z

private theorem packet8UVCoord_linear_apply {m n : ℕ}
    (L : Alg m →ₗ[ℂ] Alg n) (U : Finset (Fin (4 * n))) (x : Alg m) :
    (basis n).coord U (L x) =
      ∑ S : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis n).coord U (L (basis m S)) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]

private theorem packet8UVCoord_mul_apply {m : ℕ}
    (U : Finset (Fin (4 * m))) (x y : Alg m) :
    (basis m).coord U (x * y) =
      ∑ S : Finset (Fin (4 * m)), ∑ T : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis m).coord T y *
          (basis m).coord U (basis m S * basis m T) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x, ← (basis m).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]
  rw [Finset.sum_comm]

private theorem packet8UVCoordsAnalytic_linearMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n) {f : X → Alg m} {z : X}
    (hf : packet8UVCoordsAnalytic f z) :
    packet8UVCoordsAnalytic (fun x => L (f x)) z := by
  intro U
  have heq : (fun x => (basis n).coord U (L (f x))) =
      ∑ S : Finset (Fin (4 * m)),
        fun x => (basis m).coord S (f x) * (basis n).coord U (L (basis m S)) := by
    funext x
    simpa only [Finset.sum_apply] using packet8UVCoord_linear_apply L U (f x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  exact (hf S).mul analyticAt_const

private theorem packet8UVCoordsAnalytic_add
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {f g : X → Alg m} {z : X}
    (hf : packet8UVCoordsAnalytic f z) (hg : packet8UVCoordsAnalytic g z) :
    packet8UVCoordsAnalytic (fun x => f x + g x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis m).coord S (f x + g x)) z
  simp only [map_add]
  exact (hf S).add (hg S)

private theorem packet8UVCoordsAnalytic_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {a : X → ℂ} {f : X → Alg m} {z : X}
    (ha : AnalyticAt ℂ a z) (hf : packet8UVCoordsAnalytic f z) :
    packet8UVCoordsAnalytic (fun x => a x • f x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis m).coord S (a x • f x)) z
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf S)

private theorem packet8UVCoordsAnalytic_mul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {f g : X → Alg m} {z : X}
    (hf : packet8UVCoordsAnalytic f z) (hg : packet8UVCoordsAnalytic g z) :
    packet8UVCoordsAnalytic (fun x => f x * g x) z := by
  intro U
  have heq : (fun x => (basis m).coord U (f x * g x)) =
      ∑ S : Finset (Fin (4 * m)), ∑ T : Finset (Fin (4 * m)),
        fun x => (basis m).coord S (f x) * (basis m).coord T (g x) *
          (basis m).coord U (basis m S * basis m T) := by
    funext x
    simpa only [Finset.sum_apply] using packet8UVCoord_mul_apply U (f x) (g x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  apply Finset.univ.analyticAt_sum
  intro T hT
  exact ((hf S).mul (hg T)).mul analyticAt_const

private theorem packet8UVCoordsAnalytic_pow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {f : X → Alg m} {z : X}
    (hf : packet8UVCoordsAnalytic f z) (k : ℕ) :
    packet8UVCoordsAnalytic (fun x => f x ^ k) z := by
  induction k with
  | zero =>
      intro S
      simp only [pow_zero]
      exact analyticAt_const
  | succ k ih =>
      simpa only [pow_succ] using packet8UVCoordsAnalytic_mul ih hf

private theorem packet8UVCoordsAnalytic_expTrunc
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {f : X → Alg m} {z : X}
    (hf : packet8UVCoordsAnalytic f z) :
    packet8UVCoordsAnalytic (fun x => expTrunc (f x)) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis m).coord S (expTrunc (f x))) z
  simp only [expTrunc, map_sum, map_smul, smul_eq_mul]
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * m + 2),
        fun x => ((k.factorial : ℂ)⁻¹) *
          (basis m).coord S (f x ^ k)) z := by
    apply (Finset.range (4 * m + 2)).analyticAt_sum
    intro k hk
    exact analyticAt_const.mul (packet8UVCoordsAnalytic_pow hf k S)
  convert hsum using 1
  ext x
  simp

private theorem packet8UVAnalyticAt_fun_sum
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
    {f : ι → X → ℂ} {z : X} (hf : ∀ i, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun x => ∑ i, f i x) z := by
  have hsum : AnalyticAt ℂ (∑ i, f i) z := by
    apply Finset.univ.analyticAt_sum
    intro i hi
    exact hf i
  convert hsum using 1
  ext x
  simp

private theorem packet8UVSignedWeight_zero (D : AdaptedInfraredCutoffData)
    (Jhat : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (N : ℤ) :
    gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian 0 Jhat L N 0 = 1 := by
  change gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius D) L
    (partialWick (gmt20NativeUVCovariance (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) L N)
      (expTrunc (substitute (gmt20NativeUVVertex (packet7C3Parameters D)
        packet7C3UVProfile packet7Gaussian 0 L N +
        gmt20SignedUVSourceTerm (packet7C3Parameters D) packet7C3UVProfile L N Jhat 0)))) = 1
  have hzero : gmt20NativeUVVertex (packet7C3Parameters D) packet7C3UVProfile
      packet7Gaussian 0 L N +
      gmt20SignedUVSourceTerm (packet7C3Parameters D) packet7C3UVProfile L N Jhat 0 = 0 := by
    simp [gmt20NativeUVVertex, gmt20SignedUVSourceTerm]
  rw [hzero, map_zero, expTrunc_zero, partialWick_one]
  exact (gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius D) L).map_one

/-- **Finite-cutoff analytic bridge.** At fixed `L`, cutoff `N`, and the two labelled plane
waves, the log of the sourced partition ratio is analytic jointly in coupling and source
parameters at zero. The proof uses only finite coordinate algebra and the value one of the vacuum
partition function at zero. -/
theorem packet8UVScalarJointAnalytic_finiteCutoff (D : AdaptedInfraredCutoffData) :
    Packet8UVScalarJointAnalytic D := by
  intro L hL N ω₁ ω₂ n
  let Jhat : Fin 2 → ℤˣ → ℝ × ℝ → ℂ := ![
    packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
    packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let b := gmt20NativeUVRadius N
  let m := irDim b L
  let weight (p : ℂ × (Fin 2 → ℂ)) : Alg (irDim c L) :=
    gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian p.1 Jhat L N p.2
  have hVertexEq (p : ℂ × (Fin 2 → ℂ)) :
      gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian p.1 L N =
        p.1 • gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N := by
    simp [gmt20NativeUVVertex, div_eq_mul_inv, smul_smul, mul_assoc]
  have hVertex : packet8UVCoordsAnalytic
      (fun p : ℂ × (Fin 2 → ℂ) =>
        gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian p.1 L N) 0 := by
    have hconst : packet8UVCoordsAnalytic
        (fun _ : ℂ × (Fin 2 → ℂ) =>
          gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N) 0 := by
      intro S
      exact analyticAt_const
    have hfst : AnalyticAt ℂ (fun p : ℂ × (Fin 2 → ℂ) => p.1) 0 := analyticAt_fst
    have hsmul := packet8UVCoordsAnalytic_smul hfst hconst
    intro S
    have heq : (fun p : ℂ × (Fin 2 → ℂ) => (basis m).coord S
        (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian p.1 L N)) =
        fun p => (basis m).coord S
          (p.1 • gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N) := by
      funext p
      rw [hVertexEq]
    rw [heq]
    exact hsmul S
  have hSource : packet8UVCoordsAnalytic
      (fun p : ℂ × (Fin 2 → ℂ) =>
        gmt20SignedUVSourceTerm P packet7C3UVProfile L N Jhat p.2) 0 := by
    intro S
    have heq : (fun p : ℂ × (Fin 2 → ℂ) => (basis m).coord S
        (gmt20SignedUVSourceTerm P packet7C3UVProfile L N Jhat p.2)) =
        fun p => ∑ i : Fin 2, p.2 i * (basis m).coord S
          (gmt20NativeProfileInsertion P packet7C3UVProfile L N (Jhat i)) := by
      funext p
      simp [gmt20SignedUVSourceTerm, map_smul, smul_eq_mul]
    rw [heq]
    apply packet8UVAnalyticAt_fun_sum
    intro i
    have hsnd : AnalyticAt ℂ
        (fun p : ℂ × (Fin 2 → ℂ) => p.2) 0 := analyticAt_snd
    have heval : AnalyticAt ℂ (fun q : Fin 2 → ℂ => q i) 0 := by
      exact ((ContinuousLinearMap.proj (R := ℂ) i :
        (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt 0)
    have hi : AnalyticAt ℂ (fun p : ℂ × (Fin 2 → ℂ) => p.2 i) 0 := by
      exact heval.comp_of_eq hsnd (by ext; simp)
    exact hi.mul analyticAt_const
  have hInput : packet8UVCoordsAnalytic
      (fun p : ℂ × (Fin 2 → ℂ) =>
        gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian p.1 L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N Jhat p.2) 0 :=
    packet8UVCoordsAnalytic_add hVertex hSource
  have hSub := packet8UVCoordsAnalytic_linearMap
    (substitute (m := m)).toLinearMap hInput
  have hExp := packet8UVCoordsAnalytic_expTrunc hSub
  have hWick := packet8UVCoordsAnalytic_linearMap
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)) hExp
  have hRestrict := packet8UVCoordsAnalytic_linearMap
    (gmt20NativeRestrictModes b c L).toLinearMap hWick
  have hWeight : packet8UVCoordsAnalytic (fun p : ℂ × (Fin 2 → ℂ) => weight p) 0 := by
    simpa [weight, gmt20SignedUVWeight, P, c, b, m] using hRestrict
  have hScalar : AnalyticAt ℂ (fun p : ℂ × (Fin 2 → ℂ) => scalarPart (weight p)) 0 := by
    change AnalyticAt ℂ
      (fun p : ℂ × (Fin 2 → ℂ) => (basis (irDim c L)).coord ∅ (weight p)) 0
    exact hWeight ∅
  have hZeroMap : AnalyticAt ℂ
      (fun p : ℂ × (Fin 2 → ℂ) => (p.1, (0 : Fin 2 → ℂ))) 0 := by
    exact analyticAt_fst.prod analyticAt_const
  have hDen : AnalyticAt ℂ
      (fun p : ℂ × (Fin 2 → ℂ) => scalarPart (weight (p.1, (0 : Fin 2 → ℂ)))) 0 := by
    exact hScalar.comp_of_eq hZeroMap (by ext <;> simp)
  have hVac : scalarPart (weight (0, (0 : Fin 2 → ℂ))) = 1 := by
    change scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
      0 Jhat L N 0) = 1
    rw [packet8UVSignedWeight_zero]
    exact scalarPart_one
  have hDen0 :
      (fun p : ℂ × (Fin 2 → ℂ) => scalarPart (weight (p.1, (0 : Fin 2 → ℂ)))) 0 = 1 := by
    simpa using hVac
  have hRatio : AnalyticAt ℂ
      (fun p : ℂ × (Fin 2 → ℂ) => scalarPart (weight p) /
        scalarPart (weight (p.1, (0 : Fin 2 → ℂ)))) 0 := by
    have hDenNZ : (fun p : ℂ × (Fin 2 → ℂ) => scalarPart
        (weight (p.1, (0 : Fin 2 → ℂ)))) 0 ≠ 0 := by
      rw [hDen0]
      exact one_ne_zero
    exact hScalar.div hDen hDenNZ
  have hRatio0 : (fun p : ℂ × (Fin 2 → ℂ) => scalarPart (weight p) /
      scalarPart (weight (p.1, (0 : Fin 2 → ℂ)))) 0 = 1 := by
    have hNum0 : scalarPart (weight 0) = 1 := by
      change scalarPart (weight (0, (0 : Fin 2 → ℂ))) = 1
      exact hVac
    simp [hNum0, hVac]
  change AnalyticAt ℂ (fun p : ℂ × (Fin 2 → ℂ) => Complex.log
    (scalarPart (weight p) / scalarPart (weight (p.1, (0 : Fin 2 → ℂ))))) 0
  exact hRatio.clog (by
    change scalarPart (weight (0 : ℂ × (Fin 2 → ℂ))) /
      scalarPart (weight (0 : ℂ × (Fin 2 → ℂ))) ∈
      Complex.slitPlane
    have hw0 : scalarPart (weight (0 : ℂ × (Fin 2 → ℂ))) = 1 := by
      change scalarPart (weight (0, (0 : Fin 2 → ℂ))) = 1
      exact hVac
    rw [hw0]
    simp)

end
end TiltedIsing.Impl.RG.Weak51

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowCommutativeExpJets
public import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.FiniteWindowTwoVertexJets
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! # Center specialization for the finite-window two-source jets

The sourced curve is lifted through a linear retraction onto the center of the finite exterior
algebra. This supplies the commutative Banach-algebra domain for the exponential jet calculation
before the Gaussian integration map is applied (§5.7.1 [`sec:sharp-source-flow`]). -/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.RG
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Coordinate form of the two first integrated marks and their full mixed jet, retaining each
exterior basis coordinate. -/
def packet9FiniteWindowJets {n : ℕ} (C : Fin n → ℂ)
    (U Y : (Fin 2 → ℂ) → Alg n) : Prop :=
  let b := basis n
  let u := fun s t => b.coord s (U t)
  let d := fun i : Fin 2 =>
    ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let m := ∑ s, gmt20MixedDerivative (u s) • b s
  let v := packet7C3IntegrateMarks C (U 0) (d 0, d 1, m)
  ∀ s, let y := fun t => b.coord s (Y t)
       fderiv ℂ y 0 (Pi.single 0 1) = b.coord s v.left ∧
       fderiv ℂ y 0 (Pi.single 1 1) = b.coord s v.right ∧
       gmt20MixedDerivative y = b.coord s v.mixed

private theorem packet9NormedExp_eq_nilpotent {A : Type*} [NormedRing A]
    [Algebra ℚ A] (x : A) (hx : IsNilpotent x) :
    NormedSpace.exp x = IsNilpotent.exp x := by
  obtain ⟨d, hd⟩ := hx
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hd]
  refine tsum_eq_sum (s := Finset.range d) fun k hk => ?_
  have hdk : d ≤ k := by simpa using hk
  rw [pow_eq_zero_of_le hdk hd, smul_zero]

noncomputable local instance packet9CenterAlgFinite (n : ℕ) :
    FiniteDimensional ℂ (Alg n) := Module.Finite.of_basis (basis n)

noncomputable local instance packet9CenterAlgNormedRing (n : ℕ) :
    NormedRing (Alg n) := firstSourceFiniteAlgebraNormedRing (Alg n)

noncomputable local instance packet9CenterAlgScalarTower (n : ℕ) :
    IsScalarTower ℂ ℂ (Alg n) where
  smul_assoc r s x := by
    change (algebraMap ℂ (Alg n) (r * s)) * x =
      algebraMap ℂ (Alg n) r * (algebraMap ℂ (Alg n) s * x)
    rw [map_mul]
    exact mul_assoc _ _ _

noncomputable local instance packet9CenterAlgNormedAlgebra (n : ℕ) :
    NormedAlgebra ℂ (Alg n) := firstSourceFiniteAlgebraNormedAlgebra (Alg n)

noncomputable local instance packet9CenterAlgComplete (n : ℕ) :
    CompleteSpace (Alg n) := firstSourceFiniteAlgebra_complete (Alg n)

noncomputable local instance packet9CenterAlgNormOne (n : ℕ) :
    NormOneClass (Alg n) := firstSourceFiniteAlgebra_normOne (Alg n)

noncomputable local instance packet9CenterAlgTopologicalRing (n : ℕ) :
    IsTopologicalRing (Alg n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Alg n) inferInstance

noncomputable local instance packet9CenterNormedCommRing (n : ℕ) :
    NormedCommRing (Subalgebra.center ℂ (Alg n)) :=
  { NormedRing.induced (Subalgebra.center ℂ (Alg n)) (Alg n)
      (Subalgebra.center ℂ (Alg n)).subtype
      (by intro x y h; exact Subtype.ext h) with
    mul_comm := by
      intro x y
      have hx : x.1 ∈ Subsemiring.center (Alg n) := x.2
      exact Subtype.ext (Subsemiring.mem_center_iff.mp hx y.1).symm }

noncomputable local instance packet9CenterScalarTower (n : ℕ) :
    IsScalarTower ℂ ℂ (Subalgebra.center ℂ (Alg n)) where
  smul_assoc r s x := by
    change (algebraMap ℂ (Subalgebra.center ℂ (Alg n)) (r * s)) * x =
      algebraMap ℂ (Subalgebra.center ℂ (Alg n)) r *
        (algebraMap ℂ (Subalgebra.center ℂ (Alg n)) s * x)
    rw [map_mul]
    exact mul_assoc _ _ _

noncomputable local instance packet9CenterNormedAlgebra (n : ℕ) :
    NormedAlgebra ℂ (Subalgebra.center ℂ (Alg n)) :=
  SubalgebraClass.toNormedAlgebra (Subalgebra.center ℂ (Alg n))

noncomputable local instance packet9CenterModule (n : ℕ) :
    Module ℂ (Subalgebra.center ℂ (Alg n)) :=
  (packet9CenterNormedAlgebra n).toAlgebra.toModule

noncomputable local instance packet9CenterFiniteDimensional (n : ℕ) :
    FiniteDimensional ℂ (Subalgebra.center ℂ (Alg n)) := by
  letI : NormedAlgebra ℂ (Alg n) := packet9CenterAlgNormedAlgebra n
  letI : Module ℂ (Alg n) := Algebra.toModule
  letI : IsScalarTower ℂ ℂ (Alg n) := packet9CenterAlgScalarTower n
  letI : Module ℂ (Subalgebra.center ℂ (Alg n)) := packet9CenterModule n
  letI : FiniteDimensional ℂ (Alg n) := packet9CenterAlgFinite n
  exact FiniteDimensional.finiteDimensional_submodule
    (Subalgebra.toSubmodule (Subalgebra.center ℂ (Alg n)))

noncomputable local instance packet9CenterNormedSpace (n : ℕ) :
    NormedSpace ℂ (Subalgebra.center ℂ (Alg n)) :=
  (packet9CenterNormedAlgebra n).toNormedSpace

noncomputable local instance packet9CenterNormOne (n : ℕ) :
    NormOneClass (Subalgebra.center ℂ (Alg n)) where
  norm_one := by
    change ‖(1 : Alg n)‖ = 1
    exact norm_one

noncomputable local instance packet9CenterTopologicalRing (n : ℕ) :
    IsTopologicalRing (Subalgebra.center ℂ (Alg n)) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing
    (Subalgebra.center ℂ (Alg n)) inferInstance

noncomputable local instance packet9CenterRationalAlgebra (n : ℕ) :
    Algebra ℚ (Subalgebra.center ℂ (Alg n)) :=
  Algebra.compHom (Subalgebra.center ℂ (Alg n)) (algebraMap ℚ ℂ)

noncomputable local instance packet9AlgRationalAlgebra (n : ℕ) :
    Algebra ℚ (Alg n) := Algebra.compHom (Alg n) (algebraMap ℚ ℂ)

noncomputable local instance packet9CenterRationalNormedAlgebra (n : ℕ) :
    NormedAlgebra ℚ (Subalgebra.center ℂ (Alg n)) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Subalgebra.center ℂ (Alg n))

noncomputable local instance packet9AlgRationalNormedAlgebra (n : ℕ) :
    NormedAlgebra ℚ (Alg n) := NormedAlgebra.restrictScalars ℚ ℂ (Alg n)

private theorem packet9Center_isClosed (n : ℕ) :
    IsClosed (Subalgebra.center ℂ (Alg n) : Set (Alg n)) := by
  have hset : (Subalgebra.center ℂ (Alg n) : Set (Alg n)) =
      {x : Alg n | ∀ y : Alg n, y * x = x * y} := by
    ext x
    change x ∈ Subsemiring.center (Alg n) ↔ _
    rw [Subsemiring.mem_center_iff]
    rfl
  rw [hset]
  have hinter : {x : Alg n | ∀ y : Alg n, y * x = x * y} =
      ⋂ y : Alg n, {x : Alg n | y * x = x * y} := by
    ext x
    simp
  rw [hinter]
  exact isClosed_iInter fun y =>
    isClosed_eq (continuous_const_mul y) (continuous_mul_const y)

private theorem packet9IsUniformAddGroup_of_normedAddCommGroup {A : Type*}
    [SeminormedAddCommGroup A] : IsUniformAddGroup A := by
  have hsub : LipschitzWith 2 (fun p : A × A => p.1 - p.2) := by
    convert LipschitzWith.prod_fst.sub LipschitzWith.prod_snd <;> norm_num
  exact ⟨hsub.uniformContinuous⟩

noncomputable local instance packet9CenterComplete (n : ℕ) :
    CompleteSpace (Subalgebra.center ℂ (Alg n)) :=
  (packet9Center_isClosed n).completeSpace_coe

/-- The continuous inclusion of the finite-dimensional center carries its Banach exponential to
the ambient exterior-algebra exponential. -/
theorem packet9CenterExp_subtype {n : ℕ} (x : Subalgebra.center ℂ (Alg n)) :
    ((@NormedSpace.exp (Subalgebra.center ℂ (Alg n)) inferInstance inferInstance
        (packet9CenterTopologicalRing n) x :
        Subalgebra.center ℂ (Alg n)) : Alg n) =
      @NormedSpace.exp (Alg n) inferInstance inferInstance
        (packet9CenterAlgTopologicalRing n) (x : Alg n) := by
  letI : NormedAlgebra ℚ (Subalgebra.center ℂ (Alg n)) :=
    packet9CenterRationalNormedAlgebra n
  letI : NormedAlgebra ℚ (Alg n) := packet9AlgRationalNormedAlgebra n
  letI : CompleteSpace (Subalgebra.center ℂ (Alg n)) := packet9CenterComplete n
  letI : IsTopologicalRing (Subalgebra.center ℂ (Alg n)) :=
    packet9CenterTopologicalRing n
  let f : Subalgebra.center ℂ (Alg n) →ₐ[ℂ] Alg n :=
    (Subalgebra.center ℂ (Alg n)).val
  have hf : Continuous f := continuous_subtype_val
  exact @NormedSpace.map_exp (Subalgebra.center ℂ (Alg n)) (Alg n)
    (inferInstance : NormedRing (Subalgebra.center ℂ (Alg n)))
    (packet9CenterRationalNormedAlgebra n)
    (packet9CenterComplete n) (packet9CenterAlgNormedRing n)
    (packet9AlgRationalAlgebra n) _ _ _ f hf x

/-- Coordinate analyticity and pointwise centrality give an analytic curve valued in the center.
The linear retraction is chosen from a complement of the center in the finite-dimensional exterior
algebra; it agrees with the subtype inclusion on every sourced value. -/
theorem packet9CenterCurve_analytic {n : ℕ} (U : (Fin 2 → ℂ) → Alg n)
    (ha : Packet9FiniteWindowAlgCoordsAnalytic U 0)
    (hc : ∀ t, U t ∈ Subalgebra.center ℂ (Alg n)) :
    AnalyticAt ℂ (fun t => (⟨U t, hc t⟩ : Subalgebra.center ℂ (Alg n))) 0 := by
  let C := Subalgebra.center ℂ (Alg n)
  letI algNormedAlg : NormedAlgebra ℂ (Alg n) := packet9CenterAlgNormedAlgebra n
  letI algSpace : NormedSpace ℂ (Alg n) := algNormedAlg.toNormedSpace
  letI algBounded : IsBoundedSMul ℂ (Alg n) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := Alg n)
  letI algContinuous : ContinuousSMul ℂ (Alg n) := IsBoundedSMul.continuousSMul
  letI algTower : IsScalarTower ℂ ℂ (Alg n) := packet9CenterAlgScalarTower n
  letI centerTower : IsScalarTower ℂ ℂ C := packet9CenterScalarTower n
  letI : NormedSpace ℂ C := packet9CenterNormedSpace n
  letI : IsBoundedSMul ℂ C := NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := C)
  letI : ContinuousSMul ℂ C := IsBoundedSMul.continuousSMul
  let p : C →ₗ[ℂ] Alg n := C.toSubmodule.subtype.comp C.toSubmoduleEquiv.symm.toLinearMap
  let q : Alg n →ₗ[ℂ] C := p.leftInverse
  have hq : q.comp p = LinearMap.id := LinearMap.leftInverse_comp_of_inj C.toSubmodule.ker_subtype
  let b := basis n
  have hsum : AnalyticAt ℂ
      (∑ s : Finset (Fin (4 * n)), fun t => (b.coord s (U t)) • q (b s)) 0 := by
    apply Finset.univ.analyticAt_sum
    intro s hs
    exact (ha s).smul analyticAt_const
  have hrepr : (fun t => ∑ s : Finset (Fin (4 * n)),
      (b.coord s (U t)) • q (b s)) = fun t => q (U t) := by
    funext t
    calc
      ∑ s : Finset (Fin (4 * n)), (b.coord s (U t)) • q (b s) =
          ∑ s : Finset (Fin (4 * n)), q ((b.coord s (U t)) • b s) := by
            apply Finset.sum_congr rfl
            intro s hs
            exact (q.map_smul _ _).symm
      _ = q (∑ s : Finset (Fin (4 * n)), (b.coord s (U t)) • b s) :=
            (map_sum q _ _).symm
      _ = q (U t) := congrArg q (b.sum_repr (U t))
  have hcomp : AnalyticAt ℂ (fun t => q (U t)) 0 := by
    have heq : (fun t => ∑ s : Finset (Fin (4 * n)),
        (b.coord s (U t)) • q (b s)) =
        ∑ s : Finset (Fin (4 * n)), fun t => (b.coord s (U t)) • q (b s) := by
      funext t
      simp
    rw [← hrepr, heq]
    exact hsum
  have heq : (fun t => q (U t)) = (fun t => (⟨U t, hc t⟩ : C)) := by
    funext t
    have h := congrArg (fun f : C →ₗ[ℂ] C =>
      f ⟨U t, hc t⟩) hq
    have hqp : q (p ⟨U t, hc t⟩) = (⟨U t, hc t⟩ : C) := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
    have hp : p ⟨U t, hc t⟩ = U t := rfl
    calc
      q (U t) = q (p ⟨U t, hc t⟩) := congrArg q hp.symm
      _ = ⟨U t, hc t⟩ := hqp
  rw [← heq]
  exact hcomp

/-- Near the origin, the truncated absorbed weight of a scalar-free curve is the image of its
Banach-algebra exponential. Nilpotence makes the polynomial truncation exact. -/
theorem packet9Integrate_eq_exp_of_scalarFree {n : ℕ} (C : Fin n → ℂ)
    (U : (Fin 2 → ℂ) → Alg n)
    (hs : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), scalarPart (U t) = 0) :
    ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ),
      integrate C (U t) =
        partialWick C (substitute (NormedSpace.exp (U t))) := by
  letI algNormedAlg : NormedAlgebra ℂ (Alg n) := packet9CenterAlgNormedAlgebra n
  letI algSpace : NormedSpace ℂ (Alg n) := algNormedAlg.toNormedSpace
  letI algBounded : IsBoundedSMul ℂ (Alg n) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := Alg n)
  letI algContinuous : ContinuousSMul ℂ (Alg n) := IsBoundedSMul.continuousSMul
  letI algTower : IsScalarTower ℂ ℂ (Alg n) := packet9CenterAlgScalarTower n
  letI algRational : Algebra ℚ (Alg n) := Algebra.compHom (Alg n) (algebraMap ℚ ℂ)
  letI algTopologicalRing : IsTopologicalRing (Alg n) :=
    packet9CenterAlgTopologicalRing n
  let expAlg : Alg n → Alg n :=
    @NormedSpace.exp (Alg n) inferInstance inferInstance algTopologicalRing
  filter_upwards [hs] with t ht
  change partialWick C (expTrunc (substitute (U t))) =
    partialWick C (substitute (expAlg (U t)))
  have hscalar : scalarPart (substitute (U t)) = 0 := by
    rw [scalarPart_substitute]
    exact ht
  have hU : IsNilpotent (U t) := isNilpotent_of_scalarPart_eq_zero ht
  obtain ⟨d, hd⟩ := hU
  have hU' : IsNilpotent (U t) := ⟨d, hd⟩
  have hSubPow : (substitute (U t)) ^ d = 0 := by
    rw [← map_pow substitute]
    simp [hd]
  have hSub : IsNilpotent (substitute (U t)) := ⟨d, hSubPow⟩
  have hnormSub : expAlg (substitute (U t)) =
      IsNilpotent.exp (substitute (U t)) :=
    @packet9NormedExp_eq_nilpotent (Alg n) (packet9CenterAlgNormedRing n)
      algRational (substitute (U t)) hSub
  have hnormU : expAlg (U t) = IsNilpotent.exp (U t) :=
    @packet9NormedExp_eq_nilpotent (Alg n) (packet9CenterAlgNormedRing n)
      algRational (U t) hU'
  have hmapExp : IsNilpotent.exp (substitute (U t)) =
      substitute (IsNilpotent.exp (U t)) := by
    rw [IsNilpotent.exp_eq_sum hSubPow, IsNilpotent.exp_eq_sum hd]
    simp [map_sum, map_rat_smul, map_pow]
  have hexp : expTrunc (substitute (U t)) = substitute (expAlg (U t)) := by
    calc
      expTrunc (substitute (U t)) = expAlg (substitute (U t)) := by
        rw [expTrunc_eq_exp hscalar]
        exact hnormSub.symm
      _ = substitute (expAlg (U t)) := by
        calc
          expAlg (substitute (U t)) = IsNilpotent.exp (substitute (U t)) := hnormSub
          _ = substitute (IsNilpotent.exp (U t)) := hmapExp
          _ = substitute (expAlg (U t)) := by rw [hnormU]
  rw [hexp]

/-- On a central scalar-free curve, the truncated absorbed weight is the Wick image of the
exponential computed in the complete center. -/
theorem packet9Integrate_eq_exp_of_center {n : ℕ} (C : Fin n → ℂ)
    (U : (Fin 2 → ℂ) → Alg n)
    (hc : ∀ t, U t ∈ Subalgebra.center ℂ (Alg n))
    (hs : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), scalarPart (U t) = 0) :
    ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ),
      integrate C (U t) = partialWick C
        (substitute (NormedSpace.exp (⟨U t, hc t⟩ : Subalgebra.center ℂ (Alg n)))) := by
  have hscalar := packet9Integrate_eq_exp_of_scalarFree C U hs
  filter_upwards [hscalar] with t ht
  rw [ht]

private theorem packet9ExpTrunc_substitute_eq_exp_of_scalarFree {n : ℕ}
    (U : Alg n) (hscalar : scalarPart U = 0) :
    expTrunc (substitute U) = substitute (NormedSpace.exp U) := by
  letI : NormedAlgebra ℂ (Alg n) := packet9CenterAlgNormedAlgebra n
  letI : NormedSpace ℂ (Alg n) := (packet9CenterAlgNormedAlgebra n).toNormedSpace
  letI : IsBoundedSMul ℂ (Alg n) := NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := Alg n)
  letI : ContinuousSMul ℂ (Alg n) := IsBoundedSMul.continuousSMul
  letI : IsScalarTower ℂ ℂ (Alg n) := packet9CenterAlgScalarTower n
  letI : Algebra ℚ (Alg n) := packet9AlgRationalAlgebra n
  letI : NormedAlgebra ℚ (Alg n) := packet9AlgRationalNormedAlgebra n
  letI : IsTopologicalRing (Alg n) := packet9CenterAlgTopologicalRing n
  have hsubScalar : scalarPart (substitute U) = 0 := by
    rw [scalarPart_substitute]
    exact hscalar
  have hU : IsNilpotent U := isNilpotent_of_scalarPart_eq_zero hscalar
  have hU' : IsNilpotent U := hU
  obtain ⟨d, hd⟩ := hU
  have hSubPow : (substitute U) ^ d = 0 := by
    rw [← map_pow substitute]
    simp [hd]
  have hSub : IsNilpotent (substitute U) := ⟨d, hSubPow⟩
  have hnormSub : NormedSpace.exp (substitute U) = IsNilpotent.exp (substitute U) :=
    packet9NormedExp_eq_nilpotent (substitute U) hSub
  have hnormU : NormedSpace.exp U = IsNilpotent.exp U :=
    packet9NormedExp_eq_nilpotent U hU'
  have hmapExp : IsNilpotent.exp (substitute U) = substitute (IsNilpotent.exp U) := by
    rw [IsNilpotent.exp_eq_sum hSubPow, IsNilpotent.exp_eq_sum hd]
    simp [map_sum, map_rat_smul, map_pow]
  calc
    expTrunc (substitute U) = IsNilpotent.exp (substitute U) :=
      expTrunc_eq_exp hsubScalar
    _ = NormedSpace.exp (substitute U) := hnormSub.symm
    _ = IsNilpotent.exp (substitute U) := hnormSub
    _ = substitute (IsNilpotent.exp U) := hmapExp
    _ = substitute (NormedSpace.exp U) := by rw [hnormU]

/-- The complete structure used by the center-valued exponential bridge, made available to downstream center calculations (§5.7.1 [`sec:sharp-source-flow`]; chain-rule ). -/
theorem packet9CenterComplete_bridge (n : ℕ) :
    CompleteSpace (Subalgebra.center ℂ (Alg n)) := by
  haveI : FiniteDimensional ℂ (Subalgebra.center ℂ (Alg n)) := inferInstance
  exact packet9CenterComplete n

/-- First and mixed jets, before and after a scalar linear observation of the exponential. -/
theorem packet9MappedExpJets_of_analytic {B : Type*} [r : NormedCommRing B]
    [a : NormedAlgebra ℂ B] [c : CompleteSpace B]
    (u : (Fin 2 → ℂ) → B) (hu : AnalyticAt ℂ u 0) :
    let v : Fin 2 → (Fin 2 → ℂ) := fun i => Pi.single i (1 : ℂ)
    ∃ (d : Fin 2 → B) (m : B), d = (fun i => fderiv ℂ u 0 (v i)) ∧
      m = iteratedFDeriv ℂ 2 u 0 v ∧ ∀ L : B →L[ℂ] ℂ,
      ((∀ i, fderiv ℂ (fun t => L (u t)) 0 (v i) = L (d i)) ∧
        gmt20MixedDerivative (fun t => L (u t)) = L m) ∧
      ∀ y : (Fin 2 → ℂ) → ℂ, (y =ᶠ[𝓝 0] fun t => L (NormedSpace.exp (u t))) →
        (∀ i, fderiv ℂ y 0 (v i) = L (NormedSpace.exp (u 0) * d i)) ∧
        gmt20MixedDerivative y = L (NormedSpace.exp (u 0) * (m + d 0 * d 1)) := by
  let v : Fin 2 → (Fin 2 → ℂ) := fun i => Pi.single i (1 : ℂ)
  let E : (Fin 2 → ℂ) → B := fun t => NormedSpace.exp (u t)
  have obs (f : (Fin 2 → ℂ) → B) (hf : AnalyticAt ℂ f 0) (L : B →L[ℂ] ℂ) :
      (∀ i, fderiv ℂ (fun t => L (f t)) 0 (v i) = L (fderiv ℂ f 0 (v i))) ∧
      gmt20MixedDerivative (fun t => L (f t)) = L (iteratedFDeriv ℂ 2 f 0 v) := by
    constructor
    · intro i
      exact congrArg (fun p : (Fin 2 → ℂ) →L[ℂ] ℂ => p (v i))
        (L.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).fderiv
    · exact congrArg (fun p : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => Fin 2 → ℂ) ℂ => p v)
        (L.iteratedFDeriv_comp_left (i := 2) (hf.contDiffAt : ContDiffAt ℂ 2 f 0) le_rfl)
  refine ⟨fun i => fderiv ℂ u 0 (v i), iteratedFDeriv ℂ 2 u 0 v, rfl, rfl,
    fun L => ⟨obs u hu L, ?_⟩⟩
  intro y hy
  have hE : AnalyticAt ℂ E 0 := (NormedSpace.exp_analytic (u 0)).comp hu
  obtain ⟨h₁, h₂⟩ := obs E hE L
  constructor
  · intro i
    have h := HasFDerivAt.comp 0 (hasFDerivAt_exp (x := u 0)) hu.differentiableAt.hasFDerivAt
    have hd : fderiv ℂ E 0 (v i) = NormedSpace.exp (u 0) * fderiv ℂ u 0 (v i) := by
      have hd' : fderiv ℂ E 0 =
          ((NormedSpace.exp (u 0)) • (1 : B →L[ℂ] B)) ∘L fderiv ℂ u 0 := h.fderiv
      rw [hd']
      simp [smul_eq_mul]
    exact (congrArg (fun p : (Fin 2 → ℂ) →L[ℂ] ℂ => p (v i)) hy.fderiv_eq).trans
      ((h₁ i).trans (congrArg L hd))
  · exact (congrArg (fun p : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => Fin 2 → ℂ) ℂ => p v)
        (hy.iteratedFDeriv ℂ 2).eq_of_nhds).trans
      (h₂.trans (congrArg L (comm_exp_jets u hu)))

/-- The signed first and mixed integrated marks of a central scalar-free analytic germ. -/
theorem packet9FiniteWindowJets_of_center {n : ℕ} (C : Fin n → ℂ)
    (U : (Fin 2 → ℂ) → Alg n) (ha : Packet9FiniteWindowAlgCoordsAnalytic U 0)
    (hc : ∀ t, U t ∈ Subalgebra.center ℂ (Alg n))
    (hs : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), scalarPart (U t) = 0) :
    packet9FiniteWindowJets C U (fun t => integrate C (U t)) := by
  classical
  let B := ↥(Subalgebra.center ℂ (Alg n))
  letI r : NormedCommRing B := packet9CenterNormedCommRing n
  letI a : @NormedAlgebra ℂ B _ r.toNormedRing.toSeminormedRing := packet9CenterNormedAlgebra n
  letI c : @CompleteSpace B r.toNormedRing.toUniformSpace := packet9CenterComplete_bridge n
  let u : (Fin 2 → ℂ) → B := fun t => ⟨U t, hc t⟩
  obtain ⟨d, m, _, _, jets⟩ := @packet9MappedExpJets_of_analytic B r a c u
    (packet9CenterCurve_analytic U ha hc)
  let b := basis n
  let ex : B → B := @NormedSpace.exp B _ _ (packet9CenterTopologicalRing n)
  let e := ex (u 0)
  let inc : B →ₐ[ℂ] Alg n := (Subalgebra.center ℂ (Alg n)).val
  let K : B →ₐ[ℂ] Alg n := substitute.comp inc
  let promote {V : Type} [NormedCommRing V] [NormedAlgebra ℂ V] [FiniteDimensional ℂ V]
      (F : V →ₗ[ℂ] ℂ) : V →L[ℂ] ℂ := F.toContinuousLinearMap
  let lift := @promote B r a (packet9CenterFiniteDimensional n)
  let coord := fun s => lift ((b.coord s).comp inc.toLinearMap)
  let readout := fun s => lift ((b.coord s).comp ((partialWick C).comp K.toLinearMap))
  let D (i : Fin 2) := ∑ s, fderiv ℂ (fun t => b.coord s (U t)) 0 (Pi.single i 1) • b s
  let M := ∑ s, gmt20MixedDerivative (fun t => b.coord s (U t)) • b s
  have hD (i : Fin 2) : D i = inc (d i) := by
    calc
      _ = ∑ s, b.coord s (inc (d i)) • b s := by
        apply Finset.sum_congr rfl
        intro s _
        exact congrArg (fun z : ℂ => z • b s) ((jets (coord s)).1.1 i)
      _ = _ := b.sum_repr _
  have hM : M = inc m := by
    calc
      _ = ∑ s, b.coord s (inc m) • b s := by
        apply Finset.sum_congr rfl
        intro s _
        exact congrArg (fun z : ℂ => z • b s) (jets (coord s)).1.2
      _ = _ := b.sum_repr _
  have hW : expTrunc (substitute (U 0)) = K e := by
    rw [packet9ExpTrunc_substitute_eq_exp_of_scalarFree (U 0) hs.self_of_nhds]
    exact congrArg (fun x : Alg n => substitute x) (packet9CenterExp_subtype (u 0)).symm
  have hD' (i) : substitute (D i) = K (d i) := congrArg (fun x : Alg n => substitute x) (hD i)
  have hM' : substitute M = K m := congrArg (fun x : Alg n => substitute x) hM
  intro s
  let y := fun t => b.coord s (integrate C (U t))
  have hg : y =ᶠ[𝓝 0] fun t => readout s (ex (u t)) := by
    filter_upwards [packet9Integrate_eq_exp_of_scalarFree C U hs] with t ht
    change b.coord s (integrate C (U t)) = b.coord s (partialWick C (substitute
      ((ex (u t)) : Alg n)))
    exact (congrArg (b.coord s) ht).trans
      (congrArg (fun x : Alg n => b.coord s (partialWick C (substitute x)))
        (packet9CenterExp_subtype (u t)).symm)
  obtain ⟨hfirst, hmixed⟩ :
      (∀ i : Fin 2, fderiv ℂ y 0 (Pi.single i 1) = readout s (e * d i)) ∧
      gmt20MixedDerivative y = readout s (e * (m + d 0 * d 1)) := by
    first
    | exact (jets (readout s)).2 y hg
    | with_unfolding_all exact (jets (readout s)).2 y hg
  have hread (x : B) : readout s x = b.coord s (partialWick C (K x)) := rfl
  change fderiv ℂ y 0 (Pi.single 0 1) = b.coord s (partialWick C
      (expTrunc (substitute (U 0)) * substitute (D 0))) ∧
    fderiv ℂ y 0 (Pi.single 1 1) = b.coord s (partialWick C
      (expTrunc (substitute (U 0)) * substitute (D 1))) ∧
    gmt20MixedDerivative y = b.coord s (partialWick C (expTrunc (substitute (U 0)) *
      (substitute M + substitute (D 0) * substitute (D 1))))
  rw [hW, hD' 0, hD' 1, hM']
  exact ⟨by simpa only [hread, map_mul] using hfirst 0,
         by simpa only [hread, map_mul] using hfirst 1,
         by simpa only [hread, map_mul, map_add] using hmixed⟩

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow

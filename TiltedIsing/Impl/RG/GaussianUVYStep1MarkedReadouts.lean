-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1FormalLogIdentity
public import TiltedIsing.Impl.RG.GaussianUVYStep1VacuumReadout
import all TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledExponential
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

@[expose] public section

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped BigOperators

namespace P8Consult

theorem affineExp {A X : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (E : A →L[ℂ] ℂ) (F : X →L[ℂ] A) (a : A) (n : ℕ) (v : Fin n → X) (x : X) :
    iteratedFDeriv ℂ n (fun y => E (NormedSpace.exp (a + F y))) x v =
      E (NormedSpace.exp (a + F x) * ∏ i, F (v i)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have ha : AnalyticAt ℂ (fun y => E (NormedSpace.exp (a + F y))) x :=
      (E.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
        (analyticAt_const.add (F.analyticAt x)))
    have hd := (ha.contDiffAt (n := n+1)).differentiableAt_iteratedFDeriv
      (m := n) (by exact_mod_cast Nat.lt_succ_self n)
    rw [hd.iteratedFDeriv_succ_apply_left', show
      (fun y => iteratedFDeriv ℂ n (fun z => E (NormedSpace.exp (a + F z))) y (Fin.tail v)) =
      (fun y => E (NormedSpace.exp (a + F y) * ∏ i, F (Fin.tail v i))) from funext (ih _)]
    have h := (hasFDerivAt_exp (𝕂 := ℂ)).comp x (F.hasFDerivAt.const_add a)
    have h' := E.hasFDerivAt.comp x (h.mul_const (∏ i, F (Fin.tail v i)))
    simp only [Function.comp_def] at h'
    rw [h'.fderiv, Fin.prod_univ_succ]
    change E ((∏ i, F (Fin.tail v i)) * (NormedSpace.exp (a + F x) * F (v 0))) = _
    congr 1
    ac_rfl

theorem finiteMoments {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [FiniteDimensional ℂ A]
    (E : A →ₗ[ℂ] ℂ) (F : (Fin 2 → ℂ) →ₗ[ℂ] A) (V : A) (u : ℂ) (M n : ℕ)
    (v : Fin n → Fin 2 → ℂ) (hn : ∀ t, (u • V + F t)^M = 0) :
    iteratedFDeriv ℂ n (fun t => ∑ k ∈ Finset.range (M+1), (k.factorial : ℂ)⁻¹ *
      E ((u • V + F t)^k)) 0 v =
      ∑ k ∈ Finset.range M, (k.factorial : ℂ)⁻¹ * u^k * E (V^k * ∏ i, F (v i)) := by
  let T := E.toContinuousLinearMap
  let G := F.toContinuousLinearMap
  have hw (t) : (∑ k ∈ Finset.range (M+1), (k.factorial : ℂ)⁻¹ * E ((u • V + F t)^k)) =
      T (NormedSpace.exp (u • V + G t)) := by
    have hz : (u • V + G t)^(M+1) = 0 := pow_eq_zero_of_le (Nat.le_succ M) (hn t)
    rw [Packet3.vacuumPlanarSpatial_exp_eq_sum_of_pow_eq_zero _ _ hz, map_sum]
    simp only [map_smul, smul_eq_mul]; rfl
  rw [funext hw, affineExp, map_zero, add_zero,
    Packet3.vacuumPlanarSpatial_exp_eq_sum_of_pow_eq_zero _ M (by simpa using hn 0),
    Finset.sum_mul, map_sum]
  simp only [T, G, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc,
    LinearMap.coe_toContinuousLinearMap']

end P8Consult

namespace TiltedIsing.Impl.RG

private theorem packet8UV_scalarPart_restrictModes (b c L : ℝ) (W : Alg (irDim b L)) :
    scalarPart (gmt20NativeRestrictModes b c L W) = scalarPart W := by
  have h : (ExteriorAlgebra.algebraMapInv : Alg (irDim c L) →ₐ[ℂ] ℂ).comp
      (gmt20NativeRestrictModes b c L) = ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    unfold gmt20NativeRestrictModes
    simp [ExteriorAlgebra.algebraMapInv]
  simp only [scalarPart_apply, ← AlgHom.comp_apply, h]

private theorem packet8UV_phiMode_odd (b L : ℝ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    parityMap (Gen (irDim b L)) (phiMode b L p n w) = -phiMode b L p n w := by
  classical
  unfold phiMode
  split_ifs
  · simp [phi, gen, parityMap]
  · simp

private theorem packet8UV_nativeVertex_even (P : GMT20Parameters) (g L : ℝ) (N : ℤ) :
    Packet9ReferenceEven
      (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N) := by
  classical
  simp only [Packet9ReferenceEven, gmt20NativeUVVertex, map_smul, map_sum, map_mul]
  refine congrArg (fun V : Alg (irDim (gmt20NativeUVRadius N) L) =>
    ((g : ℂ) / (L : ℂ)^6) • V) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp [packet8UV_phiMode_odd]

private theorem packet8UV_profileInsertion_even (P : GMT20Parameters) (L : ℝ) (N : ℤ)
    (J : ℤˣ → ℝ × ℝ → ℂ) :
    Packet9ReferenceEven (gmt20NativeProfileInsertion P packet7C3UVProfile L N J) := by
  classical
  simp only [Packet9ReferenceEven, gmt20NativeProfileInsertion, map_smul, map_sum, map_mul]
  refine congrArg (fun V : Alg (irDim (gmt20NativeUVRadius N) L) =>
    (((P.Z : ℂ) * (L : ℂ)^4)⁻¹) • V) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp [packet8UV_phiMode_odd]

private theorem packet8UV_even_mem_center {m : ℕ} {X : Alg m}
    (hX : Packet9ReferenceEven X) : X ∈ Subalgebra.center ℂ (Alg m) := by
  rw [Subalgebra.mem_center_iff]
  intro Y
  exact (hX.commute Y).eq.symm

theorem packet8UV_markedMoment_iteratedFDeriv (D : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ)
    (S : Finset (Fin 2)) (u : ℂ) (r : ℕ) (hSr : S.card = r) :
    iteratedFDeriv ℂ r
      (fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight
        (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian u J L N t)) 0
      (fun i => Pi.single (S.orderEmbOfFin hSr i) (1 : ℂ)) =
      packet8UVMarkedMomentReadout D L N J S u := by
  classical
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let b := gmt20NativeUVRadius N
  let d := irDim b L
  let B := gmt20NativeUVBareColourMap d
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let H := fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let Z := Subalgebra.center ℂ (Alg d)
  letI : FiniteDimensional ℂ (Alg d) := Module.Finite.of_basis (basis d)
  letI : FiniteDimensional ℂ Z :=
    FiniteDimensional.of_injective (Z.val : Z →ₗ[ℂ] Alg d) Subtype.val_injective
  letI : NormedRing Z := firstSourceFiniteAlgebraNormedRing Z
  letI : NormedAlgebra ℂ Z := firstSourceFiniteAlgebraNormedAlgebra Z
  letI : CompleteSpace Z := firstSourceFiniteAlgebra_complete Z
  let nr : NormedCommRing Z := {
    firstSourceFiniteAlgebraNormedRing Z with
    toCommRing := inferInstance
  }
  let V' : Z := ⟨V, packet8UV_even_mem_center (by
    simpa [V, P] using packet8UV_nativeVertex_even P 1 L N)⟩
  let H' : Fin 2 → Z := fun i => ⟨H i, packet8UV_even_mem_center (by
    simpa [H, P] using packet8UV_profileInsertion_even P L N (J i))⟩
  let E : Z →ₗ[ℂ] ℂ :=
    (gaussianCovarianceFunctional C).comp (B.comp Z.val).toLinearMap
  let F : (Fin 2 → ℂ) →ₗ[ℂ] Z := {
    toFun := fun t => ∑ i, t i • H' i
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [Finset.sum_add_distrib, add_smul]
    map_smul' := by
      intro a x
      apply Subtype.ext
      simp [Finset.smul_sum, smul_smul, mul_comm]
  }
  let e := S.orderEmbOfFin hSr
  let v (i : Fin r) : Fin 2 → ℂ := Pi.single (e i) 1
  let fs := S.sort (fun i j : Fin 2 => i ≤ j)
  have hVertex (u : ℂ) :
      gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L N = u • V := by
    simp [V, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul, mul_assoc]
  have hF (t : Fin 2 → ℂ) : (F t : Alg d) = gmt20SignedUVSourceTerm P
      packet7C3UVProfile L N J t := by
    change ∑ i : Fin 2, t i • H i = ∑ i : Fin 2, t i • H i
    rfl
  have harg (t : Fin 2 → ℂ) : B.comp Z.val (u • V' + F t) =
      B (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L N +
        gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t) := by
    change B (u • V + (F t : Alg d)) = _
    rw [hF t, hVertex u]
  have hmoment (t : Fin 2 → ℂ) (k : ℕ) :
      E ((u • V' + F t)^k) = gaussianCovarianceFunctional C
        ((B (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t))^k) := by
    change gaussianCovarianceFunctional C ((B.comp Z.val) ((u • V' + F t)^k)) = _
    rw [map_pow, harg]
  have hw (t : Fin 2 → ℂ) :
      scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian u J L N t) =
        ∑ k ∈ Finset.range (4 * d + 1 + 1), (k.factorial : ℂ)⁻¹ *
          E ((u • V' + F t)^k) := by
    calc
      _ = ∑ k ∈ Finset.range (4 * d + 2), (k.factorial : ℂ)⁻¹ *
          gaussianCovarianceFunctional C ((B (gmt20NativeUVVertex P packet7C3UVProfile
            packet7Gaussian u L N + gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t))^k) := by
        simpa [P, c, b, d, B, C] using
          packet8UV_unlogged_weight_moment_series D u L N J t
      _ = ∑ k ∈ Finset.range (4 * d + 1 + 1), (k.factorial : ℂ)⁻¹ *
          E ((u • V' + F t)^k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hmoment]
  have hVbase0 : scalarPart V = 0 := by
    have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
        scalarPart (if packet7C3UVProfile.cutoff P L N n = 0 then
          (0 : Alg d) else phiMode b L p n w) = 0 := by
      by_cases hcut : packet7C3UVProfile.cutoff P L N n = 0
      · simp [hcut]
      · simpa [hcut] using GMT20Parameters.scalarPart_phiMode b L p n w
    simp only [V, b, gmt20NativeUVVertex, map_smul, map_sum, scalarPart_mul, hfield,
      zero_mul, mul_zero, smul_zero, Finset.sum_const_zero]
  have hn (t : Fin 2 → ℂ) : (u • V' + F t)^(4 * d + 1) = 0 := by
    apply Subtype.ext
    apply pow_eq_zero_of_scalarPart_eq_zero
    have hH0 (i : Fin 2) :
        scalarPart (gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)) = 0 := by
      have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
          scalarPart (if packet7C3UVProfile.cutoff P L N n = 0 then
            (0 : Alg d) else phiMode b L p n w) = 0 := by
        by_cases hcut : packet7C3UVProfile.cutoff P L N n = 0
        · simp [hcut]
        · simpa [hcut] using GMT20Parameters.scalarPart_phiMode b L p n w
      simp only [b, gmt20NativeProfileInsertion, map_smul, map_sum, scalarPart_mul,
        hfield, zero_mul, mul_zero, smul_zero, Finset.sum_const_zero]
    have hV0 : scalarPart (u • V) = 0 := by
      rw [map_smul, smul_eq_mul, hVbase0, mul_zero]
    have hsum : scalarPart (u • V + (F t : Alg d)) = 0 := by
      rw [hF]
      rw [map_add, hV0]
      simp only [gmt20SignedUVSourceTerm, map_sum, map_smul, smul_eq_mul]
      simp_rw [hH0]
      simp
    simpa [V', F] using hsum
  have hMom := @P8Consult.finiteMoments Z nr (firstSourceFiniteAlgebraNormedAlgebra Z)
    (firstSourceFiniteAlgebra_complete Z) (inferInstance : FiniteDimensional ℂ Z)
    E F V' u (4 * d + 1) r v hn
  have hFsingle (i : Fin r) : F (v i) = H' (e i) := by
    apply Subtype.ext
    change ∑ j : Fin 2, ((Pi.single (e i) (1 : ℂ) : Fin 2 → ℂ) j) • H j = H (e i)
    rw [Fin.sum_univ_two]
    have hidx : e i = 0 ∨ e i = 1 := by
      rcases Fin.eq_zero_or_eq_succ (e i) with hz | ⟨j, hj⟩
      · exact Or.inl hz
      · have hj0 : j = 0 := Fin.fin_one_eq_zero j
        subst j
        exact Or.inr (by simpa using hj)
    rcases hidx with hidx | hidx <;> simp [hidx, Pi.single_apply]
  have horderedProduct : B.comp Z.val (∏ i : Fin r, F (v i)) =
      (fs.map (fun i => B (H i))).prod := by
    rw [← Fin.prod_ofFn, map_list_prod]
    simp only [List.ofFn_eq_map]
    rw [List.map_map]
    simp_rw [hFsingle]
    simp only [AlgHom.comp_apply, H']
    change ((List.finRange r).map ((fun i => B (H i)) ∘ e)).prod = _
    rw [← List.map_map, Finset.listMap_orderEmbOfFin_finRange S hSr]
  have hmarked (k : ℕ) :
      E (V'^k * ∏ i : Fin r, F (v i)) = gaussianCovarianceFunctional C
        ((B V)^k * (fs.map (fun i => B (H i))).prod) := by
    simp only [E, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_pow]
    rw [horderedProduct]
    simp [V']
  have hW : (fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight P
      packet7C3UVProfile c packet7Gaussian u J L N t)) = fun t =>
      ∑ k ∈ Finset.range (4 * d + 1 + 1), (k.factorial : ℂ)⁻¹ * E ((u • V' + F t)^k) :=
    funext hw
  rw [show (fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight P packet7C3UVProfile
    c packet7Gaussian u J L N t)) = _ from hW]
  refine hMom.trans ?_
  change ∑ k ∈ Finset.range (4 * d + 1), (k.factorial : ℂ)⁻¹ * u^k *
      E (V'^k * ∏ i : Fin r, F (v i)) =
    ∑ k ∈ Finset.range (4 * d + 1), (k.factorial : ℂ)⁻¹ * u^k *
      gaussianCovarianceFunctional C ((B V)^k * (fs.map (fun i => B (H i))).prod)
  apply Finset.sum_congr rfl
  intro k hk
  rw [hmarked]

theorem packet8UVFourMarkedReadouts_proved (D : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    Packet8UVFourMarkedReadouts D L N J := by
  classical
  intro u
  let W := fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight
    (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian u J L N t)
  have h0 := packet8UV_markedMoment_iteratedFDeriv D L N J ∅ u 0 Finset.card_empty
  have h0' : W 0 = packet8UVMarkedMomentReadout D L N J ∅ u := by
    simpa [W, iteratedFDeriv_zero_apply] using h0
  have h1card : ({0} : Finset (Fin 2)).card = 1 := by simp
  have h1 := packet8UV_markedMoment_iteratedFDeriv D L N J {0} u 1 h1card
  have h1order : ({0} : Finset (Fin 2)).orderEmbOfFin h1card =
      (fun _ : Fin 1 => (0 : Fin 2)) := by
    funext i
    exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ h1card i)
  have h1' : iteratedFDeriv ℂ 1 W 0 (fun _ : Fin 1 => Pi.single 0 (1 : ℂ)) =
      packet8UVMarkedMomentReadout D L N J {0} u := by
    rw [h1order] at h1
    simpa [W, iteratedFDeriv_one_apply] using h1
  have h2card : ({1} : Finset (Fin 2)).card = 1 := by simp
  have h2 := packet8UV_markedMoment_iteratedFDeriv D L N J {1} u 1 h2card
  have h2order : ({1} : Finset (Fin 2)).orderEmbOfFin h2card =
      (fun _ : Fin 1 => (1 : Fin 2)) := by
    funext i
    exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ h2card i)
  have h2' : iteratedFDeriv ℂ 1 W 0 (fun _ : Fin 1 => Pi.single 1 (1 : ℂ)) =
      packet8UVMarkedMomentReadout D L N J {1} u := by
    rw [h2order] at h2
    simpa [W, iteratedFDeriv_one_apply] using h2
  have h01card : ({0, 1} : Finset (Fin 2)).card = 2 := by norm_num
  have h01 := packet8UV_markedMoment_iteratedFDeriv D L N J {0, 1} u 2 h01card
  have h01order : ({0, 1} : Finset (Fin 2)).orderEmbOfFin h01card = fun i : Fin 2 => i := by
    symm
    apply Finset.orderEmbOfFin_unique (s := ({0, 1} : Finset (Fin 2))) h01card
    · intro i
      fin_cases i <;> simp
    · intro i j hij
      exact hij
  have h01' : gmt20MixedDerivative W = packet8UVMarkedMomentReadout D L N J {0, 1} u := by
    rw [h01order] at h01
    simpa [W, gmt20MixedDerivative] using h01
  exact ⟨h0', h1', h2', h01'⟩

end TiltedIsing.Impl.RG

end

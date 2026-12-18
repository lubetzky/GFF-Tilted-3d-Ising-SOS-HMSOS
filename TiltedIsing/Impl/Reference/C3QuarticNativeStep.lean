-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticShellDerivative
import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.C3QuarticShellCarry
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import all Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # First-order quartic carry in the native ordinary trajectory -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters

private theorem shellQuartic_localQuadratic_coord_zero
    (c L : ℝ) (ν : ℤˣ → ℂ) (d : ℤˣ → ℂ × ℂ)
    (S : Finset (Fin (4 * irDim c L))) (hS : 2 ≠ S.card) :
    (basis _).coord S (localQuadratic c L ν d) = 0 := by
  classical
  simp only [localQuadratic, map_smul, map_sum]
  suffices (∑ n ∈ irModes c L, ∑ w : ℤˣ,
      (ν w + ((adaptedMode L n).1 : ℂ) * (d w).1 + ((adaptedMode L n).2 : ℂ) * (d w).2) •
        (basis _).coord S (phiMode c L true n w * phiMode c L false n w)) = 0 by
    rw [this, smul_zero]
  refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun w _ => ?_
  rw [phiMode, phiMode, dite_eq_left hn, dite_eq_left hn]
  let a := irEquiv c L (⟨n, hn⟩, w)
  change _ • (basis _).coord S (phi true a * phi false a) = 0
  have hne : S ≠ {phiIdx a false, phiIdx a true} := by
    intro he
    apply hS
    rw [he, Finset.card_pair (phiIdx_false_lt_true a).ne]
  rw [show phi true a * phi false a = -(phi false a * phi true a) from gen_anticomm _ _,
    phi_pair_eq_basis, map_neg, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hne, neg_zero, smul_zero]

/-- The quartic readout of a native successor at fixed period preserves the
incoming first coupling derivative when that derivative has degree at most
four. The incoming kinetic ratio may vary with the coupling. -/
theorem packet7C3NativePotential_quartic_succ_hasDerivAt_of_input
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c L : ℝ)
    (v : GMT20NativePotential) (j : ℕ)
    (A : Alg (irDim c L)) (η : ℂ)
    (hA : ∀ S : Finset (Fin (4 * irDim c L)), 4 < S.card → (basis _).coord S A = 0)
    (hV : ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, HasDerivAt (fun g =>
      l (gmt20NativePotential P χ c v g j L)) (l A) 0)
    (hz : HasDerivAt (fun g => P.scalarRatio
      (limitLocalValues c (gmt20NativePotential P χ c v g j))) η 0) :
    HasDerivAt (fun g => quarticKernel c L (gmt20NativePotential P χ c v g (j+1) L))
      (quarticKernel c L A) 0 := by
  classical
  let V (g : ℂ) := gmt20NativePotential P χ c v g j
  let z (g : ℂ) := P.scalarRatio (limitLocalValues c (V g))
  have hV₀ : V 0 = fun _ => 0 := gmt20NativePotential_zero P χ c v j
  have hz₀ : z 0 = 0 := by
    unfold z
    rw [hV₀, limitLocalValues_zero]
    change -(0 : ℂ) / (P.sqrtDisc : ℂ) = 0
    simp
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (Complex.I * P.sqrtDisc, -((w : ℤ) : ℂ) * P.sqrtDisc))
  let B := partialWick (P.shellCovariance c L j 0) (substitute (A - η • K))
  have hdegree (S : Finset (Fin (4 * irDim c L))) (hS : 4 < S.card) :
      (basis _).coord S (A - η • K) = 0 := by
    rw [map_sub, map_smul, hA S hS, shellQuartic_localQuadratic_coord_zero c L _ _ S (by omega),
      smul_zero, sub_zero]
  have hcarry : quarticKernel c L B = quarticKernel c L A := by
    have h := packet7C3QuarticKernel_stepLogCoefficient_one_of_degree_le
      c L (P.shellCovariance c L j 0) (A - η • K) hdegree
    rw [firstQuartic_stepLogCoefficient_one] at h
    calc
      quarticKernel c L B = quarticKernel c L (A - η • K) := h
      _ = quarticKernel c L A := by
        rw [show A - η • K = A + (-η) • K by rw [neg_smul, sub_eq_add_neg],
          quarticKernel_add_smul, quarticKernel_localQuadratic, mul_zero, add_zero]
  by_cases hm : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L
  · let u := (quadSet (irEquiv c L (⟨(0, 0), hm⟩, 1))
        (irEquiv c L (⟨(0, 0), hm⟩, -1))).map (phiEmb _)
    let l : Alg (irDim c L) →ₗ[ℂ] ℂ := (((L : ℂ)^2) ^ u.card / (L : ℂ)^2) • (basis _).coord u
    have hread (U : Alg (irDim c L)) : l U = quarticKernel c L U := by
      rw [quarticKernel_eq_weighted c U hm]
      simp only [l, u, LinearMap.smul_apply, smul_eq_mul, Finset.card_map]
    have hscalar : l 1 = 0 := by
      rw [← basis_empty]
      simp only [l, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self]
      rw [Finsupp.single_eq_of_ne (Finset.nonempty_iff_ne_empty.mp
        (Finset.Nonempty.map (f := phiEmb _) (quadSet_nonempty _ _))), mul_zero]
    have h := packet7C3Shell_log_hasDerivAt_of_input P c L j hV (congrFun hV₀ L) hz hz₀ l
    change HasDerivAt (fun g => l (gmt20NativePotential P χ c v g (j+1) L))
      (l (B - scalarPart B • (1 : Alg (irDim c L)))) 0 at h
    have hB : l (B - scalarPart B • (1 : Alg (irDim c L))) = quarticKernel c L A := by
      rw [map_sub, map_smul, hscalar, smul_zero, sub_zero, hread, hcarry]
    rw [hB] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g => (hread _).symm)
  · simp only [quarticKernel, dite_eq_right hm]
    simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)

end TiltedIsing.Impl.Reference

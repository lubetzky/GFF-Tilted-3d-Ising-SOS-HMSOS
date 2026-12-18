-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import Mathlib.Tactic

/-! # Carry of the uncontracted quartic at the free C.3 shell -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters

private theorem quarticShell_phiGen_shiftGen (m : ℕ) :
    (phiGen : Gen m →ₗ[ℂ] _).comp shiftGen = phiGen := by
  apply (Pi.basisFun ℂ (Fin (4*m))).ext
  intro i
  have hshift :
      shiftGen (Pi.basisFun ℂ (Fin (4*m)) i) =
        if hi : i.val < 2*m then
          Pi.single i 1 + Pi.single ⟨i.val + 2*m, by omega⟩ 1 else 0 := by
    unfold shiftGen
    rw [Module.Basis.constr_basis]
  rw [LinearMap.comp_apply, hshift]
  by_cases hi : i.val < 2*m
  · rw [dite_eq_left hi, map_add, phiGen_single i, phiGen_single,
      phiPart_of_le (i := ⟨i.val + 2*m, by omega⟩) (by simp), add_zero,
      ← single_eq_basisFun, phiGen_single i]
  · rw [dite_eq_right hi, map_zero, ← single_eq_basisFun, phiGen_single,
      phiPart_of_le (by omega)]

private theorem quarticShell_coord_projection {m : ℕ} (U : Finset (Fin (4*m)))
    (hU : ∀ i ∈ U, InPhiBlock i) (A : Alg m) :
    (basis m).coord U (ExteriorAlgebra.map (phiEmbedGen.comp phiGen) A) = (basis m).coord U A := by
  classical
  let F : Alg m →ₗ[ℂ] ℂ := ((basis m).coord U).comp
    (ExteriorAlgebra.map (phiEmbedGen.comp phiGen)).toLinearMap
  change F A = (basis m).coord U A
  refine LinearMap.congr_fun ((basis m).ext fun S => ?_) A
  change (basis m).coord U (ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (basis m S)) =
    (basis m).coord U (basis m S)
  by_cases hS : ∀ i ∈ S, InPhiBlock i
  · rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, ← phiEmbed,
      phiEmbed_map_phiGen_basis hS]
  · obtain ⟨i, hi, hf⟩ := not_forall₂.mp hS
    have hmap : ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (basis m S) = 0 := by
      rw [basis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
      obtain ⟨j,hj⟩ := (Finset.mem_image.mp (by rwa [Finset.image_orderEmbOfFin_univ S rfl] :
        i ∈ Finset.univ.image (S.orderEmbOfFin rfl)))
      refine (ExteriorAlgebra.ιMulti ℂ S.card).map_coord_zero j ?_
      rw [Function.comp_apply, hj.2, LinearMap.comp_apply, phiGen_single,
        phiPart_of_le (by simpa only [InPhiBlock, not_lt] using hf), map_zero]
    have hne : S ≠ U := fun he => hf (hU i (he ▸ hi))
    rw [hmap, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm]

/-- At exterior degree at most four, a finite Gaussian step carries each
quartic coefficient in the slow fields without a contraction. -/
theorem packet7C3QuarticCoord_wick_substitute_of_degree_le
    {m : ℕ} (C : Fin m → ℂ) (A : Alg m)
    (hA : ∀ S : Finset (Fin (4*m)), 4 < S.card → (basis m).coord S A = 0)
    (U : Finset (Fin (4*m))) (hU : U.card = 4) (hPhi : ∀ i ∈ U, InPhiBlock i) :
    (basis m).coord U (partialWick C (substitute A)) = (basis m).coord U A := by
  classical
  rw [← (basis m).sum_repr A]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hHigh : 4 < S.card
  · simp [← Module.Basis.coord_apply, hA _ hHigh]
  congr 1
  let v (i : Fin S.card) : Gen m := Pi.single (S.orderEmbOfFin rfl i) 1
  let w := (shiftGen : Gen m →ₗ[ℂ] Gen m) ∘ v
  have hs : (basis m) S = ExteriorAlgebra.ιMulti ℂ S.card v := basis_eq_ιMulti_self S
  have hsub : substitute (basis m S) = ExteriorAlgebra.ιMulti ℂ S.card w := by
    rw [hs, substitute, ExteriorAlgebra.map_apply_ιMulti]
  by_cases hEq : U.card = S.card
  · have h := firstQuartic_wick_eq_phiProjection C LinearMap.id w U hEq
    simp only [ExteriorAlgebra.map_id, AlgHom.id_apply] at h
    have he : ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (substitute (basis m S)) =
          ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (basis m S) := by
      rw [substitute, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        LinearMap.comp_assoc, quarticShell_phiGen_shiftGen]
    rw [hsub, h, ← hsub, he, quarticShell_coord_projection U hPhi]
  · have hSmall : S.card < U.card := by omega
    let Y := substitute (basis m S)
    change (basis m).coord U (partialWick C Y) = _
    rw [← (basis m).sum_repr Y]
    simp only [Y, map_sum, map_smul]
    have hzero (T : Finset (Fin (4*m))) :
        (basis m).repr (substitute (basis m S)) T • (basis m).coord U (partialWick C (basis m T)) = 0 := by
      by_cases hT : T.card = S.card
      · rw [partialWick, Module.Basis.constr_basis]
        split_ifs
        · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (by
              intro h
              have hc := Finset.card_filter_le (s := T) (p := InPhiBlock)
              rw [← h, hT] at hc
              omega), smul_zero, smul_zero]
        · rw [map_zero, smul_zero]
      · have hT' := firstQuartic_coord_ιMulti_eq_zero w
          (LinearMap.id : Gen m →ₗ[ℂ] Gen m) T hT
        rw [ExteriorAlgebra.map_id, AlgHom.id_apply, ← hsub, Module.Basis.coord_apply] at hT'
        rw [hT', zero_smul]
    rw [Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun h => hEq (congrArg Finset.card h))]
    exact Finset.sum_eq_zero fun T _ => by simpa only [Module.Basis.coord_apply] using hzero T

private theorem quarticShell_coord_rescaleEven {m : ℕ} (a : ℂ) (A : Alg m)
    (U : Finset (Fin (4*m))) :
    (basis m).coord U (rescaleEven a A) = a^(U.card / 2) * (basis m).coord U A := by
  classical
  let b := basis m
  have h : (b.coord U).comp (rescaleEven a) = a^(U.card / 2) • b.coord U := by
    apply b.ext
    intro S
    simp only [b, LinearMap.comp_apply, rescaleEven, Module.Basis.constr_basis, map_smul,
      LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with hSU
    · subst S
      rfl
    · simp
  exact LinearMap.congr_fun h A

/-- The order-one connected coefficient carries the finite local quartic
through a native Gaussian shell. All contractions in that coefficient
lower the exterior degree. -/
theorem packet7C3QuarticKernel_stepLogCoefficient_one_of_degree_le
    (c L : ℝ) (C : Fin (irDim c L) → ℂ) (A : Alg (irDim c L))
    (hA : ∀ S : Finset (Fin (4*irDim c L)), 4 < S.card → (basis _).coord S A = 0) :
    quarticKernel c L (stepLogCoefficient C (substitute A) 1) = quarticKernel c L A := by
  classical
  rw [firstQuartic_stepLogCoefficient_one, quarticKernel, quarticKernel]
  split_ifs with h
  · let U := packet7C3QuarticSupport c L (0, 0) h
    have hPhi : ∀ i ∈ U, InPhiBlock i := by
      intro i hi
      simp only [U, packet7C3QuarticSupport, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp only [InPhiBlock, phiIdx, Fin.val_mk] <;>
        have := (irEquiv c L (⟨(0, 0), h⟩, (1 : ℤˣ))).isLt <;>
        have := (irEquiv c L (⟨(0, 0), h⟩, (-1 : ℤˣ))).isLt <;>
        split_ifs <;> omega
    exact congrArg (fun z : ℂ => (L : ℂ)^6 * z)
      (packet7C3QuarticCoord_wick_substitute_of_degree_le C A hA U
        (packet7C3QuarticSupport_card c L (0, 0) h) hPhi)
  · rfl

/-- The finite quartic readout of the prepared native shell is the
incoming quartic divided by the square of the outgoing field ratio.
The kinetic subtraction has zero quartic readout. -/
theorem packet7C3QuarticKernel_nativeShellInput
    (P : GMT20Parameters) (c L : ℝ) (z : ℂ) (V : Alg (irDim c L)) :
    quarticKernel c L (gmt20NativeShellInput P c L z V) =
      quarticKernel c L V / (1 + z)^2 := by
  classical
  have hrs (a : ℂ) (X : Alg (irDim c L)) :
      quarticKernel c L (rescaleEven a X) = a^2 * quarticKernel c L X := by
    unfold quarticKernel
    split_ifs with h
    · let U := packet7C3QuarticSupport c L (0, 0) h
      change (L : ℂ)^6 * (basis _).coord U (rescaleEven a X) =
        a^2 * ((L : ℂ)^6 * (basis _).coord U X)
      rw [quarticShell_coord_rescaleEven, show U.card = 4 from packet7C3QuarticSupport_card c L _ h]
      ring
    · rw [mul_zero]
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  change quarticKernel c L (rescaleEven (1 + z)⁻¹ (V - K)) = _
  have hsub : V - K = V + (-1 : ℂ) • K := by rw [neg_one_smul, sub_eq_add_neg]
  have hK : quarticKernel c L K = 0 := quarticKernel_localQuadratic c L _ _
  rw [hrs, hsub, quarticKernel_add_smul, hK, mul_zero, add_zero, inv_pow, div_eq_mul_inv, mul_comm]

/-- The order-one coefficient of the actual prepared C.3 step carries
the quartic in the outgoing field units. The degree guard is on the
prepared input whose activity coefficient is being read. -/
theorem packet7C3QuarticKernel_nativeShell_orderOne_of_degree_le
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (z : ℂ) (V : Alg (irDim c L))
    (hDegree : ∀ S : Finset (Fin (4*irDim c L)), 4 < S.card →
      (basis _).coord S (gmt20NativeShellInput P c L z V) = 0) :
    quarticKernel c L (stepLogCoefficient (P.shellCovariance c L j z)
      (substitute (gmt20NativeShellInput P c L z V)) 1) =
      quarticKernel c L V / (1 + z)^2 := by
  rw [packet7C3QuarticKernel_stepLogCoefficient_one_of_degree_le _ _ _ _ hDegree,
    packet7C3QuarticKernel_nativeShellInput]

end TiltedIsing.Impl.Reference

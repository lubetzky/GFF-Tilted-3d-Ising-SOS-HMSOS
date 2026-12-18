-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedWord
import TiltedIsing.Impl.Reference.SquareChartUnaryPlacement
import TiltedIsing.Impl.Reference.SquareChartUnaryWick
import TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import TiltedIsing.Impl.Reference.SquareChartUnaryDensity
import Mathlib.Tactic

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem scalarAugmentation_empty_wedge {n m : ℕ} (hn : n = 0)
    (y : Fin n → GeneratorSpace m) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ n y) = 1 := by
  subst n
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]

/-- The fully contracted one-vertex Wick form is bounded at the native
shell scale. The ordered derivatives all stay in the contracted block. -/
theorem wardUnaryScalar_point_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (hDirs : ∀ l, (dirs l).length ≤ 2) (x : Fin f → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let V i := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (x i)
    let X := ExteriorAlgebra.ιMulti ℂ f V
    let R := ((2 : ℝ)^j)⁻¹
    ‖scalarPart (partialWick (nativeReceivingCovariance D g L j) (substitute X))‖ ≤
      (16*(384/Real.pi^2))^(f/2) * R^(f/2 + ordinaryJetOrder dirs) := by
  classical
  intro c T a E V X R
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  let F i := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (x i)
  let A (K : Finset (Fin f)) := gaussianCovarianceJointCumulant C
    (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
      (fun l => if l ∈ K then (0, phiGen (V l)) else (F l, 0)))
  let obs : _ →ₗ[ℂ] ℂ := (scalarPart (m := irDim c L)).comp phiEmbed.toLinearMap
  have hExpand : partialWick (nativeReceivingCovariance D g L j) (substitute X) =
      phiEmbed (∑ K : Finset (Fin f), A K) := by
    let y : Fin 1 → (Fin f ⊕ Fin 0) → ℝ × ℝ := fun _ => Sum.elim x Fin.elim0
    have h := nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum
      (f := fun _ : Fin 1 => f) c L T a C (fun _ => β) (fun _ i => (dirs i).map E) y
    have h' : gaussianCovarianceJointCumulant C (fun _ : Fin 1 => splitAlg (substitute X)) =
        ∑ K, A K := by
      refine h.trans ?_
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Finset (Fin f)))
      intro K
      congr 1
      funext i
      rw [show K i = K 0 by rw [Fin.eq_zero i]]
      rfl
    rw [← h', gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
    exact LinearMap.congr_fun (partialWick_eq_external (nativeReceivingCovariance D g L j)) (substitute X)
  have hRet (K : Finset (Fin f)) (hK : K ≠ ∅) : obs (A K) = 0 := by
    by_cases hb : firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) Kᶜ) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) Kᶜ) .fastBlack
    · obtain ⟨e, hB, hW, hK', _⟩ := nativeSquareUnaryPlacement_of_balanced β K hb
      obtain ⟨z, _, hEq⟩ := nativeSquareUnarySubset_eq_det D g j L β dirs K e hB hW hK'
      change obs (A K) = _
      rw [show A K = _ from hEq x]
      simp only [obs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, scalarPart_phiEmbed, map_smul]
      rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
      simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
        ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
      rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hK)), smul_zero]
    · rw [show A K = 0 from nativeSquareUnarySubset_eq_zero_of_unbalanced D g j L β dirs K x hb,
        map_zero]
  rw [hExpand]
  change ‖obs (∑ K, A K)‖ ≤ _
  rw [map_sum, Finset.sum_eq_single ∅ (fun K _ hK => hRet K hK) (by simp)]
  by_cases hb : firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) (∅ : Finset (Fin f))ᶜ) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) (∅ : Finset (Fin f))ᶜ) .fastBlack
  · obtain ⟨e, hB, hW, hK, hOrder⟩ := nativeSquareUnaryPlacement_of_balanced β ∅ hb
    obtain ⟨z, hz1, hEq⟩ := nativeSquareUnarySubset_eq_det D g j L β dirs ∅ e hB hW hK
    rw [show A ∅ = _ from hEq x]
    simp only [obs, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      scalarPart_phiEmbed, map_smul, smul_eq_mul, norm_mul, hz1, one_mul,
      scalarAugmentation_empty_wedge (Finset.card_empty (α := Fin f)), mul_one]
    let d (i : Fin (f/2)) := dirs (e (.inl (.inl i)))
    let e' (i : Fin (f/2)) := dirs (e (.inl (.inr i)))
    have hJ : (∑ i, (d i).length) + (∑ i, (e' i).length) = ordinaryJetOrder dirs := by
      letI : IsEmpty (Fin ((∅ : Finset (Fin f)).card)) := Fin.isEmpty_iff.mpr Finset.card_empty
      have hZero : (∑ l : Fin ((∅ : Finset (Fin f)).card), (dirs (e (.inr l))).length) = 0 :=
        Finset.sum_of_isEmpty _
      have h := hOrder dirs
      rw [show ordinaryJetOrder (fun l => dirs (e (.inr l))) = 0 from hZero, Nat.zero_add] at h
      exact h
    have hDet := norm_nativeSquareUnaryDet_le D g j hL hz
      (fun i => (β (e (.inl (.inl i)))).1) (fun i => (β (e (.inl (.inr i)))).1)
      (fun i => x (e (.inl (.inl i)))) (fun i => x (e (.inl (.inr i)))) d e'
      (fun i => hDirs _) (fun i => hDirs _)
    refine hDet.trans_eq ?_
    change _ * R^(f/2 + ((∑ i, (d i).length) + ∑ i, (e' i).length)) = _
    rw [hJ, Finset.card_empty, Nat.sub_zero]
  · rw [show A ∅ = 0 from nativeSquareUnarySubset_eq_zero_of_unbalanced D g j L β dirs ∅ x hb,
      map_zero, norm_zero]
    positivity

end TiltedIsing.Impl.RG.Weak51.WardMerger

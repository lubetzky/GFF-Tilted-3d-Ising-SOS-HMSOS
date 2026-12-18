-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartUnaryWick
import TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import TiltedIsing.Impl.RG.FirstTreesActualChoices
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # The proper retained subsets of the one-vertex native shell -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The unary expansion consists of the no-contraction carry and the
proper even retained subsets. The empty retained subset is included
here so it can be read in the scalar channel separately. -/
theorem nativeSquareUnary_cumulant_eq_carry_add_properSubsets
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (x : Fin f → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2 * L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let V i := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (x i)
    let F i := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (x i)
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let subset (K : Finset (Fin f)) := gaussianCovarianceJointCumulant C
      (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
        (fun i => if i ∈ K then (0, phiGen (V i)) else (F i, 0)))
    gaussianCovarianceJointCumulant C
      (fun _ : Fin 1 => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ f V))) =
      ExteriorAlgebra.ιMulti ℂ f (phiGen ∘ V) + ∑ K : NativeUnarySubset f, subset K.val := by
  classical
  intro c T a E V F C subset
  let keepAll : Finset (Fin f) := Finset.univ
  have hExpand : gaussianCovarianceJointCumulant C
      (fun _ : Fin 1 => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ f V))) = ∑ K, subset K := by
    let y : Fin 1 → (Fin f ⊕ Fin 0) → ℝ × ℝ := fun _ => Sum.elim x Fin.elim0
    have h := nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum
      (f := fun _ : Fin 1 => f) c L T a C (fun _ => β) (fun _ i => (dirs i).map E) y
    dsimp only at h
    refine h.trans ?_
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Finset (Fin f)))
    intro K
    congr 1
    funext i
    rw [show K i = K 0 by rw [Fin.eq_zero i]]
    rfl
  have hCarry : subset keepAll = ExteriorAlgebra.ιMulti ℂ f (phiGen ∘ V) := by
    unfold subset
    simp only [keepAll, Finset.mem_univ, ite_true]
    rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
    have hX : ExteriorAlgebra.ιMulti ℂ f (fun i => (0, phiGen (V i))) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace (irDim c L)) _)
          (ExteriorAlgebra.ιMulti ℂ f (phiGen ∘ V)) := by
      rw [ExteriorAlgebra.map_apply_ιMulti]
      rfl
    rw [hX, ← one_mul (ExteriorAlgebra.map _ _), ← map_one
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace (irDim c L)) (GeneratorSpace (irDim c L)))),
      externalCovarianceFunctional_separated]
    rw [gaussianCovarianceFunctional_one', one_smul]
  have oddZero (K : Finset (Fin f)) (hK : ¬ Even K.card) : subset K = 0 := by
    refine nativeSquareUnarySubset_eq_zero_of_unbalanced D g j L β dirs K x ?_
    intro hb
    obtain ⟨p, _, _, _, _⟩ := nativeSquareUnaryPlacement_of_balanced β K hb
    have h := Fintype.card_congr p
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    obtain ⟨k, hk⟩ := hf
    exact hK ⟨k - ((f-K.card)/2), by omega⟩
  let S := (Finset.univ : Finset (Finset (Fin f))).filter (fun K => K.card < f ∧ Even K.card)
  have hSub : (∑ K ∈ S, subset K) = ∑ K : NativeUnarySubset f, subset K.val := by
    rw [← Finset.sum_attach, Finset.attach_eq_univ]
    let e : {K // K ∈ S} ≃ NativeUnarySubset f := Equiv.subtypeEquivRight (fun K => by simp [S])
    exact Fintype.sum_equiv e (fun K => subset K.val) (fun K => subset K.val) (fun _ => rfl)
  have hNot : keepAll ∉ S := by simp [keepAll, S]
  have hRest : ∑ K, subset K = ∑ K ∈ insert keepAll S, subset K := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro K _ hK
    apply oddZero K
    intro he
    have hp : K ≠ keepAll := fun e => hK (e ▸ Finset.mem_insert_self _ _)
    have hlt : K.card < f := by
      have hs : K ⊂ (Finset.univ : Finset (Fin f)) :=
        (Finset.ssubset_iff_subset_ne).2 ⟨Finset.subset_univ _, hp⟩
      simpa using Finset.card_lt_card hs
    exact hK (Finset.mem_insert_of_mem (by simp [S, hlt, he]))
  rw [hExpand, hRest, Finset.sum_insert hNot, hSub, hCarry]

/-- In the native Grassmann algebra, the proper retained subsets give
the partial Wick update after removal of the uncontracted carry. The
empty retained subset is still present and contributes only to the
scalar coordinate. -/
theorem nativeSquareUnary_properSubsets_eq_partialWick_sub
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (x : Fin f → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2 * L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let V i := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (x i)
    let F i := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (x i)
    let C := nativeReceivingCovariance D g L j
    let X := ExteriorAlgebra.ιMulti ℂ f V
    let subset (K : Finset (Fin f)) := phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
        (fun i => if i ∈ K then (0, phiGen (V i)) else (F i, 0))))
    (∑ K : NativeUnarySubset f, subset K.val) = partialWick C (substitute X) - X := by
  intro c T a E V F C X subset
  have hSplit := congrArg phiEmbed
    (nativeSquareUnary_cumulant_eq_carry_add_properSubsets D g j L hf β dirs x)
  simp only [map_add, map_sum] at hSplit
  have hUpdate :
      phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun _ : Fin 1 => splitAlg (substitute X))) = partialWick C (substitute X) := by
    rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
    exact (LinearMap.congr_fun (partialWick_eq_external C) (substitute X)).symm
  have hCarry : phiEmbed (ExteriorAlgebra.ιMulti ℂ f (phiGen ∘ V)) = X := by
    rw [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext l
    simp only [Function.comp_apply, V, nativeOrdinaryOccurrenceJet, map_sum, map_smul,
      SiteCluster.phiEmbedGen_phiGen_phiIdx]
  change phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun _ : Fin 1 => splitAlg (substitute X))) =
    phiEmbed (ExteriorAlgebra.ιMulti ℂ f (phiGen ∘ V)) +
      ∑ K : NativeUnarySubset f, subset K.val at hSplit
  rw [hUpdate, hCarry] at hSplit
  calc
    _ = (X + ∑ K : NativeUnarySubset f, subset K.val) - X := by abel
    _ = _ := by rw [← hSplit]

end TiltedIsing.Impl.Reference.Packet7R1

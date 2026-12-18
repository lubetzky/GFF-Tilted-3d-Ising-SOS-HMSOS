-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteResummation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRowSum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVScalarTaylor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Polarization with independent labels at every positive source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem allWord_sum_diagonal_of_symmetric
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} (u : Fin m → X)
    (D : ContinuousMultilinearMap ℂ (fun _ : Fin m => X) ℂ)
    (hSymm : ∀ π : Equiv.Perm (Fin m), D (u ∘ π) = D u) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      (-1 : ℂ)^S.card * D (fun _ => ∑ j ∈ Finset.univ \ S, u j)) = (m.factorial : ℂ) * D u := by
  classical
  let U : Finset (Fin m) := Finset.univ
  let R (b : Fin m → Fin m) := U.image b
  let diag (S : Finset (Fin m)) := D (fun _ => ∑ j ∈ U \ S, u j)
  have hDiag (S : Finset (Fin m)) : diag S =
      ∑ b : Fin m → Fin m, if S ⊆ U \ R b then D (u ∘ b) else 0 := by
    have hsum : (∑ j ∈ U \ S, u j) = ∑ j : Fin m, if j ∉ S then u j else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [U]
    simp only [diag,hsum]
    rw [show D (fun _ => ∑ j : Fin m, if j ∉ S then u j else 0) =
      D.toMultilinearMap (fun _ => ∑ j : Fin m, if j ∉ S then u j else 0) from rfl,
      MultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hiff : S ⊆ U \ R b ↔ ∀ j, b j ∉ S := by
      constructor
      · intro h j hj
        exact (Finset.mem_sdiff.mp (h hj)).2 (Finset.mem_image_of_mem b (Finset.mem_univ j))
      · intro h j hj
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        rintro hb
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
        exact h i hj
    by_cases hb : S ⊆ U \ R b
    · rw [if_pos hb]
      exact congrArg D (funext fun i => if_pos (hiff.mp hb i))
    · obtain ⟨i,hi⟩ := not_forall.mp (mt hiff.mpr hb)
      rw [if_neg hb]
      apply D.map_coord_zero i
      exact if_neg hi
  have hsign (b : Fin m → Fin m) :
      (∑ S ∈ U.powerset, (-1 : ℂ)^S.card * (if S ⊆ U \ R b then D (u ∘ b) else 0)) =
        if Function.Surjective b then D (u ∘ b) else 0 := by
    let V := U \ R b
    have hV : V ⊆ U := Finset.sdiff_subset
    have hFilt : V.powerset ⊆ U.powerset := Finset.powerset_mono.mpr hV
    rw [← Finset.sum_subset hFilt (fun a ha hav => by
      have hn : ¬ a ⊆ V := fun h => hav (Finset.mem_powerset.mpr h)
      rw [if_neg hn,mul_zero])]
    have hterm (S : Finset (Fin m)) (hS : S ∈ V.powerset) :
        (-1 : ℂ)^S.card * (if S ⊆ U \ R b then D (u ∘ b) else 0) =
          (-1 : ℂ)^S.card * D (u ∘ b) := by rw [if_pos (Finset.mem_powerset.mp hS)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hbin : (∑ S ∈ V.powerset, (-1 : ℂ)^S.card) = (0 : ℂ)^V.card := by
      rw [show (0 : ℂ)^V.card = ∏ j ∈ V, (1 + (-1 : ℂ)) by simp]
      rw [Finset.prod_one_add]
      simp only [Finset.prod_const]
    rw [hbin]
    by_cases h : Function.Surjective b
    · have hR : R b = U := by
        ext j
        obtain ⟨i,rfl⟩ := h j
        simp [R,U,Finset.mem_image_of_mem b (Finset.mem_univ i)]
      simp [h,hR,V]
    · have hVne : V.Nonempty := by
        obtain ⟨j,hj⟩ := not_forall.mp h
        refine ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
        rintro hj'
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj'
        exact hj ⟨i,hi⟩
      simp [h,zero_pow (Finset.card_ne_zero.mpr hVne)]
  calc
    _ = ∑ b : Fin m → Fin m, if Function.Surjective b then D (u ∘ b) else 0 := by
      change (∑ S ∈ U.powerset, (-1 : ℂ)^S.card * diag S) = _
      simp_rw [hDiag, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => hsign b
    _ = ∑ π : Equiv.Perm (Fin m), D (u ∘ π) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
        (t := Finset.univ.filter (fun b : Fin m → Fin m => Function.Surjective b))
        (f := fun π => D (u ∘ π)) (g := fun b => D (u ∘ b))
        (fun π _ => (π : Fin m → Fin m)) ?_ ?_ ?_ ?_
      · exact fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,π.surjective⟩
      · intro a _ b _ hab
        exact Equiv.ext fun i => congrFun hab i
      · intro b hb
        have hs := (Finset.mem_filter.mp hb).2
        exact ⟨Equiv.ofBijective b ⟨(Finite.injective_iff_surjective (f := b)).mpr hs,hs⟩,
          Finset.mem_univ _,rfl⟩
      · intros
        rfl
    _ = _ := by simp only [hSymm,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

/-- Recover the Taylor coefficient on the ordered labels using finitely
many diagonal lines. Coincident physical edges still have independent
labels in the inclusion-exclusion. -/
theorem allWord_sourceTaylor_polarization
    {E : Finset CoefficientRgEdge} (g : CoefficientRgFiniteSource E → ℂ)
    (hg : AnalyticAt ℂ g 0) (m : ℕ) (w : Fin m → E) :
    let u (S : Finset (Fin m)) : CoefficientRgFiniteSource E := ∑ j ∈ Finset.univ \ S, Pi.single (w j) 1
    let diag (a : CoefficientRgFiniteSource E) := iteratedDeriv m (fun t : ℂ => g (t • a)) 0
    coefficientRgSourceTaylorReadout g w =
      ((m.factorial : ℂ)⁻¹)^2 *
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℂ)^S.card * diag (u S) := by
  intro u diag
  let v (j : Fin m) : CoefficientRgFiniteSource E := Pi.single (w j) 1
  let D := iteratedFDeriv ℂ m g 0
  have h := allWord_sum_diagonal_of_symmetric v D
    (fun π => hg.contDiffAt.iteratedFDeriv_comp_perm v π)
  have hdiag (S : Finset (Fin m)) : diag (u S) = D (fun _ => u S) :=
    analyticIteratedDeriv_sourceLine hg (u S) m
  simp only [hdiag]
  change (m.factorial : ℂ)⁻¹ * D v = (↑m.factorial : ℂ)⁻¹ ^ 2 *
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℂ)^S.card *
      D (fun _ => ∑ j ∈ Finset.univ \ S, v j)
  rw [h]
  have hn : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAlternatingRows
import Mathlib.Tactic

/-! # Exterior signs in the ordered moving ultraviolet coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

private theorem ultravioletWordLabels_flavor {I : Type*} {k : ℕ}
    (v : Fin k → I) (b : I → Bool) (w : Fin k → Fin 2) (i : Fin k) :
    infraredLabelFlavor (ultravioletWordLabels v b w i).1 = w i := by
  apply Fin.ext
  cases hb : b (v i) <;>
    simp [ultravioletWordLabels, hb, infraredLabelFlavor, jetBlackLabel, jetWhiteLabel] <;> omega

private theorem ultravioletWordLabels_colour {I : Type*} {k : ℕ}
    (v : Fin k → I) (b : I → Bool) (w : Fin k → Fin 2) (i : Fin k) :
    ((ultravioletWordLabels v b w i).1.val % 2 == 0) = b (v i) := by
  cases hb : b (v i) <;> simp [ultravioletWordLabels, hb, jetBlackLabel, jetWhiteLabel]

private theorem ultravioletGroupedSiteRows_eq_at_word
    {Γ : AddSubgroup (ℤ × ℤ)} {d n : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → (ℤ × ℤ) ⧸ Γ)
    (c : Finset (Fin (2 * d)) → ℂ)
    (hx : Function.Injective (fun j => (x j, b j)))
    (v : Fin (n + 2) → Fin (2 * d)) (w : Fin (n + 2) → Fin 2) :
    let U := Finset.univ.image v
    lastMode_ultravioletGroupedSiteRows b x c n (ultravioletWordLabels v b w) (x ∘ v) =
      if h : U.card = n + 2 then
        if ⇑(U.orderEmbOfFin h) = v then c U else 0
      else 0 := by
  intro U
  unfold lastMode_ultravioletGroupedSiteRows
  have hmatch (S : Finset (Fin (2 * d))) (h : S.card = n + 2)
      (u : Fin (n + 2) → Fin 2) :
      (ultravioletWordLabels (S.orderEmbOfFin h) b u = ultravioletWordLabels v b w ∧
        x ∘ S.orderEmbOfFin h = x ∘ v) ↔
      ⇑(S.orderEmbOfFin h) = v ∧ u = w := by
    constructor
    · rintro ⟨ha, hp⟩
      refine ⟨funext fun i => hx (Prod.ext (congrFun hp i) ?_), funext fun i => ?_⟩
      · change b (S.orderEmbOfFin h i) = b (v i)
        rw [← ultravioletWordLabels_colour (S.orderEmbOfFin h) b u i,
          ← ultravioletWordLabels_colour v b w i, congrFun ha i]
      · rw [← ultravioletWordLabels_flavor (S.orderEmbOfFin h) b u i,
          ← ultravioletWordLabels_flavor v b w i, congrFun ha i]
    · rintro ⟨he, rfl⟩
      simp only [he, and_self]
  have himage (S : Finset (Fin (2 * d))) (h : S.card = n + 2) :
      Finset.univ.image (S.orderEmbOfFin h) = S := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change j ∈ Set.range (S.orderEmbOfFin h) ↔ j ∈ S
    rw [Finset.range_orderEmbOfFin]
    rfl
  rw [Finset.sum_eq_single U]
  · by_cases h : U.card = n + 2
    · rw [dite_eq_left h, dite_eq_left h]
      dsimp only
      simp_rw [hmatch, ite_and]
      split_ifs <;> simp
    · rw [dite_eq_right h, dite_eq_right h]
  · intro S _ hSU
    split_ifs with h
    · have hne : ⇑(S.orderEmbOfFin h) ≠ v := by
        intro he
        apply hSU
        rw [← himage S h, he]
      simp only [hmatch, hne, false_and, ite_false, Finset.sum_const_zero]
    · rfl
  · exact fun h => (h (Finset.mem_univ U)).elim

/-- The full signed permutation sum of the grouped coefficients equals
the exterior coordinate of the ordered word. Repeated generators give
zero before summing over the root site (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletGroupedSiteRows_signedPermSum
    {Γ : AddSubgroup (ℤ × ℤ)} {d n : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → (ℤ × ℤ) ⧸ Γ)
    (c : Finset (Fin (2 * d)) → ℂ)
    (hx : Function.Injective (fun j => (x j, b j)))
    (v : Fin (n + 2) → Fin (2 * d)) (w : Fin (n + 2) → Fin 2) :
    let U := Finset.univ.image v
    (∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℂ) *
      lastMode_ultravioletGroupedSiteRows b x c n
        (ultravioletWordLabels (v ∘ σ) b (w ∘ σ)) (x ∘ (v ∘ σ))) =
      (monomialBasis d).coord U
        (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (v j) 1)) * c U := by
  intro U
  have himage (σ : Equiv.Perm (Fin (n + 2))) : Finset.univ.image (v ∘ σ) = U := by
    ext j
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, h⟩ => ⟨σ i, h⟩,
      fun ⟨i, h⟩ => ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using h⟩⟩
  simp_rw [ultravioletGroupedSiteRows_eq_at_word b x c hx, himage]
  by_cases hi : Function.Injective v
  · have hU : U.card = n + 2 := by
      rw [← Fintype.card_fin (n + 2), ← Finset.card_univ, ← Finset.card_image_of_injective _ hi]
    let e := U.orderIsoOfFin hU
    let f : Fin (n + 2) ≃ U := Equiv.ofBijective
      (fun j => ⟨v j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => hi (congrArg Subtype.val h), by
        rintro ⟨j, hj⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
        exact ⟨i, Subtype.ext hi⟩⟩
    let σ := e.toEquiv.trans f.symm
    have he : ⇑(U.orderEmbOfFin hU) = v ∘ σ := by
      funext j
      exact congrArg Subtype.val (f.apply_symm_apply (e j)).symm
    simp only [dite_eq_left hU]
    rw [Finset.sum_eq_single σ]
    · rw [ite_eq_left he]
      congr 1
      have hv : v = (U.orderEmbOfFin hU) ∘ σ.symm := by
        rw [he, Function.comp_assoc]
        simp
      have hwedge :
          ExteriorAlgebra.ιMulti ℂ (n + 2)
            (fun j => Pi.single (U.orderEmbOfFin hU j) 1) = monomialBasis d U := by
        rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * d))) hU,
          ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
        congr 1
        funext j
        simp [Pi.basisFun_apply]
      have hperm := (ExteriorAlgebra.ιMulti ℂ (n + 2) (M := GeneratorSpace d)).map_perm
        (fun j => Pi.single (U.orderEmbOfFin hU j) 1) σ.symm
      have hw : (fun j => (Pi.single (v j) 1 : GeneratorSpace d)) =
          (fun j => Pi.single (U.orderEmbOfFin hU j) 1) ∘ σ.symm := by
        exact funext fun j => congrArg (fun k => Pi.single k 1) (congrFun hv j)
      rw [hw, hperm, hwedge, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, map_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one, Equiv.Perm.sign_symm]
    · intro π _ hne
      have hm : ⇑(U.orderEmbOfFin hU) ≠ v ∘ π := by
        intro h
        apply hne
        apply Equiv.ext
        intro j
        exact hi ((congrFun h j).symm.trans (congrFun he j))
      simp [hm]
    · exact fun h => (h (Finset.mem_univ σ)).elim
  · have hcard : U.card ≠ n + 2 := by
      intro h
      apply hi
      have hj := Finset.card_image_iff.mp (show U.card = (Finset.univ : Finset (Fin (n + 2))).card by simpa using h)
      exact fun i j hij => hj (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hv : ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => (Pi.single (v j) 1 : GeneratorSpace d)) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _
        (fun h => hi (Function.Injective.of_comp (f := fun j => Pi.single j 1) h))
    simp [hcard, hv]

end TiltedIsing.Impl.Transfer

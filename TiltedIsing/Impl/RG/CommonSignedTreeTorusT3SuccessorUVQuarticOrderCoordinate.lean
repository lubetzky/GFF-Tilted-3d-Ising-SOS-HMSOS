-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Berezin
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic.Ring

/-! # Collecting the signed incoming orders of a quartic -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- The complete sum of labelled incoming orders is the actual
Grassmann coordinate on the ordered support. The generator index
may be any finite physical mode index. -/
theorem uvQuarticOrderSum_eq_coordinate {d : ℕ}
    (I : Finset (Fin (2 * d))) (hI : I.card = 4) (v : Fin 4 → GeneratorSpace d) :
    (∑ σ : Equiv.Perm (Fin 4), (σ.sign : ℂ) * ∏ i, v i (I.orderEmbOfFin hI (σ i))) =
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4 v) := by
  let a := I.orderEmbOfFin hI
  let L : GeneratorSpace d →ₗ[ℂ] (Fin 4 → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (a i)
  let F := (monomialBasis d).coord I |>.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ 4)
  let G := Matrix.detRowAlternating.compLinearMap L
  have hAlt : F = G := by
    apply (Pi.basisFun ℂ (Fin (2 * d))).ext_alternating
    intro f hf
    let J := (Finset.univ : Finset (Fin 4)).image f
    have hJ : J.card = 4 := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    let b := J.orderEmbOfFin hJ
    let e : Fin 4 ≃ ↥J := Equiv.ofBijective
      (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun _ _ h => hf (congrArg Subtype.val h), fun j => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
        exact ⟨i, Subtype.ext hi⟩⟩
    let σ := e.trans (J.orderIsoOfFin hJ).toEquiv.symm
    have hfb : f = b ∘ σ := by
      funext i
      change (e i).val = ((J.orderIsoOfFin hJ)
        ((J.orderIsoOfFin hJ).toEquiv.symm (e i))).val
      exact congrArg Subtype.val ((J.orderIsoOfFin hJ).toEquiv.apply_symm_apply (e i)).symm
    rw [hfb]
    change F ((fun i => (Pi.basisFun ℂ (Fin (2 * d))) (b i)) ∘ σ) =
      G ((fun i => (Pi.basisFun ℂ (Fin (2 * d))) (b i)) ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    simp only [Pi.basisFun_apply]
    change (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
      (fun i => Pi.single (b i) 1)) = (Matrix.of (fun i j => (Pi.single (b i) 1 : GeneratorSpace d) (a j))).det
    rw [← Reference.monomialBasis_eq_ιMulti hJ b.strictMono (Finset.orderEmbOfFin_mem J hJ)]
    by_cases h : I = J
    · have hC : (monomialBasis d).coord I (monomialBasis d J) = 1 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, h, Finsupp.single_eq_same]
      have hba : (b : Fin 4 → Fin (2 * d)) = a :=
        Finset.orderEmbOfFin_unique hI (fun i => h.symm ▸ Finset.orderEmbOfFin_mem J hJ i)
          b.strictMono
      rw [hC]
      have hM : (Matrix.of (fun i j => (Pi.single (b i) 1 : GeneratorSpace d) (a j))) = 1 := by
        ext i j
        change (Pi.single (b i) 1 : GeneratorSpace d) (a j) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
        rw [congrFun hba i]
        by_cases hij : i = j
        · subst j
          simp
        · rw [Matrix.one_apply_ne hij, Pi.single_eq_of_ne (fun h => hij (a.injective h.symm))]
      rw [hM, Matrix.det_one]
    · rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne h]
      have hn : ¬ I ⊆ J := fun hs => h (Finset.eq_of_subset_of_card_le hs (hJ.trans hI.symm).le)
      obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hn
      let j := (I.orderIsoOfFin hI).symm ⟨x, hxI⟩
      have hx : a j = x :=
        congrArg Subtype.val ((I.orderIsoOfFin hI).toEquiv.apply_symm_apply ⟨x, hxI⟩)
      symm
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      change (Pi.single (b i) 1 : GeneratorSpace d) (a j) = 0
      rw [hx]
      exact Pi.single_eq_of_ne (fun he : x = b i =>
        hxJ (he.symm ▸ Finset.orderEmbOfFin_mem J hJ i)) _
  have h := DFunLike.congr_fun hAlt v
  change (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4 v) =
    (Matrix.of (fun i j => v i (a j))).det at h
  let M : Matrix (Fin 4) (Fin 4) ℂ := fun i j => v i (a j)
  change _ = M.det at h
  rw [← Matrix.det_transpose M, Matrix.det_apply'] at h
  exact h.symm

/-- Collect the complete four-slot product at one common ordered
test. A mask on the original incoming orders contributes its signed
complement, with the native quartic divisor left in place. -/
theorem uvQuarticOrderWindow_eq_coordinate_sub_omitted {d : ℕ}
    (I : Finset (Fin (2 * d))) (hI : I.card = 4) (v : Fin 4 → GeneratorSpace d)
    (W : Finset (Equiv.Perm (Fin 4))) (B : ℂ) :
    let row (σ : Equiv.Perm (Fin 4)) :=
      B * ((σ.sign : ℂ) * ∏ i, v i (I.orderEmbOfFin hI (σ i))) /
        ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ))
    (∑ σ ∈ W, row σ) =
      B * (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4 v) /
        ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ)) -
      ∑ σ ∈ Finset.univ \ W, row σ := by
  intro row
  have h : (∑ σ, row σ) =
      B * (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4 v) /
        ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ)) := by
    simp only [row, ← Finset.sum_div, ← Finset.mul_sum, uvQuarticOrderSum_eq_coordinate I hI v]
  rw [← h, ← Finset.sum_sdiff (Finset.subset_univ W) (f := row), add_sub_cancel_left]

end TiltedIsing.Impl.RG.Packet3

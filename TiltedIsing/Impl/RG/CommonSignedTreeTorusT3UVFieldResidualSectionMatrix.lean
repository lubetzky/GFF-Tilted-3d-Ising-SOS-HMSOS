-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionCoordinates

/-! # The black-white matrix entry of the ordered section test -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical Matrix

private theorem uvFieldResidual_pair_as_orderedWord {m : ℕ} (i j : Fin m) :
    pair i j = ExteriorAlgebra.ιMulti ℂ 2 ![blackVector i, whiteVector j] := by
  simp [pair, psiB, psiW, ExteriorAlgebra.ιMulti_apply, blackVector, whiteVector]

/-- In a black-first, white-second section word, the ordered test reads
one matrix entry with positive sign and no extra factor of two. -/
theorem uvFieldResidualSection_test_bilinearForm_black_white
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u v : JetLeg × V) (hu : u.1.1.val % 2 = 0) (hv : v.1.1.val % 2 ≠ 0)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    uvFieldSectionCoefficientTest (![u,v] : Fin 2 → JetLeg × V)
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
        (bilinearForm m M)) = M (ix.symm u) (ix.symm v) := by
  let L := LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix)
  let w : Fin 2 → JetLeg × V := ![u,v]
  let e (i : Fin m) := i.castLE (by omega : m ≤ 2*m)
  let f (i : Fin m) : Fin (2*m) := ⟨m + i.val, by omega⟩
  have hU : uvResidualSectionSlot ix u = e (ix.symm u) := by
    rw [uvResidualSectionSlot, ite_eq_left hu]
  have hV : uvResidualSectionSlot ix v = f (ix.symm v) := by
    rw [uvResidualSectionSlot, ite_eq_right hv]
  have hE (i j : Fin m) : e i = e j ↔ i = j := by
    constructor
    · exact fun h => Fin.ext (congrArg (fun k : Fin (2*m) => k.val) h)
    · exact congrArg e
  have hF (i j : Fin m) : f i = f j ↔ i = j := by
    constructor
    · intro h
      apply Fin.ext
      have hh := congrArg Fin.val h
      change m + i.val = m + j.val at hh
      omega
    · exact congrArg f
  have hEF (i j : Fin m) : e i ≠ f j := by
    intro h
    have hh := congrArg Fin.val h
    change i.val = m + j.val at hh
    omega
  have hPair (i j : Fin m) :
      uvFieldSectionCoefficientTest w (ExteriorAlgebra.map L (pair i j)) =
        (if ix.symm u = i then 1 else 0) * (if ix.symm v = j then 1 else 0) := by
    rw [uvFieldResidual_pair_as_orderedWord, ExteriorAlgebra.map_apply_ιMulti,
      uvFieldSectionCoefficientTest, ExteriorAlgebra.liftAlternating_apply_ιMulti, dite_eq_left rfl]
    change (Matrix.of fun a b =>
      L ((![blackVector i, whiteVector j] : Fin 2 → GeneratorSpace m) a) (w b)).det = _
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      L, LinearMap.funLeft_apply, w, hU, hV, blackVector, whiteVector, Pi.single_apply]
    change (if e (ix.symm u) = e i then 1 else 0) *
        (if f (ix.symm v) = f j then 1 else 0) -
      (if f (ix.symm v) = e i then 1 else 0) *
        (if e (ix.symm u) = f j then 1 else 0) = _
    simp only [hE, hF, hEF, (hEF _ _).symm, ite_false, zero_mul, sub_zero]
  change uvFieldSectionCoefficientTest w (ExteriorAlgebra.map L (bilinearForm m M)) = _
  simp only [bilinearForm, map_sum, map_smul, hPair, smul_eq_mul]
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A compensator matrix chain has no ordered coefficient above
degree two, including when the retained labels repeat. -/
theorem uvFieldResidualSection_test_bilinearForm_otherDegree
    {V : Finset Pt} {m n : ℕ} (ix : Fin m ≃ JetLeg × V)
    (word : Fin n → JetLeg × V) (hn : n ≠ 2)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    uvFieldSectionCoefficientTest word
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
        (bilinearForm m M)) = 0 := by
  simp only [bilinearForm, map_sum, map_smul, uvFieldResidual_pair_as_orderedWord,
    ExteriorAlgebra.map_apply_ιMulti, uvFieldSectionCoefficientTest_otherDegree word (Ne.symm hn),
    smul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3

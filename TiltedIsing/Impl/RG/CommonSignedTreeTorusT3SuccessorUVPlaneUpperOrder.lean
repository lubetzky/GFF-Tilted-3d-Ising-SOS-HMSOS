-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneWindowMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVLocalFibre
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! # Labelled order at the independent unary upper plane vertex -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- The original unary word lists each occurrence exactly once. Its
permutation of the balanced slots is the one used by the Wick sign. -/
private theorem unaryWordOrder_apply {n : ℕ} (a : GaussianOccurrenceFamily (Fin 1) n)
    (h : (a.words 0).length = n) (i : Fin n) :
    gaussianOccurrencePermutation _ a.partition i = (a.words 0).get (Fin.cast h.symm i) := by
  have he : (fun j : Fin n => (a.words 0).get (Fin.cast h.symm j)) =
      gaussianOccurrencePermutation _ a.partition := by
    apply List.ofFn_injective
    rw [gaussianOccurrencePermutation_ofFn,
      show (Finset.univ : Finset (Fin 1)).sort (· ≤ ·) = [0] by rw [Fin.sort_univ]; rfl]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (List.ofFn_congr h ((a.words 0).get)).symm.trans (List.ofFn_get _)
  exact (congrFun he i).symm

/-- The upper plane child order as a permutation of four occurrence
labels. The first two labels are the internal black and white
occurrences. The last two labels identify the ordered receiving slots. -/
@[expose] noncomputable def uvPlaneUnaryUpperOrder
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2)) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm (Fin 4) :=
  finSumFinEquiv.permCongr ((1 : Equiv.Perm (Fin 2)).sumCongr π) *
    gaussianOccurrencePermutation _ a.partition

/-- The independent upper vertex reads the complete original ordered
child. The statement keeps occurrence labels even at coincident
values of the assigned jet legs and sites. -/
theorem uvPlaneUnaryUpperOrder_childWord
    {a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2)} (ha : (a.words 0).length = 4)
    {S : Finset (Fin 2 → JetLeg × Pt)} (v : PhysicalT3ProductionVertex a [] S)
    (u : Fin 2 → JetLeg × Pt) :
    physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 =
      Fin.append v.2.2.1.val u ∘ uvPlaneUnaryUpperOrder a v.2.1 ∘ Fin.cast ha := by
  funext j
  let π := v.2.1
  let e := finSumFinEquiv.permCongr ((1 : Equiv.Perm (Fin 2)).sumCongr π)
  have h (i : Fin 4) : physicalT3PlaneOccurrences (Prod.fst ∘ u) (Prod.snd ∘ u) v i =
      Fin.append v.2.2.1.val u (e i) := by
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
    · intro k
      simp only [e, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.Perm.one_apply, finSumFinEquiv_apply_left,
        physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left]
    · intro k
      simp only [e, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
        physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_right,
        Function.comp_apply, π]
  change physicalT3PlaneOccurrences (Prod.fst ∘ u) (Prod.snd ∘ u) v ((a.words 0).get j) =
    Fin.append v.2.2.1.val u
      (e (gaussianOccurrencePermutation _ a.partition (Fin.cast ha j)))
  rw [unaryWordOrder_apply a ha, Fin.cast_cast, Fin.cast_eq_self, h]

/-- The Wick and output signs on the native upper plane vertex multiply
to the sign of its full four-slot input order. -/
theorem uvPlaneUnaryUpperOrder_sign (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (π : Equiv.Perm (Fin 2)) :
    ((uvPlaneUnaryUpperOrder a π).sign : ℂ) = (π.sign : ℂ) * a.wickSign := by
  simp [uvPlaneUnaryUpperOrder, GaussianOccurrenceFamily.wickSign, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, pairNormalization, Units.val_mul, Int.cast_mul]

/-- The actual upper plane row at a fixed internal and receiving pair.
If the child's ordered kernel is alternating, its permutation sign
cancels the upper row's own sign. The two original factorials remain. -/
theorem physicalT3_planeUpperQuartic_testedWeight_of_alternating
    {a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2)} (ha : (a.words 0).length = 4)
    {S : Finset (Fin 2 → JetLeg × Pt)} (v : PhysicalT3ProductionVertex a [] S)
    (u : Fin 2 → JetLeg × Pt) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin 4 → JetLeg × Pt) → ℂ) (full : Fin 4 → JetLeg × Pt)
    (hfull : full = Fin.append v.2.2.1.val u)
    (hK : ∀ σ : Equiv.Perm (Fin 4), K (full ∘ σ) = (σ.sign : ℂ) * K full)
    (test : ℂ) :
    (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g v *
      K (physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 ∘ Fin.cast ha.symm) * test =
      g (full 0) (full 1) * K full * test / ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ)) := by
  let σ := uvPlaneUnaryUpperOrder a v.2.1
  have hword :
      physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 ∘ Fin.cast ha.symm = full ∘ σ := by
    rw [uvPlaneUnaryUpperOrder_childWord ha v u, hfull]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, σ]
  have h0 : full 0 = v.2.2.1.val 0 := by rw [hfull]; rfl
  have h1 : full 1 = v.2.2.1.val 1 := by rw [hfull]; rfl
  rw [hword, hK, physicalT3_ordinaryPlaneUVLocal_vertexFactor_eq_pairing g v ha,
    ← uvPlaneUnaryUpperOrder_sign, h0, h1]
  change _ * (((σ.sign : ℂ) / _) * _) * ((σ.sign : ℂ) * _) * _ = _
  rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs] <;> ring

end TiltedIsing.Impl.RG.Packet3

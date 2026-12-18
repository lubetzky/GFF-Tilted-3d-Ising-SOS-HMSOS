-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelections
public import TiltedIsing.Impl.RG.RouteBSelectedBareCumulantCharge
import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! # Charge reversal of the selected UV predecessor's bare slots -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private def bareChargeSwap4 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def bareChargeSwap2 : Equiv.Perm (Fin 2) :=
  Equiv.swap 0 1

private def bareChargeFibre {r m : ℕ} (i : Fin (r+m)) :
    Equiv.Perm (Fin (referenceUV_bareDegree r m i)) :=
  if h : i.val < r then
    let e := finCongr (show referenceUV_bareDegree r m i = 4 by simp [referenceUV_bareDegree, h])
    (e.trans bareChargeSwap4).trans e.symm
  else
    let e := finCongr (show referenceUV_bareDegree r m i = 2 by simp [referenceUV_bareDegree, h])
    (e.trans bareChargeSwap2).trans e.symm

/-- Reverse the two field charges at each density site in the actual
polarized UV slot family. The coupling vertex has two sites. -/
def routeBBareChargeReversal (r m : ℕ) :
    Equiv.Perm (JetKernelOneStepInputSlots (referenceUV_bareDegree r m)) :=
  Equiv.sigmaCongrRight bareChargeFibre

/-- Reversing charge fixes each site and chirality of a bare occurrence
and reverses its black or white designation. -/
theorem routeB_bareChargeReversal_labels {r m : ℕ} (χ : Fin m → Bool)
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r m)) :
    let z' := routeBBareChargeReversal r m z
    z'.1 = z.1 ∧ referenceUV_bareSite z' = referenceUV_bareSite z ∧
      referenceUV_bareChirality χ z' = referenceUV_bareChirality χ z ∧
      z'.2.val % 2 = 1 - z.2.val % 2 := by
  rcases z with ⟨i, j⟩
  refine ⟨rfl, ?_⟩
  change referenceUV_bareSite ⟨i, bareChargeFibre i j⟩ = referenceUV_bareSite ⟨i, j⟩ ∧
    referenceUV_bareChirality χ ⟨i, bareChargeFibre i j⟩ =
      referenceUV_bareChirality χ ⟨i, j⟩ ∧
    (bareChargeFibre i j).val % 2 = 1 - j.val % 2
  by_cases hi : i.val < r
  · let h : referenceUV_bareDegree r m i = 4 := by simp [referenceUV_bareDegree, hi]
    let k := j.cast h
    have hswap (a : Fin 4) : let l := bareChargeSwap4 a
        l.val / 2 = a.val / 2 ∧ decide (2 ≤ l.val) = decide (2 ≤ a.val) ∧
          l.val % 2 = 1 - a.val % 2 := by
      fin_cases a <;> decide
    have hl := hswap k
    simp only [bareChargeFibre, hi, dite_true, Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
      referenceUV_bareSite, referenceUV_bareChirality, Fin.ext_iff, Nat.add_left_cancel_iff]
    exact hl
  · let h : referenceUV_bareDegree r m i = 2 := by simp [referenceUV_bareDegree, hi]
    let k := j.cast h
    have hswap (a : Fin 2) : (bareChargeSwap2 a).val % 2 = 1 - a.val % 2 := by
      fin_cases a <;> decide
    simp only [bareChargeFibre, hi, dite_false, Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
      referenceUV_bareSite, referenceUV_bareChirality, true_and]
    exact hswap k

private def bareChargeBlocks (r m : ℕ) :
    ((Fin r × Fin 4) ⊕ (Fin m × Fin 2)) ≃ JetKernelOneStepInputSlots
      (referenceUV_bareDegree r m) :=
  (Equiv.sumCongr
    (Equiv.sigmaEquivProdOfEquiv fun i : Fin r => finCongr (by
      rw [finSumFinEquiv_apply_left]
      simp [referenceUV_bareDegree, i.isLt])).symm
    (Equiv.sigmaEquivProdOfEquiv fun i : Fin m => finCongr (by
      rw [finSumFinEquiv_apply_right]
      simp [referenceUV_bareDegree, show ¬ r + i.val < r by omega])).symm).trans
    ((Equiv.sumSigmaDistrib (fun i => Fin (referenceUV_bareDegree r m (finSumFinEquiv i)))).symm.trans
      (Equiv.sigmaCongrLeft (β := fun i => Fin (referenceUV_bareDegree r m i))
        finSumFinEquiv))

/-- Charge reversal contributes one transposition for each marked vertex
and two transpositions for each ordinary coupling vertex. -/
theorem routeB_bareChargeReversal_sign (r m : ℕ) :
    (routeBBareChargeReversal r m).sign = (-1) ^ m := by
  classical
  let p := Equiv.prodCongrRight fun _ : Fin r => bareChargeSwap4
  let q := Equiv.prodCongrRight fun _ : Fin m => bareChargeSwap2
  have h := Equiv.Perm.sign_eq_sign_of_equiv (p.sumCongr q)
    (routeBBareChargeReversal r m) (bareChargeBlocks r m) (by
      rintro (⟨i,j⟩ | ⟨i,j⟩)
      · let k := Fin.castAdd m i
        have hk : k.val < r := i.isLt
        let e := finCongr (show referenceUV_bareDegree r m k = 4 by simp [referenceUV_bareDegree, hk])
        change (⟨k, e.symm (bareChargeSwap4 j)⟩ : JetKernelOneStepInputSlots (referenceUV_bareDegree r m)) =
          ⟨k, bareChargeFibre k (e.symm j)⟩
        simp [bareChargeFibre, hk, e]
      · let k := Fin.natAdd r i
        have hk : ¬ k.val < r := by dsimp [k]; omega
        let e := finCongr (show referenceUV_bareDegree r m k = 2 by simp [referenceUV_bareDegree, hk])
        change (⟨k, e.symm (bareChargeSwap2 j)⟩ : JetKernelOneStepInputSlots (referenceUV_bareDegree r m)) =
          ⟨k, bareChargeFibre k (e.symm j)⟩
        simp [bareChargeFibre, hk, e])
  rw [← h, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_prodCongrRight,
    Equiv.Perm.sign_prodCongrRight]
  simp [bareChargeSwap4, bareChargeSwap2]

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

/-- Reversing the retained probes on the actual bare slots contributes one
minus sign per marked insertion in the complete C.3 cumulant. The
reindexing preserves both positions of every contracted covariance entry. -/
theorem routeB_bareSpatialCumulant_reindexChargeProbes {r m d : ℕ}
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ)
    (χ : Fin m → Bool) (x : ReferenceUVBarePositions r m)
    (E : ReferenceUVBareSlot r m → GeneratorSpace d) :
    let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r m)
    let p := e.symm.trans ((routeBBareChargeReversal r m).trans e)
    let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r m)
    let C := nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x
    let X (P : ReferenceUVBareSlot r m → GeneratorSpace d) :=
      A.insertion (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r m) id id +
        (fun i => (0, P i)))
    gaussianCovarianceJointCumulant C (X E) =
      (-1 : ℂ)^m • gaussianCovarianceJointCumulant C (X (E ∘ p.symm)) := by
  classical
  intro e p A C X
  let B (i j : ReferenceUVBareSlot r m) : ℂ := if j = p i then 1 else 0
  let G := (firstStepGaussianLinearGeneratorMap B B).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let F := (diracColourExchange (Fintype.card
    (JetKernelOneStepInputSlots (referenceUV_bareDegree r m)))).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  have hlabel (i : ReferenceUVBareSlot r m) :
      referenceUV_bareSite (e.symm (p i)) = referenceUV_bareSite (e.symm i) ∧
      referenceUV_bareChirality χ (e.symm (p i)) = referenceUV_bareChirality χ (e.symm i) ∧
      referenceUV_bareSlotBlack r m (p i) = !referenceUV_bareSlotBlack r m i := by
    have hl := routeB_bareChargeReversal_labels χ (e.symm i)
    have he : e.symm (p i) = routeBBareChargeReversal r m (e.symm i) := by
      simp [p]
    refine ⟨by rw [he]; exact hl.2.1, by rw [he]; exact hl.2.2.1, ?_⟩
    change decide ((e.symm (p i)).2.val % 2 = 0) =
      !decide ((e.symm i).2.val % 2 = 0)
    rw [he, hl.2.2.2]
    have hm := Nat.mod_lt (e.symm i).2.val (by decide : 0 < 2)
    rcases (show (e.symm i).2.val % 2 = 0 ∨ (e.symm i).2.val % 2 = 1 by omega) with hh | hh
    all_goals simp [hh]
  have hC (i j : ReferenceUVBareSlot r m) : C (p i) (p j) = C i j := by
    simp only [C, nativeUVC3TopBareAllOccurrenceCovariance,
      nativeUVC3TopOccurrenceCovariance, Matrix.of_apply, Function.comp_apply]
    change (if referenceUV_bareChirality χ (e.symm (p i)) =
          referenceUV_bareChirality χ (e.symm (p j)) then _ else _) = _
    rw [(hlabel i).1, (hlabel j).1, (hlabel i).2.1, (hlabel j).2.1]
  have hG (a : Fin (r+m) → GaussianExternalAlgebra
      (Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree r m))) d) :
      gaussianCovarianceJointCumulant C (fun v => ExteriorAlgebra.map G (a v)) =
        gaussianCovarianceJointCumulant C a := by
    rw [referenceUV_covarianceCumulant_linear C B B a]
    congr 1
    ext i j
    simpa [B, Finset.sum_ite_eq', Finset.sum_ite_eq, hC]
  let vec (P : ReferenceUVBareSlot r m → GeneratorSpace d) :=
    firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r m) id id +
      (fun i => (0, P i))
  have hv (i : ReferenceUVBareSlot r m) :
      G (F (vec E i)) = vec (E ∘ p.symm) (p i) := by
    have hp := (hlabel i).2.2
    cases hc : referenceUV_bareSlotBlack r m i <;>
      simp [vec, firstTreeOriginalFastVectors, G, F, B, hc, hp, Finset.sum_ite_eq']
  let c (v : Fin (r+m)) : ℂ := if v.val < r then 1 else -1
  have hi (v : Fin (r+m)) :
      ExteriorAlgebra.map G (ExteriorAlgebra.map F (X E v)) =
        c v • X (E ∘ p.symm) v := by
    simp only [X, GaussianOccurrenceFamily.insertion_map_linear]
    change A.insertion (G ∘ F ∘ vec E) v = c v • A.insertion (vec (E ∘ p.symm)) v
    simp only [A, GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.map_ofFn]
    suffices hw :
        ExteriorAlgebra.ιMulti ℂ _ (fun k : Fin (referenceUV_bareDegree r m v) =>
          (G ∘ F ∘ vec E) (e ⟨v,k⟩)) =
        c v • ExteriorAlgebra.ιMulti ℂ _ (fun k : Fin (referenceUV_bareDegree r m v) =>
          vec (E ∘ p.symm) (e ⟨v,k⟩)) by
      change (List.ofFn (fun k : Fin (referenceUV_bareDegree r m v) =>
        ExteriorAlgebra.ι ℂ ((G ∘ F ∘ vec E) (e ⟨v,k⟩)))).prod =
        c v • (List.ofFn (fun k : Fin (referenceUV_bareDegree r m v) =>
          ExteriorAlgebra.ι ℂ (vec (E ∘ p.symm) (e ⟨v,k⟩)))).prod
      simpa only [ExteriorAlgebra.ιMulti_apply] using hw
    have hvec :
        (fun k : Fin (referenceUV_bareDegree r m v) =>
          (G ∘ F ∘ vec E) (e ⟨v,k⟩)) =
        (fun k : Fin (referenceUV_bareDegree r m v) =>
          vec (E ∘ p.symm) (e ⟨v,k⟩)) ∘ bareChargeFibre v := by
      funext k
      simpa only [Function.comp_apply, p, Equiv.trans_apply, e.symm_apply_apply,
        routeBBareChargeReversal, Equiv.sigmaCongrRight_apply] using hv (e ⟨v,k⟩)
    rw [hvec, AlternatingMap.map_perm]
    by_cases hr : v.val < r
    · let e' := finCongr (show referenceUV_bareDegree r m v = 4 by
        simp [referenceUV_bareDegree, hr])
      have hs : (bareChargeFibre v).sign = 1 := by
        unfold bareChargeFibre
        rw [dite_eq_left hr]
        change Equiv.Perm.sign ((e'.trans bareChargeSwap4).trans e'.symm) = 1
        rw [Equiv.Perm.sign_trans_trans_symm]
        simp [bareChargeSwap4, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
          Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
      simp [hs, c, hr]
    · let e' := finCongr (show referenceUV_bareDegree r m v = 2 by
        simp [referenceUV_bareDegree, hr])
      have hs : (bareChargeFibre v).sign = -1 := by
        unfold bareChargeFibre
        rw [dite_eq_right hr]
        change Equiv.Perm.sign ((e'.trans bareChargeSwap2).trans e'.symm) = -1
        rw [Equiv.Perm.sign_trans_trans_symm]
        exact Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
      simp [hs, c, hr]
  have hc : ∏ v, c v = (-1 : ℂ)^m := by
    rw [Fin.prod_univ_add]
    simp [c, show ∀ i : Fin m, ¬r + i.val < r from fun i => by omega]
  calc
    _ = gaussianCovarianceJointCumulant C
        (fun v => ExteriorAlgebra.map F (X E v)) :=
      (routeB_bareSpatialCumulant_chargeExchange L hL top M h χ x (X E)).symm
    _ = gaussianCovarianceJointCumulant C
        (fun v => ExteriorAlgebra.map G (ExteriorAlgebra.map F (X E v))) :=
      (hG (fun v => ExteriorAlgebra.map F (X E v))).symm
    _ = _ := by
      simp_rw [hi]
      rw [firstTreeCovarianceCumulant_smul_inputs, hc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

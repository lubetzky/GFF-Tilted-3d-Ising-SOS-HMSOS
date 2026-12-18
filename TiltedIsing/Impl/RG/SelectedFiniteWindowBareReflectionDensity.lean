-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareReflectionCumulant
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedBalancedRoleTransport

/-! # Signed logarithm under the actual bare chirality exchange -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Packet3 TiltedIsing.Impl.Reference.Packet7R1 Grassmann

private theorem occurrenceSwap_cumulant {r k f : ℕ}
    (E : Fin (k+k+f) ≃ ReferenceUVBareSlot r 0)
    (C : Matrix (Fin k) (Fin k) ℂ) :
    let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r 0)
    renormalizedVertexCumulant
      (firstTreeOccurrenceRelabel A (E.trans (finiteWindow_bareReflectionEnum r))) C =
      renormalizedVertexCumulant (firstTreeOccurrenceRelabel A E) C := by
  intro A
  let v := gaussianPhysicalSourceVectors (id : Fin k → Fin k) id (renormalizedExternalVectors f)
  let e := finiteWindow_bareReflectionEnum r
  let F (p : Fin (k+k+f) ≃ ReferenceUVBareSlot r 0) := (firstTreeOccurrenceRelabel A p).insertion v
  have hIns (p : Fin (k+k+f) ≃ ReferenceUVBareSlot r 0) (i : Fin (r+0)) :
      F p i = A.insertion (v ∘ p.symm) i := by
    simpa only [F, Function.comp_def, Equiv.symm_apply_apply] using
      firstTreeOccurrenceRelabel_insertion A p (v ∘ p.symm) i
  have hF : F (E.trans e) = F E := by
    funext i
    rw [hIns, hIns]
    have h := finiteWindow_bareReflection_insertion (v ∘ E.symm ∘ e.symm) i
    simpa only [A, e, Function.comp_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply] using h.symm
  unfold renormalizedVertexCumulant
  change (monomialBasis f).coord _ (gaussianCovarianceJointCumulant C (F (E.trans e))) =
    (monomialBasis f).coord _ (gaussianCovarianceJointCumulant C (F E))
  rw [hF]

private theorem roleBlockPerm_eq {k f : ℕ} (p q : Equiv.Perm (Fin k)) (u : Equiv.Perm (Fin f)) :
    finSumFinEquiv.permCongr ((finSumFinEquiv.permCongr (p.sumCongr q)).sumCongr u) =
      slotPerm p q u := by
  ext i
  cases i using Fin.addCases with
  | left a =>
    cases a using Fin.addCases with
    | left a =>
      rw [slotPerm_black]
      simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl, finSumFinEquiv_apply_left]
    | right a =>
      rw [slotPerm_white]
      simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  | right a =>
    rw [slotPerm_retained]
    simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right]

private theorem relabel_roleComp {s N k f : ℕ}
    (A : GaussianOccurrenceFamily (Fin s) N) (e : Fin (k+k+f) ≃ Fin N)
    (p q : Equiv.Perm (Fin k)) (u : Equiv.Perm (Fin f)) :
    relabelledFamily (firstTreeOccurrenceRelabel A e) p q u =
      firstTreeOccurrenceRelabel A ((slotPerm p q u).trans e) := by
  simp only [relabelledFamily, firstTreeOccurrenceRelabel, List.map_map, Function.comp_def,
    Equiv.symm_trans_apply, Equiv.trans_apply]
  rfl

private theorem countedRole_retainedSlot {r k f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r 0 f})
    (hB : firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack = k)
    (hW : firstTreeRoleCount (referenceUV_bareRole s.val) .fastWhite = k)
    (hE : firstTreeRoleCount (referenceUV_bareRole s.val) .external = f) (i : Fin f) :
    (jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)).symm
      (uvCountedBalancedRoleEnum (referenceUV_bareRole s.val) hB hW hE (Fin.natAdd (k+k) i)) =
      referenceUV_bareRetainedSlot s i := by
  subst k
  rfl

/-- Exchanging the density blocks transports every slot of a balanced
ordinary selection. The signed logarithm changes by exactly the sign of
the retained reordering, for any coordinate pin. -/
theorem finiteWindow_bareReflection_selectedDensity
    (w : Window) {r f : ℕ} [Nonempty (Fin (r+0))]
    (s : {s // s ∈ referenceUV_bareSelections r 0 f}) :
    let s' := finiteWindow_bareReflectionSelection r f s
    ∃ p : Equiv.Perm (Fin f),
      (∀ i, referenceUV_bareRetainedSlot s' (p i) =
        finiteWindow_bareChiralitySwapSlots r (referenceUV_bareRetainedSlot s i)) ∧
      ∀ (j : Slots f 0) (x : ReferenceUVBarePositions r 0),
        let a := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
          Fin.elim0 s j
        let b := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
          Fin.elim0 s' ((p.sumCongr (Equiv.refl (Fin 0))) j)
        b.bandLogDensity (fun ω y => -nativeLine w ω y)
            (fun i => x ((finiteWindow_bareChiralitySwapSites r).symm i)) =
          (p.sign : ℂ) * a.bandLogDensity (fun ω y => -nativeLine w (!ω) y) x := by
  classical
  intro s'
  let e := finiteWindow_bareReflectionEnum r
  let a := referenceUV_bareRole s.val
  let b := referenceUV_bareRole s'.val
  let k := firstTreeRoleCount a .fastBlack
  have hab (i) : b (e i) = a i := finiteWindow_bareRole_exchange r s.val i
  have hCount (c : FirstTreeFieldRole) :
      firstTreeRoleCount b c = firstTreeRoleCount a c := by
    unfold firstTreeRoleCount
    exact (Fintype.card_congr (e.subtypeEquiv (fun i =>
      Iff.of_eq (congrArg (· = c) (hab i).symm)))).symm
  have hs := (Finset.mem_filter.mp s.property).2
  have hW : firstTreeRoleCount a .fastWhite = k := hs.1
  have hE : firstTreeRoleCount a .external = f := hs.2
  have hB' : firstTreeRoleCount b .fastBlack = k := hCount _
  have hW' : firstTreeRoleCount b .fastWhite = k := (hCount _).trans hW
  have hE' : firstTreeRoleCount b .external = f := (hCount _).trans hE
  let p := uvRoleFibreTransport a b e hab .fastBlack rfl hB'
  let q := uvRoleFibreTransport a b e hab .fastWhite hW hW'
  let u := uvRoleFibreTransport a b e hab .external hE hE'
  let e₀ := uvCountedBalancedRoleEnum a rfl hW hE
  let e₁ := uvCountedBalancedRoleEnum b hB' hW' hE'
  have he : (slotPerm p q u).trans e₁ = e₀.trans e := by
    rw [← roleBlockPerm_eq]
    exact uvBalancedRoleEnum_transport a b e hab rfl hW hE hB' hW' hE'
  let E := jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)
  have hSlot (i : Fin (k+k+f)) :
      E.symm (e₁ (slotPerm p q u i)) =
        finiteWindow_bareChiralitySwapSlots r (E.symm (e₀ i)) := by
    change E.symm (((slotPerm p q u).trans e₁) i) = _
    rw [he]
    exact E.symm_apply_apply _
  have hKeep (i : Fin f) : referenceUV_bareRetainedSlot s' (u i) =
      finiteWindow_bareChiralitySwapSlots r (referenceUV_bareRetainedSlot s i) := by
    have h := hSlot (Fin.natAdd (k+k) i)
    rw [slotPerm_retained] at h
    rw [show referenceUV_bareRetainedSlot s' (u i) = _ from (countedRole_retainedSlot s' hB' hW' hE' _).symm,
      show referenceUV_bareRetainedSlot s i = _ from (countedRole_retainedSlot s rfl hW hE _).symm]
    exact h
  refine ⟨u,hKeep,fun j x => ?_⟩
  let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r 0)
  let A₀ := firstTreeOccurrenceRelabel A e₀
  let A₁ := firstTreeOccurrenceRelabel A e₁
  let X := fun i => x ((finiteWindow_bareChiralitySwapSites r).symm i)
  let B (v : Fin (k+k+f) ≃ ReferenceUVBareSlot r 0) (i : Fin k) :=
    E.symm (v (Fin.castAdd f (Fin.castAdd k i)))
  let W (v : Fin (k+k+f) ≃ ReferenceUVBareSlot r 0) (i : Fin k) :=
    E.symm (v (Fin.castAdd f (Fin.natAdd k i)))
  let χ := referenceUV_bareChirality (r := r) Fin.elim0
  let C₀ := referenceUV_bandOccurrenceCovariance (fun ω y => -nativeLine w (!ω) y)
    (χ ∘ B e₀) (χ ∘ W e₀)
    (fun i => x (referenceUV_bareSite (B e₀ i))) (fun i => x (referenceUV_bareSite (W e₀ i)))
  let C₁ := referenceUV_bandOccurrenceCovariance (fun ω y => -nativeLine w ω y)
    (χ ∘ B e₁) (χ ∘ W e₁)
    (fun i => X (referenceUV_bareSite (B e₁ i))) (fun i => X (referenceUV_bareSite (W e₁ i)))
  have hB (i : Fin k) : B e₁ (p i) = finiteWindow_bareChiralitySwapSlots r (B e₀ i) := by
    have h := hSlot (Fin.castAdd f (Fin.castAdd k i))
    rw [slotPerm_black p q u i] at h
    exact h
  have hWhite (i : Fin k) : W e₁ (q i) = finiteWindow_bareChiralitySwapSlots r (W e₀ i) := by
    have h := hSlot (Fin.castAdd f (Fin.natAdd k i))
    rw [slotPerm_white p q u i] at h
    exact h
  have hC : C₁.submatrix p q = C₀ := by
    ext i l
    simp only [Matrix.submatrix_apply, C₁, C₀, referenceUV_bandOccurrenceCovariance, Matrix.of_apply,
      Function.comp_apply, hB, hWhite, X, χ, finiteWindow_bareSite_chiralitySwapSlots, Equiv.symm_apply_apply]
    rw [(finiteWindow_bareChiralitySwapSlots_labels (B e₀ i)).2.2,
      (finiteWindow_bareChiralitySwapSlots_labels (W e₀ l)).2.2]
    cases referenceUV_bareChirality Fin.elim0 (B e₀ i) <;>
      cases referenceUV_bareChirality Fin.elim0 (W e₀ l) <;> rfl
  have h := finiteWindow_vertexCumulant_rolePerm A₁
    (firstTreeOccurrenceRelabel_even A _ (by
      intro i
      simp [A, jetKernelOneStepInputFamily, jetKernelOneStepInputWords, referenceUV_bareDegree]
      exact ⟨2, by decide⟩))
    C₁ p q u
  rw [hC, relabel_roleComp, he, occurrenceSwap_cumulant] at h
  dsimp only
  rw [finiteWindow_bareSelection_bandLog_eq_countedCumulant w s' hB' hW' hE',
    finiteWindow_bareSelection_bandLog_eq_countedCumulant w s rfl hs.1 hs.2]
  change renormalizedVertexCumulant A₁ C₁ = (u.sign : ℂ) * renormalizedVertexCumulant A₀ C₀
  have hSign : (u.sign : ℂ) * (u.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or u.sign with h | h <;> simp [h]
  rw [h, ← mul_assoc, hSign, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

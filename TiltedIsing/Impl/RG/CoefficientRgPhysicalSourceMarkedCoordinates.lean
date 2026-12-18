-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJointPairing

/-! # Coordinates for the complete physical marked sum -/

public section

namespace TiltedIsing.Impl.RG

/-- Split a full position assignment into the complementary positions and
the two ordered marked positions. Each complete assignment occurs once
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] def sourceRGMarkedPositionEquiv {N : ℕ} (i l : Fin N) (hil : i ≠ l) :
    (({j : Fin N // j ≠ i ∧ j ≠ l} → ℤ × ℤ) × (Fin 2 → ℤ × ℤ)) ≃
      (Fin N → ℤ × ℤ) where
  toFun u j := if hi : j = i then u.2 0 else if hl : j = l then u.2 1 else
    u.1 ⟨j, hi, hl⟩
  invFun x := (fun j => x j, ![x i, x l])
  left_inv u := by
    apply Prod.ext
    · funext j
      simp [j.property.1, j.property.2]
    · funext j
      fin_cases j <;> simp [hil.symm]
  right_inv x := by
    funext j
    by_cases hi : j = i
    · simp [hi]
    · by_cases hl : j = l
      · simp [hl, hil.symm]
      · simp [hi, hl]

/-- The position equivalence agrees with the actual Wick move when the jet
labels are fixed and the marked sites are installed in the indicated order. -/
theorem sourceRGMarkedPositionEquiv_eq_assignment {N : ℕ}
    (i l : Fin N) (hil : i ≠ l) (α : Fin N → JetLeg)
    (u : ({j : Fin N // j ≠ i ∧ j ≠ l} → ℤ × ℤ) × (Fin 2 → ℤ × ℤ)) :
    (fun j => (α j, sourceRGMarkedPositionEquiv i l hil u j)) =
      sourceRGMarkedOccurrenceAssignment
        (fun j => (α j, sourceRGMarkedPositionEquiv i l hil (u.1, 0) j)) i l u.2 := by
  funext j
  by_cases hi : j = i
  · subst j
    simp [sourceRGMarkedPositionEquiv, sourceRGMarkedOccurrenceAssignment,
      sourceShellHistoryMoveSite, hil]
  · by_cases hl : j = l
    · subst j
      simp [sourceRGMarkedPositionEquiv, sourceRGMarkedOccurrenceAssignment,
        sourceShellHistoryMoveSite, hil.symm]
    · simp [sourceRGMarkedPositionEquiv, sourceRGMarkedOccurrenceAssignment,
        sourceShellHistoryMoveSite, hi, hl]

/-- A second installation of the two marked sites overwrites the first.
The jet labels and complementary coordinates stay fixed. -/
theorem sourceRGMarkedOccurrenceAssignment_overwrite {N : ℕ}
    (z : Fin N → JetLeg × (ℤ × ℤ)) (i l : Fin N)
    (x y : Fin 2 → ℤ × ℤ) :
    sourceRGMarkedOccurrenceAssignment (sourceRGMarkedOccurrenceAssignment z i l x) i l y =
      sourceRGMarkedOccurrenceAssignment z i l y := by
  funext j
  have hf (v : Fin N → JetLeg × (ℤ × ℤ)) (u : Fin 2 → ℤ × ℤ) (k : Fin N) :
      (sourceRGMarkedOccurrenceAssignment v i l u k).1 = (v k).1 := by
    unfold sourceRGMarkedOccurrenceAssignment
    rw [sourceShellHistoryMoveSite_fst, sourceShellHistoryMoveSite_fst]
  apply Prod.ext
  · exact (hf _ y j).trans ((hf z x j).trans (hf z y j).symm)
  · by_cases h : j = l
    · subst j
      simp [sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite]
    · by_cases h' : j = i
      · subst j
        simp [sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, h]
      · simp [sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, h, h']

/-- Separate the actual ordinary input product from the marked kernel in a
complete color datum. Centering the two marked positions does not change
any coefficient in the complementary product (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetKernelOneStepInputProduct_markedAssignment
    {N r : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (K : (v : Fin r) → (Fin (a.words v).length → JetLeg) →
      (Fin (a.words v).length → ℤ × ℤ) → ℂ)
    (z : Fin N → JetLeg × (ℤ × ℤ)) (root : Fin r)
    (i l : Fin (a.words root).length) (x : Fin 2 → ℤ × ℤ) :
    let w := sourceRGMarkedOccurrenceAssignment z ((a.words root).get i) ((a.words root).get l)
    jetKernelOneStepInputProduct a K (w x) =
      K root (fun j => (w x ((a.words root).get j)).1)
        (fun j => (w x ((a.words root).get j)).2) *
      ∏ v ∈ Finset.univ.erase root,
        K v (fun j => (w 0 ((a.words v).get j)).1)
          (fun j => (w 0 ((a.words v).get j)).2) := by
  classical
  intro w
  rw [jetKernelOneStepInputProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  have hv' := (Finset.mem_erase.mp hv).1
  have hw (y : Fin 2 → ℤ × ℤ) (j : Fin (a.words v).length) :
      w y ((a.words v).get j) = z ((a.words v).get j) := by
    let o := (a.words v).get j
    have ho : a.owner o = v := a.support v o (List.get_mem _ _)
    have hne (m : Fin (a.words root).length) : o ≠ (a.words root).get m := by
      intro h
      have hm : a.owner ((a.words root).get m) = root := a.support root _ (List.get_mem _ _)
      exact hv' (ho.symm.trans ((congrArg a.owner h).trans hm))
    change w y o = z o
    simp only [w, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, Option.elim_some,
      Function.update_of_ne (hne l), Function.update_of_ne (hne i)]
  simp_rw [hw]

end TiltedIsing.Impl.RG

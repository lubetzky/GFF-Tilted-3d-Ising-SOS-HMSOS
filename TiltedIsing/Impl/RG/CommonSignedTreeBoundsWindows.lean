-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStepObserved
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import Mathlib.Tactic.Abel

/-! # Closed windows for literal finite shell contractions -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The window is invariant when the field occurrences are permuted
and the permuted tuple is anchored again at its first field. -/
@[expose] def PlaneClosed (P : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) : Prop :=
  ∀ k (π : Equiv.Perm (Fin (k + 1))) z, jetRelativePermute π z ∈ P k ↔ z ∈ P k

/-- The two field occurrences may be permuted with the source anchor fixed. -/
@[expose] def SourceClosed (Q : Finset (Fin 2 → ℤ × ℤ)) : Prop :=
  ∀ (π : Equiv.Perm (Fin 2)) x, x ∘ π ∈ Q ↔ x ∈ Q

/-- The internal window depends on the external sites through their union. -/
theorem internalAt_perm (F : LatticeWindow) {n : ℕ} (x : Fin n → ℤ × ℤ)
    (π : Equiv.Perm (Fin n)) (q : ℕ) :
    F.internalAt (x ∘ π) q = F.internalAt x q := by
  classical
  ext v
  simp only [LatticeWindow.internalAt, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨π i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨π.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩

/-- Translating the external fields translates the whole internal window. -/
theorem internalAt_translate (F : LatticeWindow) {n : ℕ} (x : Fin n → ℤ × ℤ)
    (t : ℤ × ℤ) (q : ℕ) :
    F.internalAt (fun i => x i + t) q =
      (F.internalAt x q).image (fun z j => ((z j).1, (z j).2 + t)) := by
  classical
  ext v
  simp only [LatticeWindow.internalAt, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, z, hz, rfl⟩
    exact ⟨_, ⟨i, z, hz, rfl⟩, by simp only [add_assoc]⟩
  · rintro ⟨v, ⟨i, z, hz, rfl⟩, rfl⟩
    exact ⟨i, z, hz, by simp only [add_assoc]⟩

private def anchorFields {k : ℕ} (x : Fin (k + 1) → ℤ × ℤ) : RGAnchoredPositionTuple k :=
  ⟨fun i => x i - x 0, sub_self _⟩

private def planeWindowContains (P : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) :
    (n : ℕ) → (Fin n → ℤ × ℤ) → Prop
  | 0, _ => False
  | k + 1, x => anchorFields x ∈ P k

private theorem planeWindowContains_perm {P} (hP : PlaneClosed P) {n}
    (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    planeWindowContains P n (x ∘ π) ↔ planeWindowContains P n x := by
  cases n with
  | zero => rfl
  | succ k =>
    have he : anchorFields (x ∘ π) = jetRelativePermute π (anchorFields x) := by
      apply Subtype.ext
      funext i
      change x (π i) - x (π 0) = (x (π i) - x 0) - (x (π 0) - x 0)
      abel
    simpa only [planeWindowContains, he] using (hP k π (anchorFields x))

private theorem planeWindowContains_translate {P n} (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    planeWindowContains P n (fun i => x i + t) ↔ planeWindowContains P n x := by
  cases n with
  | zero => rfl
  | succ k => simp only [planeWindowContains, anchorFields, add_sub_add_right_eq_sub]

/-- The literal anchored-position mask of a genuine kernel on a closed plane window. -/
noncomputable def planeWindowMask {p P} (hP : PlaneClosed P) (K : JetKernel p) :
    JetKernel p := by
  classical
  exact
    { value := fun n a x => if planeWindowContains P n x then K.value n a x else 0
      antisymmetric := fun n a x π => by
        rw [propext (planeWindowContains_perm hP x π), K.antisymmetric]
        split <;> simp
      translate := fun n a x t => by
        rw [propext (planeWindowContains_translate (P := P) x t), K.translate]
        split <;> simp
      support := fun n a h x => by simp [K.support n a h x] }

/-- The masked kernel reads exactly the finite Fourier polynomial used by
the observed step, at all momenta and with the original jet factors. -/
theorem planeWindowMask_symbol {p P} (hP : PlaneClosed P) (K : JetKernel p) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) :
    (planeWindowMask hP K).symbol k α q = (⟨K.value, 0⟩ : LatticeOutput).symbol P (k + 1) α q := by
  classical
  have hz (z : RGAnchoredPositionTuple k) : anchorFields z.val = z := by
    apply Subtype.ext
    funext i
    simp [anchorFields, z.property]
  simp only [JetKernel.symbol, LatticeOutput.symbol, planeWindowMask, planeWindowContains, hz,
    jetSymbolPhase]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  rw [tsum_eq_sum (s := P k)]
  · apply Finset.sum_congr rfl
    intro z h
    rw [ite_eq_left h]
  · intro z h
    rw [ite_eq_right h, zero_mul]

/-- Closed literal masking can only decrease the dimensionless root norm. -/
theorem planeWindowMask_normAt_le {p P} (hP : PlaneClosed P) (K : JetKernel p)
    (κ b s : ℝ) :
    (planeWindowMask hP K).normAt κ b s ≤ K.normAt κ b s := by
  unfold JetKernel.normAt JetKernel.degreeNorm
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right (mul_le_mul_right
    (ENNReal.tsum_le_tsum fun a => ?_) _) _
  rw [JetKernel.sectorNorm_eq_at _ _ _ _ _ 0, JetKernel.sectorNorm_eq_at _ _ _ _ _ 0]
  apply ENNReal.tsum_le_tsum
  intro z
  classical
  simp only [planeWindowMask]
  split
  · exact le_rfl
  · simp

/-- Saturate a plane window by all permutations, re-anchoring each tuple. -/
@[expose] noncomputable def planeWindowClosure
    (P : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) (k : ℕ) :
    Finset (RGAnchoredPositionTuple k) := by
  classical
  exact Finset.univ.biUnion fun π : Equiv.Perm (Fin (k + 1)) =>
    (P k).image (jetRelativePermute π)

private theorem jetRelativePermute_trans {k : ℕ} (π τ : Equiv.Perm (Fin (k + 1)))
    (z : RGAnchoredPositionTuple k) :
    jetRelativePermute τ (jetRelativePermute π z) = jetRelativePermute (τ.trans π) z := by
  apply Subtype.ext
  funext i
  change (z.val (π (τ i)) - z.val (π 0)) - (z.val (π (τ 0)) - z.val (π 0)) =
    z.val (π (τ i)) - z.val (π (τ 0))
  abel

/-- The finite plane orbit contains the seed and is closed. -/
theorem planeWindowClosure_spec (P : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) :
    (∀ k, P k ⊆ planeWindowClosure P k) ∧ PlaneClosed (planeWindowClosure P) := by
  classical
  constructor
  · intro k z hz
    refine Finset.mem_biUnion.mpr ⟨Equiv.refl _, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨z, hz, ?_⟩⟩
    apply Subtype.ext
    funext i
    exact sub_eq_self.mpr z.property
  · intro k τ z
    simp only [planeWindowClosure, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨π, y, hy, he⟩
      refine ⟨τ.symm.trans π, y, hy, (jetRelativePermute τ).injective ?_⟩
      have hp : τ.trans (τ.symm.trans π) = π := by
        apply Equiv.ext
        intro i
        change π (τ.symm (τ i)) = π i
        rw [τ.symm_apply_apply]
      rw [jetRelativePermute_trans, hp]
      exact he
    · rintro ⟨π, y, hy, rfl⟩
      exact ⟨τ.trans π, y, hy, (jetRelativePermute_trans π τ y).symm⟩

/-- Saturate a source window by the permutations of its two field occurrences. -/
@[expose] noncomputable def sourceWindowClosure (Q : Finset (Fin 2 → ℤ × ℤ)) :
    Finset (Fin 2 → ℤ × ℤ) := by
  classical
  exact Finset.univ.biUnion fun π : Equiv.Perm (Fin 2) => Q.image (fun x => x ∘ π)

/-- The finite source orbit contains the seed and is closed. -/
theorem sourceWindowClosure_spec (Q : Finset (Fin 2 → ℤ × ℤ)) :
    Q ⊆ sourceWindowClosure Q ∧ SourceClosed (sourceWindowClosure Q) := by
  classical
  constructor
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨Equiv.refl _, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro τ x
    simp only [sourceWindowClosure, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨π, y, hy, he⟩
      refine ⟨τ.symm.trans π, y, hy, ?_⟩
      funext i
      simpa using congrFun he (τ.symm i)
    · rintro ⟨π, y, hy, rfl⟩
      exact ⟨τ.trans π, y, hy, rfl⟩

end TiltedIsing.Impl.RG.Packet3

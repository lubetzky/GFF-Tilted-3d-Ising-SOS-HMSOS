-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceGeometry
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLifts
import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import Mathlib.Tactic

/-! # Absolute source images on the selected shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Expand the torus tree lines using periods rooted at a marked child.
For an ordinary child the quotient representative fixes its original
anchor, so the line periods determine the final anchor. For every other
marked child, its endpoint image and its tree period are independent.
After regrouping, formalize this by one common lifted anchor and one
additional period per nonroot marked child. The ordinary anchors have
no additional period (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def hmsosSampledShell_sourceImageAnchorsEquiv
    {V : Type*} [DecidableEq V] (Γ : AddSubgroup (ℤ × ℤ))
    (pins : Finset V) (root : V) (hroot : root ∈ pins)
    (b : V → ℤ × ℤ) (q : V → Q[Γ]) (hb : ∀ i, (b i : Q[Γ]) = q i) :
    ({x : V → ℤ × ℤ // (∀ i, (x i : Q[Γ]) = q i) ∧ ∀ i ∉ pins, x i = b i} ×
      {η : V → Γ // η root = 0}) ≃
    ({z : V → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = q i} ×
      {δ : V → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}) where
  toFun x :=
    (⟨fun i => x.1.val i + (x.2.val i).val, fun i => by
        rw [QuotientAddGroup.mk_add, x.1.property.1 i,
          (QuotientAddGroup.eq_zero_iff _).mpr (x.2.val i).property, add_zero]⟩,
      ⟨fun i => if i ∈ pins then x.2.val i else 0, by
        simp only [hroot, ite_true, x.2.property, true_and]
        intro i hi
        simp [hi]⟩)
  invFun z :=
    let η : V → Γ := fun i => if i ∈ pins then z.2.val i else
      ⟨z.1.val i - b i, (QuotientAddGroup.eq_zero_iff _).mp (by
        rw [QuotientAddGroup.mk_sub, z.1.property i, hb i, sub_self])⟩
    (⟨fun i => z.1.val i - (η i).val,
      fun i => by
        rw [QuotientAddGroup.mk_sub, z.1.property i,
          (QuotientAddGroup.eq_zero_iff _).mpr (η i).property, sub_zero],
      fun i hi => by simp only [η, ite_eq_right hi]; abel⟩,
      ⟨η, by simpa only [η, ite_eq_left hroot] using z.2.property.1⟩)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ pins
      · simp only [ite_eq_left hi, add_sub_cancel_right]
      · change x.1.val i + (x.2.val i).val -
          ((if i ∈ pins then (if i ∈ pins then x.2.val i else 0) else
              ⟨x.1.val i + (x.2.val i).val - b i, _⟩ : Γ) : ℤ × ℤ) = x.1.val i
        simp only [ite_eq_right hi, sub_sub_cancel]
        exact (x.1.property.2 i hi).symm
    · apply Subtype.ext
      funext i
      apply Subtype.ext
      by_cases hi : i ∈ pins
      · simp only [ite_eq_left hi]
      · simp only [ite_eq_right hi, x.1.property.2 i hi, add_sub_cancel_left]
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact sub_add_cancel _ _
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ pins
      · simp only [ite_eq_left hi]
      · simp only [ite_eq_right hi, z.2.property.2 i hi]

private theorem shellSourceImages_displacement_sub (x y : ℤ × ℤ) :
    rgIntegerDisplacement (x - y) = rgIntegerDisplacement x - rgIntegerDisplacement y := by
  ext <;> simp [rgIntegerDisplacement]

/-- An off-zero period of a marked child is long on the common
chart. Put the translated physical sources in the child's diameter.
The source at the root keeps its original position. Once the torus
separation dominates the physical source diameter, two of these
sources witness the spatial reserve directly (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceImage_reserve_of_nonzero
    (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ)
    {b N c s : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hshape : ∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u))
    (hc : 0 ≤ c) (hs : 0 ≤ s)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (δ : Fin (r + 1) → Γ) (hroot : δ root = 0)
    (v : Fin (r + 1)) (hv : δ v ≠ 0) (j : Fin (m v)) (k : Fin (m root))
    (hsrc : ‖rgIntegerDisplacement (src v j - src root k)‖ ≤ b * N / (2 * Real.sqrt 2)) :
    let images (i : Fin (r + 1)) (u : Fin (m i)) := src i u + (δ i).val
    1 ≤ Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
      ((∏ i, jetPositionWeight c s (Fin.append (images i) (fun u => z ((a.words i).get u)))) *
        ∏ l : Fin h.1.val.toList.length, jetKernelOneStepLineWeight c s
          (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val l))) -
            z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val l))))) := by
  intro images
  let u := images v j
  let w := images root k
  let x : Fin 2 → ℤ × ℤ := ![u, w]
  have hroot' : w = src root k := by simp [w, images, hroot]
  have hδ : b * N ≤ momentumNorm (rgIntegerDisplacement (δ v).val) :=
    P.separation b N hb hN hshape (δ v) (fun h => hv (Subtype.ext h))
  have hpositive : 0 < Real.sqrt 2 := by positivity
  have hδ' : b * N / Real.sqrt 2 ≤ ‖rgIntegerDisplacement (δ v).val‖ :=
    (div_le_iff₀ hpositive).mpr
      (hδ.trans ((momentumNorm_le_sqrt_two_mul_productNorm _).trans_eq (mul_comm _ _)))
  have heq : rgIntegerDisplacement (δ v).val =
      rgIntegerDisplacement (u - w) - rgIntegerDisplacement (src v j - src root k) := by
    rw [← shellSourceImages_displacement_sub, hroot']
    congr 1
    dsimp only [u, images]
    abel
  have htri : ‖rgIntegerDisplacement (δ v).val‖ ≤
      ‖rgIntegerDisplacement (u - w)‖ + ‖rgIntegerDisplacement (src v j - src root k)‖ := by
    rw [heq]
    exact norm_sub_le _ _
  have hsep : b * N / (2 * Real.sqrt 2) ≤ ‖rgIntegerDisplacement (u - w)‖ := by
    rw [div_mul_eq_div_div_swap] at hsrc ⊢
    linarith
  have hdiam : ‖rgIntegerDisplacement (u - w)‖ ≤ (jetPositionDiameter x : ℝ) := by
    rw [shellSourceImages_displacement_sub, ← dist_eq_norm, jetKernelOneStep_diameter_eq_range]
    exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
      ⟨0, by simp [x]⟩ ⟨1, by simp [x]⟩
  have hsites (i : Fin 2) : ∃ v' t, x i =
      Fin.addCases (images v') (fun l => z ((a.words v').get l)) t := by
    fin_cases i
    · exact ⟨v, Fin.castAdd _ j, by simp [x, u]⟩
    · exact ⟨root, Fin.castAdd _ k, by simp [x, w]⟩
  exact hmsosSampledShell_longLiftReserve a h root z m images x hc hs hsites (hsep.trans hdiam)

/-- The physical source labels enter the long-image estimate through
a size threshold. It can be fixed for the support before the torus
and twist, with the same separation and decay constants for every
support. This includes empty supports (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceImage_supportThreshold
    (support : Finset (ℤ × ℤ)) {b : ℝ} (hb : 0 < b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ x ∈ support, ∀ y ∈ support,
      ‖rgIntegerDisplacement (x - y)‖ ≤ b * (N : ℝ) / (2 * Real.sqrt 2) := by
  let D := ∑ x ∈ support, ∑ y ∈ support, ‖rgIntegerDisplacement (x - y)‖
  let k := 2 * Real.sqrt 2
  have hk : 0 < k := by dsimp only [k]; positivity
  refine ⟨⌈D * k / b⌉₊, ?_⟩
  intro N hN x hx y hy
  have hDy : ‖rgIntegerDisplacement (x - y)‖ ≤
      ∑ y ∈ support, ‖rgIntegerDisplacement (x - y)‖ :=
    Finset.single_le_sum (fun z _ => norm_nonneg (rgIntegerDisplacement (x - z))) hy
  have hDx : (∑ y ∈ support, ‖rgIntegerDisplacement (x - y)‖) ≤ D :=
    Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun w _ =>
      norm_nonneg (rgIntegerDisplacement (z - w))) hx
  have hsize : D * k / b ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  exact (hDy.trans hDx).trans ((le_div_iff₀ hk).mpr
    (by simpa only [mul_comm b] using (div_le_iff₀ hb).mp hsize))

end TiltedIsing.Impl.Transfer

end

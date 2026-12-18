-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceTestSummability
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import Mathlib.Tactic

/-! # Complete Wick tests with the marked input supported at the source -/

public section

namespace TiltedIsing.Impl.RG

/-- The anchored tree bound gives absolute summability from the
ordinary children’s pinned masses and the marked child’s anchored
mass (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCompleteMajorant_summable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (hOrd : ∀ i, i ≠ root →
      Summable fun y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} =>
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
    (hMark : Summable fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        ‖K root (fun j => (y j).1) (fun j => (y j).2)‖) :
    Summable (jetKernelOneStepCompleteMajorant a g.value K
      (Real.sqrt (cΓ * s)) (fun _ x => sourceAnchoredAreaWeight κ s 0 x)) := by
  classical
  let mass (i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
    (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
  let mark (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
      ‖K root (fun j => (y j).1) (fun j => (y j).2)‖
  let N (i : Fin (r + 1)) := if i = root then ∑' y, mark y else ∑' y, mass i y
  have hN : ∀ i, 0 ≤ N i := by
    intro i
    by_cases hi : i = root
    · simp only [N, ite_eq_left hi]
      exact tsum_nonneg fun y => by unfold mark sourceAnchoredAreaWeight jetPositionWeight; positivity
    · simp only [N, ite_eq_right hi]
      exact tsum_nonneg fun y => by unfold mass jetPositionWeight; positivity
  have hb : ∀ l m : JetLeg,
      (∑' x : ℤ × ℤ, ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x) ≤ c₁ / s := by
    intro l m
    refine (G.line_bound l m).trans ?_
    rw [div_le_div_iff_of_pos_right G.scale_pos]
    exact mul_le_of_le_one_right G.line_pos.le (pow_le_one₀ G.scale_pos.le hs₁)
  have hrow := fun h y i => jetKernelOneStepParentRow_summable a g.value
    (fun t l m => g.translate t l m) κ s (c₁ / s)
    G.line_summable hb root pivot h y i
  have hscale : s ^ 2 * (c₁ / s) = c₁ * s := by field_simp [G.scale_pos.ne']
  exact (jetKernelOneStep_sourceAnchored_spatial_bound a g K root pivot hK
    κ s (Real.sqrt (cΓ * s)) (c₁ * s) G.kappa_nonneg G.scale_pos
    (Real.sqrt_nonneg _) (mul_nonneg G.line_pos.le G.scale_pos.le) N hN
    (fun i hi => by simpa only [N, ite_eq_right hi, mass]
      using And.intro (hOrd i hi) (le_refl (∑' y, mass i y)))
    (by simpa only [N, ite_eq_left rfl, mark] using And.intro hMark (le_refl (∑' y, mark y)))
    (fun h y i => by rw [← hscale]; exact hrow h y i)).1

/-- Replacing the marked input by a unit kernel supported at the zero
tuple preserves the anchored mass criterion. Every ordinary input is
unchanged. This is the auxiliary test needed for the local subtraction
in the two-site pairing (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGCompleteMajorant_pin_summable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (hOrd : ∀ i, i ≠ root →
      Summable fun y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} =>
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) :
    Summable (jetKernelOneStepCompleteMajorant a g.value
      (Function.update K root (fun _ x => if x = 0 then 1 else 0))
      (Real.sqrt (cΓ * s)) (fun _ x => sourceAnchoredAreaWeight κ s 0 x)) := by
  classical
  let L := Function.update K root (fun _ x => if x = 0 then 1 else 0)
  let mark (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
      ‖L root (fun j => (y j).1) (fun j => (y j).2)‖
  have hmark : Summable mark := by
    refine summable_of_ne_finset_zero
      (s := Finset.univ.image (fun α : Fin (a.words root).length → JetLeg =>
        fun j => (α j, (0 : ℤ × ℤ)))) ?_
    intro y hy
    have hx : (fun j => (y j).2) ≠ 0 := by
      intro h
      apply hy
      refine Finset.mem_image.mpr ⟨fun j => (y j).1, Finset.mem_univ _, ?_⟩
      funext j
      exact Prod.ext rfl (congrFun h j).symm
    simp [mark, L, hx]
  exact sourceRGCompleteMajorant_summable_of_shellControl G hs₁ a L root pivot
    (fun i hi => by simpa only [L, Function.update_of_ne hi] using hK i hi)
    (fun i hi => by simpa only [L, Function.update_of_ne hi] using hOrd i hi) hmark

end TiltedIsing.Impl.RG

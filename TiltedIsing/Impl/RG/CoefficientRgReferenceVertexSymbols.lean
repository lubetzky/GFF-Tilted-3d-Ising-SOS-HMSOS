-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
public import TiltedIsing.Impl.RG.JetKernelMoments
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Full incoming symbols at the routed reference momenta -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

private theorem reference_tsum_fin_prod {r : ℕ} (X : Fin r → Type*)
    (F : (i : Fin r) → X i → ℂ) (hF : ∀ i, Summable (fun x => ‖F i x‖)) :
    ∑' x : (i : Fin r) → X i, ∏ i, F i (x i) = ∏ i, ∑' x, F i x := by
  induction r with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ r ih =>
    let Y (i : Fin r) := X i.succ
    let W (i : Fin r) (x : Y i) := F i.succ x
    let G (x : (i : Fin r) → Y i) := ∏ i, W i (x i)
    have hW (i : Fin r) : Summable (fun x => ‖W i x‖) := hF i.succ
    have hG : Summable (fun x => ‖G x‖) := by
      simp only [G, norm_prod]
      exact (jetKernelOneStep_fintype_product_rows (Y := Y)
        (fun i x => ‖W i x‖) (fun i => ∑' x, ‖W i x‖)
        (fun _ _ => norm_nonneg _) hW (fun _ => le_rfl)).1
    let P : X 0 × ((i : Fin r) → Y i) → ℂ := fun z => F 0 z.1 * G z.2
    calc
      _ = ∑' x, P ((Fin.consEquiv X).symm x) :=
        tsum_congr fun x => Fin.prod_univ_succ (fun i => F i (x i))
      _ = ∑' z, P z := (Fin.consEquiv X).symm.tsum_eq P
      _ = (∑' x, F 0 x) * ∑' x, G x := (tsum_mul_tsum_of_summable_norm (hF 0) hG).symm
      _ = (∑' x, F 0 x) * ∏ i : Fin r, ∑' x, W i x := congrArg (_ * ·) (ih Y W hW)
      _ = _ := (Fin.prod_univ_succ (fun i => ∑' x, F i x)).symm

/-- The joint internal sum at fixed routed momenta is the product of
the full incoming ordered symbols, with the original color restriction
on each word. All derivative words are included. The pinned positions
are independent across vertices and the pins may differ. This is the
factorization used after enforcing momentum conservation at each center
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceVertexProduct_eq_symbols_of_carriers
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (n : Fin r → ℕ) (K : Fin r → JetKernel p)
    {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (pin : (i : Fin r) → Fin (n i + 2))
    (α : (i : Fin r) → Fin (n i + 2) → Fin 4)
    (q : (i : Fin r) → Fin (n i + 2) → ℝ × ℝ)
    (mask : (i : Fin r) → (Fin (n i + 2) → Fin 4) → Prop)
    (hc : ∀ i, JetPhysicalCarrier p R (α i) (q i)) :
    let X (i : Fin r) := (Fin (n i + 2) → JetMultiIndex) × JetAnchoredPositionTupleAt (n i + 1) (pin i)
    let F (i : Fin r) (x : X i) :=
      (if mask i (α i) then (K i).value (n i + 2) (fun j => (α i j, x.1 j)) x.2.val else 0) *
        jetSymbolPhase (α i) (q i) x.2.val * jetWordMultiplier (α i) x.1 (q i)
    (∑' x : (i : Fin r) → X i, ∏ i, F i (x i)) =
      ∏ i, if mask i (α i) then (K i).symbol (n i + 1) (α i) (q i) else 0 := by
  classical
  intro X F
  have hF (i : Fin r) : Summable (fun x => ‖F i x‖) := by
    by_cases hm : mask i (α i)
    · apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      refine ⟨fun m => ?_, Summable.of_finite⟩
      let E := jetAnchorShiftEquiv (n i + 1) (pin i)
      let a : Fin (n i + 2) → JetLeg := fun j => (α i j, m j)
      have hpin : Summable (fun x : JetAnchoredPositionTupleAt (n i + 1) (pin i) =>
          ‖(K i).value (n i + 2) a x.val‖) := by
        apply E.summable_iff.mp
        refine ((hK i).pinned_summable hκ hρ hs (n i) a).congr fun x => ?_
        change _ = ‖(K i).value (n i + 2) a (fun j => x.val j - x.val (pin i))‖
        simp only [sub_eq_add_neg, (K i).norm_translate]
      refine (hpin.mul_right ‖jetWordMultiplier (α i) m (q i)‖).congr fun x => ?_
      simp [F, hm, a, jetSymbolPhase, Complex.norm_exp]
    · simp [F, hm]
  rw [reference_tsum_fin_prod X F hF]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hm : mask i (α i)
  · rw [ite_eq_left hm, (hF i).of_norm.tsum_prod, tsum_fintype,
      ← (K i).symbolAt_eq_symbol _ (pin i) (α i) (q i) (by
        rw [← jetPhysicalMomentum_sum]
        exact (hc i).2)]
    unfold JetKernel.symbolAt
    apply Finset.sum_congr rfl
    intro m _
    simp only [F, ite_eq_left hm, tsum_mul_right]
  · simp [F, hm]

end TiltedIsing.Impl.RG

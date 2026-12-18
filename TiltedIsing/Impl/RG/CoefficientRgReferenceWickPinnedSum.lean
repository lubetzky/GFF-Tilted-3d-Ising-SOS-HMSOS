-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexWickMass
public import TiltedIsing.Impl.RG.JetKernelOneStepWickAbsolute
import TiltedIsing.Impl.RG.DiracParityGraphSums
import Mathlib.Tactic

/-! # Absolute pinned sums of complete signed reference words -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceShiftedProduct_summable
    {V Y : Type*} {q : ℕ} (G : DiracConnectedIncidence V q)
    (W : Y → ℝ) (δ : Y → Fin q → ℤ × ℤ) (F : Fin q → ℤ × ℤ → ℝ)
    (hW₀ : ∀ y, 0 ≤ W y) (hW : Summable W)
    (hF₀ : ∀ e x, 0 ≤ F e x) (hF : ∀ e, Summable (F e)) :
    Summable (fun y : DiracAnchoredPositions G × Y =>
      W y.2 * ∏ e, F e (G.increments y.1 e + δ y.2 e)) := by
  let P (x : Fin q → ℤ × ℤ) := ∏ e, F e (x e)
  have hP : Summable P := dirac_independent_edge_product_summable q F hF hF₀
  have hh : Summable (fun y : Y × (Fin q → ℤ × ℤ) => W y.1 * P y.2) := by
    apply (summable_prod_of_nonneg (fun y => mul_nonneg (hW₀ y.1)
      (Finset.prod_nonneg fun _ _ => hF₀ _ _))).mpr
    refine ⟨fun y => hP.mul_left (W y), ?_⟩
    simpa only [tsum_mul_left] using hW.mul_right (∑' x, P x)
  let E (y : DiracAnchoredPositions G × Y) : Y × (Fin q → ℤ × ℤ) :=
    (y.2, fun e => G.increments y.1 e + δ y.2 e)
  have hi : Function.Injective E := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have hy : y = y' := congrArg Prod.fst h
    subst y'
    exact Prod.ext (G.increments_injective (funext fun e =>
      add_right_cancel (congrFun (congrArg Prod.snd h) e))) rfl
  exact hh.comp_injective hi

/-- The complete, signed matching is absolutely summable in the
pinned spatial coordinates at any retained degree. The child norms
supply the sums over pinned words. For fixed offsets the shifted
tree increments are injective, so the spatial line bounds pay the
center sum. There is no sum over contraction orders here
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceWickMatching_pinnedSummable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} {g : JetKernelOneStepPairingData p}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    (hword : ∀ i, 2 ≤ (A.words i).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (a : Fin (q + q + n) → JetLeg) (σ : Equiv.Perm (Fin q)) :
    let E := A.vertexPositionEquiv pivot root (ℤ × ℤ)
    Summable (fun y : A.PinnedVertexPositions pivot root (ℤ × ℤ) =>
      ‖jetWickMatchingTerm A g.value (jetKernelOneStepMaskedInput A mask K) σ
        (fun i => (a i, (E.symm y).val i))‖) := by
  intro E
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let Y (i : Fin r) := {z : Fin (A.words i).length → ℤ × ℤ // z (pivot i) = 0}
    let b (e : Fin q) := Fin.castAdd n (Fin.castAdd q (σ e))
    let c (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let off (y : (v : Fin r) → Y v) (i : Fin (q + q + n)) := (y (A.owner i)).val (A.wordSlot i)
    let W (v : Fin r) (y : Y v) :=
      ‖jetKernelOneStepMaskedInput A mask K v (a ∘ (A.words v).get) y.val‖
    let F (e : Fin q) (x : ℤ × ℤ) := ‖g.value (a (b e), x) (a (c e), 0)‖
    have hW (v : Fin r) : Summable (W v) := by
      by_cases hv : mask v (a ∘ (A.words v).get)
      · simp only [W, jetKernelOneStepMaskedInput, ite_eq_left hv]
        refine ((hK v).vertexPinned_diameter_summable hκ hρ S.scale_pos
          (hword v) (a ∘ (A.words v).get) (pivot v)).of_nonneg_of_le
          (fun _ => norm_nonneg _) ?_
        intro x
        exact le_mul_of_one_le_left (norm_nonneg _)
          (le_add_of_nonneg_right (NNReal.coe_nonneg (jetPositionDiameter x.val)))
      · simp [W, jetKernelOneStepMaskedInput, hv]
    have hP : Summable (fun y : (v : Fin r) → Y v => ∏ v, W v (y v)) :=
      (jetKernelOneStep_fintype_product_rows W (fun v => ∑' y, W v y)
        (fun _ _ => norm_nonneg _) hW (fun _ => le_rfl)).1
    have hF (e : Fin q) : Summable (F e) := by
      refine (S.line_summable (a (b e)) (a (c e))).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro x
      exact le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _)))
    have h := referenceShiftedProduct_summable G (fun y : (v : Fin r) → Y v => ∏ v, W v (y v))
      (fun y e => off y (b e) - off y (c e)) F
      (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) hP (fun _ _ => norm_nonneg _) hF
    refine (h.mul_left ‖(Equiv.Perm.sign σ : ℂ)‖).congr fun y => ?_
    let x := (E.symm y).val
    have hK' (i : Fin r) : ‖jetKernelOneStepMaskedInput A mask K i (a ∘ (A.words i).get)
        (x ∘ (A.words i).get)‖ = W i (y.2 i) := by
      have hx : x ∘ (A.words i).get = fun l => (y.2 i).val l + y.1.val i :=
        funext (A.vertexPositionEquiv_symm_child pivot root y i)
      rw [hx, jetKernelOneStepMaskedInput_translate, norm_mul, renormalizedLatticeCharacter_norm,
        mul_one]
    have hg (e : Fin q) :
        ‖g.value (a (b e), x (b e)) (a (c e), x (c e))‖ =
          F e (G.increments y.1 e + (off y.2 (b e) - off y.2 (c e))) := by
      have hx : x (b e) - x (c e) =
          G.increments y.1 e + (off y.2 (b e) - off y.2 (c e)) := by
        change (off y.2 (b e) + y.1.val (A.owner (b e))) -
          (off y.2 (c e) + y.1.val (A.owner (c e))) =
          (y.1.val (A.owner (b e)) - y.1.val (A.owner (c e))) + _
        abel
      rw [← hx]
      simpa only [F, sub_eq_add_neg, add_neg_cancel] using
        congrArg norm (g.translate (-x (c e)) (a (b e), x (b e)) (a (c e), x (c e))).symm
    simp only [jetWickMatchingTerm, ite_eq_left hc, jetKernelOneStepInputProduct,
      gaussianMomentCoefficient, norm_mul, norm_prod]
    change ‖(Equiv.Perm.sign σ : ℂ)‖ * _ =
      (∏ i, ‖jetKernelOneStepMaskedInput A mask K i (a ∘ (A.words i).get)
        (x ∘ (A.words i).get)‖) * (‖(Equiv.Perm.sign σ : ℂ)‖ *
          ∏ e, ‖g.value (a (b e), x (b e)) (a (c e), x (c e))‖)
    simp only [hK', hg]
    ring
  · simp [jetWickMatchingTerm, hc]

end TiltedIsing.Impl.RG

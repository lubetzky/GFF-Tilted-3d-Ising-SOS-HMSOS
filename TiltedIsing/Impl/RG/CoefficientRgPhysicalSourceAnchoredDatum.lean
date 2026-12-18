-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDatumNorm
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import Mathlib.Tactic

/-! # The signed fixed-datum estimate with an anchored source -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- Retained-leg permutations preserve the area weight with the fixed
source included in the diameter. -/
theorem sourceAnchoredAreaWeight_permute (κ s : ℝ) {n : ℕ}
    (u : ℤ × ℤ) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    sourceAnchoredAreaWeight κ s u (x ∘ π) = sourceAnchoredAreaWeight κ s u x := by
  have hr (z : Fin n → ℤ × ℤ) :
      Set.range (fun j => rgIntegerDisplacement ((Fin.cons u z : Fin (n + 1) → ℤ × ℤ) j)) =
        insert (rgIntegerDisplacement u) (Set.range fun j => rgIntegerDisplacement (z j)) := by
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · exact Set.mem_insert_of_mem _ ⟨k, by simp⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨j.succ, by simp⟩
  unfold sourceAnchoredAreaWeight jetPositionWeight
  rw [jetKernelOneStep_diameter_eq_range, jetKernelOneStep_diameter_eq_range, hr, hr]
  have hx : (fun i => rgIntegerDisplacement ((x ∘ π) i)) =
      (fun i => rgIntegerDisplacement (x i)) ∘ π := rfl
  rw [hx, π.surjective.range_comp]

/-- A shell control gives summability and a spatial bound for the signed
antisymmetric contraction of one datum. Only the marked child needs an
unpinned mass. This estimate uses (s ≤ 1) to bound all jet orders
uniformly, before any summation over degrees (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingDatum_sourceAnchored_total_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (ha : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ) (hN0 : ∀ i, 0 ≤ N i)
    (hOrd : ∀ i, i ≠ root →
      let mass (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0}) :=
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
      Summable mass ∧ ∑' y, mass y ≤ N i)
    (hMark :
      let mass (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) : ℝ :=
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖
      Summable mass ∧ ∑' y, mass y ≤ N root) :
    let mass (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        ‖jetKernelOneStepAlternatingContraction a g.value K u.1 u.2‖ / (n.factorial : ℝ)
    Summable mass ∧ (∑' u, mass u) ≤
      (1 / ∏ i, ((a.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((Real.sqrt (cΓ * s)) ^ (2 * (q - r)) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  letI := G.normedGroup
  letI := G.innerSpace
  let R := Real.sqrt (cΓ * s)
  let W (_ : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := sourceAnchoredAreaWeight κ s 0 x
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hb : ∀ l m : JetLeg,
      (∑' x : ℤ × ℤ, ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x) ≤ c₁ / s := by
    intro l m
    refine (G.line_bound l m).trans ?_
    rw [div_le_div_iff_of_pos_right G.scale_pos]
    exact mul_le_of_le_one_right G.line_pos.le (pow_le_one₀ G.scale_pos.le hs₁)
  have hr := fun h y i => jetKernelOneStepParentRow_summable a g.value
    (fun t l m => g.translate t l m) κ s (c₁ / s)
    G.line_summable hb root pivot h y i
  have hr' : s ^ 2 * (c₁ / s) = c₁ * s := by field_simp
  have hsp := jetKernelOneStep_sourceAnchored_spatial_bound a g K root pivot hK κ s R (c₁ * s)
    G.kappa_nonneg G.scale_pos hR (mul_nonneg G.line_pos.le G.scale_pos.le)
    N hN0 hOrd hMark (fun h y i => by rw [← hr']; exact hr h y i)
  have hL (l : JetLeg × (ℤ × ℤ)) : ‖G.left l‖ ≤ R :=
    (G.left_bound l).trans (mul_le_of_le_one_right hR (pow_le_one₀ G.scale_pos.le hs₁))
  have hU (l : JetLeg × (ℤ × ℤ)) : ‖G.right l‖ ≤ R :=
    (G.right_bound l).trans (mul_le_of_le_one_right hR (pow_le_one₀ G.scale_pos.le hs₁))
  have hOut := sourceRGAlternatingDatum_total_le_of_complete a ha g.value K G.left G.right
    hR G.gram hL hU W (fun _ x => by unfold W sourceAnchoredAreaWeight jetPositionWeight; positivity)
    (fun _ x π => sourceAnchoredAreaWeight_permute κ s 0 x π) hsp.1
  exact ⟨hOut.1, hOut.2.trans (mul_le_mul_of_nonneg_left hsp.2 (by positivity))⟩

/-- The anchored signed estimate applies to the actual marked raw color
term. The ordinary slots carry the masked zero-source kernel and the
marked slot carries the masked raw derivative. -/
theorem sourceRGRawMarkedColor_sourceAnchored_total_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (V : JetKernel p)
    (K : SourceRGRawKernel) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (N : Fin (r + 1) → ℝ) (hN0 : ∀ i, 0 ≤ N i) :
    let marked α x := if d.mask root α then K (d.family.words root).length α x else 0
    let ord := jetKernelOneStepMaskedInput d.family d.mask (fun _ => V)
    (∀ i, i ≠ root →
      let mass (y : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0}) :=
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖ord i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
      Summable mass ∧ ∑' y, mass y ≤ N i) →
    (let mass (y : Fin (d.family.words root).length → JetLeg × (ℤ × ℤ)) : ℝ :=
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        ‖marked (fun j => (y j).1) (fun j => (y j).2)‖
     Summable mass ∧ ∑' y, mass y ≤ N root) →
    let inputs := Function.update (fun _ => V.value) root K
    let mass (u : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        ‖sourceRGRawColorContraction g (r + 1) d inputs d.external u.1 u.2‖ /
          (d.external.factorial : ℝ)
    Summable mass ∧ (∑' u, mass u) ≤
      (1 / ∏ i, ((d.family.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
            Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
          ((Real.sqrt (cΓ * s)) ^ (2 * (d.pairs - r)) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  classical
  intro marked ord hOrd hMark inputs mass
  let U := sourceRGRawMaskedInput d.family d.mask inputs
  have hU : U = Function.update ord root marked := by
    dsimp only [U, inputs]
    rw [sourceRGRawMaskedInput_update_jetKernel]
    unfold jetKernelOneStepRawSlotInput
    funext i α x
    by_cases hi : i = root
    · subst i
      simp only [Function.update_self]
      by_cases hm : d.mask root α <;> simp [marked, hm]
    · simp only [Function.update, dif_neg hi, ord]
  have huv (i : Fin (r + 1)) (hi : i ≠ root) : U i = ord i := by
    rw [hU, Function.update_of_ne hi]
  have hur : U root = marked := by rw [hU, Function.update_self]
  have hK (i : Fin (r + 1)) (hi : i ≠ root) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖U i α (fun j => x j + t)‖ = ‖U i α x‖ := by
    rw [huv i hi]
    exact jetKernelOneStepMaskedInput_norm_translate d.family d.mask (fun _ => V) i α x t
  have h := sourceRGAlternatingDatum_sourceAnchored_total_le_of_shellControl G hs₁ d.family
    (fun j => (d.length j).symm ▸ d.even j) U root pivot hK N hN0
    (fun i hi => by rw [huv i hi]; exact hOrd i hi)
    (by rw [hur]; exact hMark)
  have hraw (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
      sourceRGRawColorContraction g (r + 1) d inputs d.external α x =
        jetKernelOneStepAlternatingContraction d.family g.value U α x := by
    change sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction d.family g.value U) d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    rfl
  dsimp only [mass]
  simp only [hraw]
  exact h

end TiltedIsing.Impl.RG

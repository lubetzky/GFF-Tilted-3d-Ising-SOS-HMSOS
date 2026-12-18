-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePlanarReindex
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWinding
public import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.Tactic

/-! # Signed winding split for a shell contraction product

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. At fixed quotient vertex positions, expand all
periodized edges. The consistent edge images reindex to anchored
vertex lifts. The inconsistent images are the signed winding defect.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A signed product of actual image sums splits into a planar image sum
and a winding sum. The edge list may include repeated edges and loops,
as happens for a fixed permutation in a shell determinant. -/
theorem finiteVolumeShellProduct_eq_planar_add_winding
    {V : Type*} {m : ℕ} (Γ : AddSubgroup (ℤ × ℤ))
    (root : V) (head tail : Fin m → V)
    (hconnected : ∀ v, Relation.ReflTransGen (finiteVolumeImageAdjacent head tail) root v)
    (x : V → ℤ × ℤ) (τ : Fin m → AddChar Γ ℂ) (g : Fin m → (ℤ × ℤ) → ℂ)
    (sign : ℂ)
    (hs : ∀ e, Summable (fun γ : Γ =>
      ‖τ e γ * g e (x (head e) - x (tail e) + γ.val)‖)) :
    let L := fun e (γ : Γ) => τ e γ * g e (x (head e) - x (tail e) + γ.val)
    let consistent := fun γ : Fin m → Γ => ∃ η : {η : V → Γ // η root = 0},
      ∀ e, γ e = η.val (head e) - η.val (tail e)
    sign * (∏ e, ∑' γ, L e γ) =
      (∑' η : {η : V → Γ // η root = 0}, sign * ∏ e,
        (τ e (η.val (head e)) * τ e (-η.val (tail e))) *
          g e ((x (head e) + (η.val (head e)).val) -
            (x (tail e) + (η.val (tail e)).val))) +
      ∑' γ, if consistent γ then 0 else sign * ∏ e, L e (γ e) := by
  intro L consistent
  have hprod := jetWick_split_product_hasSum L (fun e => ∑' γ, L e γ) hs
    (fun e => (hs e).of_norm.hasSum)
  let f := fun γ : Fin m → Γ => sign * ∏ e, L e (γ e)
  have hf : Summable (fun γ => ‖f γ‖) := by
    simp only [f, norm_mul, norm_prod]
    exact ((jetKernelOneStep_fintype_product_rows (fun e γ => ‖L e γ‖)
      (fun e => ∑' γ, ‖L e γ‖) (fun _ _ => norm_nonneg _) hs (fun _ => le_rfl)).1).mul_left _
  have hl : Summable (fun γ => if consistent γ then f γ else 0) := by
    apply Summable.of_norm
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro γ
    split_ifs <;> simp
  have hr : Summable (fun γ => if consistent γ then 0 else f γ) := by
    apply Summable.of_norm
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro γ
    split_ifs <;> simp
  have hplanar :
      (∑' γ, if consistent γ then f γ else 0) =
        ∑' η : {η : V → Γ // η root = 0}, sign * ∏ e,
          (τ e (η.val (head e)) * τ e (-η.val (tail e))) *
            g e ((x (head e) + (η.val (head e)).val) -
              (x (tail e) + (η.val (tail e)).val)) := by
    rw [← finiteVolumePlanarImages_signed_tsum Γ root head tail hconnected x τ g sign]
    change (∑' γ, if consistent γ then f γ else 0) =
      ∑' γ : {γ // γ ∈ {γ | consistent γ}}, f γ.val
    rw [tsum_subtype]
    rfl
  rw [← hplanar, ← hl.tsum_add hr, ← (hprod.mul_left sign).tsum_eq]
  apply tsum_congr
  intro γ
  by_cases hγ : consistent γ <;> simp [f, hγ]

/-- The winding contribution of a fixed contraction product has the
root-scale exponential bound as soon as inconsistent image assignments
charge a period-length path. The absolute sum retains the spatial reserve
in each summand. -/
theorem finiteVolumeShellProduct_winding_error_le_of_length
    {V : Type*} {m : ℕ} (Γ : AddSubgroup (ℤ × ℤ))
    (root : V) (head tail : Fin m → V)
    (hconnected : ∀ v, Relation.ReflTransGen (finiteVolumeImageAdjacent head tail) root v)
    (x : V → ℤ × ℤ) (τ : Fin m → AddChar Γ ℂ) (g : Fin m → (ℤ × ℤ) → ℂ)
    (sign : ℂ)
    (hs : ∀ e, Summable (fun γ : Γ =>
      ‖τ e γ * g e (x (head e) - x (tail e) + γ.val)‖))
    (length : (Fin m → Γ) → ℝ) (c N s : ℝ) (hc : 0 ≤ c) :
    let L := fun e (γ : Γ) => τ e γ * g e (x (head e) - x (tail e) + γ.val)
    let f := fun γ : Fin m → Γ => sign * ∏ e, L e (γ e)
    let consistent := fun γ : Fin m → Γ => ∃ η : {η : V → Γ // η root = 0},
      ∀ e, γ e = η.val (head e) - η.val (tail e)
    (∀ γ, ¬ consistent γ → Real.sqrt (N * s) ≤ length γ) →
    Summable (fun γ => Real.exp (c * length γ) * ‖f γ‖) →
    ‖sign * (∏ e, ∑' γ, L e γ) -
      (∑' η : {η : V → Γ // η root = 0}, sign * ∏ e,
        (τ e (η.val (head e)) * τ e (-η.val (tail e))) *
          g e ((x (head e) + (η.val (head e)).val) -
            (x (tail e) + (η.val (tail e)).val)))‖ ≤
      Real.exp (-c * Real.sqrt (N * s)) *
        ∑' γ, Real.exp (c * length γ) * ‖f γ‖ := by
  intro L f consistent hlength hsum
  have he := finiteVolumeShellProduct_eq_planar_add_winding Γ root head tail hconnected
    x τ g sign hs
  dsimp only at he
  rw [he, add_sub_cancel_left]
  have h := finiteVolumeWinding_tsum_norm_le_of_length (fun γ => ¬ consistent γ) f length
    c N s hc hlength hsum
  have hmark : (fun γ => if consistent γ then 0 else f γ) =
      (fun γ => if ¬ consistent γ then f γ else 0) := by
    funext γ
    by_cases hγ : consistent γ <;> simp [hγ]
  change ‖∑' γ, if consistent γ then 0 else f γ‖ ≤ _
  rw [hmark]
  exact h

end TiltedIsing.Impl.RG

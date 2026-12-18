-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitMass
import Mathlib.Tactic

/-! # Signed sums over the intermediate Wick sites -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- An absolutely summable product of finitely many signed rows has
sum equal to the product of their sums. The row types may depend on
which Wick line is being split. -/
theorem jetWick_split_product_hasSum
    {q : ℕ} {Z : Fin q → Type*} (L : (i : Fin q) → Z i → ℂ) (C : Fin q → ℂ)
    (hs : ∀ i, Summable (fun z => ‖L i z‖))
    (hC : ∀ i, HasSum (L i) (C i)) :
    HasSum (fun z : (i : Fin q) → Z i => ∏ i, L i (z i)) (∏ i, C i) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    let e := Fin.consEquiv Z
    let f (z : (i : Fin q) → Z i.succ) := ∏ i : Fin q, L i.succ (z i)
    have htail := ih (fun i => L i.succ) (fun i => C i.succ)
      (fun i => hs i.succ) (fun i => hC i.succ)
    have hprod :
        Summable (fun z : (i : Fin (q + 1)) → Z i => ‖∏ i, L i (z i)‖) := by
      simp only [norm_prod]
      exact (jetKernelOneStep_fintype_product_rows (fun i z => ‖L i z‖)
        (fun i => ∑' z, ‖L i z‖) (fun _ _ => norm_nonneg _) hs (fun _ => le_rfl)).1
    have hp : Summable (fun z : Z 0 × ((i : Fin q) → Z i.succ) => L 0 z.1 * f z.2) := by
      apply (hprod.of_norm.comp_injective e.injective).congr
      intro z
      change (∏ i, L i ((Fin.cons z.1 z.2) i)) = _
      simp [Fin.prod_univ_succ, f]
    have heq := (hC 0).summable.tsum_mul_tsum htail.summable hp
    rw [(hC 0).tsum_eq, htail.tsum_eq, ← Fin.prod_univ_succ] at heq
    suffices he : (∑' z : (i : Fin (q + 1)) → Z i, ∏ i, L i (z i)) = ∏ i, C i by
      exact he ▸ hprod.of_norm.hasSum
    rw [← e.tsum_eq]
    trans ∑' z : Z 0 × ((i : Fin q) → Z i.succ), L 0 z.1 * f z.2
    · apply tsum_congr
      intro z
      change (∏ i, L i ((Fin.cons z.1 z.2) i)) = _
      simp [Fin.prod_univ_succ, f]
    · exact heq.symm

/-- Expand a complete connected Wick product into a joint sum over
occurrences and split sites. The mass proof permits an enlarged common
bound for the split self-lines while retaining the original tree lines. -/
theorem jetWick_split_matching_tsum
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤)
    {V : Type*} (Z : Fin q → Type*)
    (C : V → Matrix (Fin q) (Fin q) ℂ) (K : V → ℂ)
    (R : ℝ) (hR : 0 < R) (hC : ∀ v i j, ‖C v i j‖ ≤ R ^ 2)
    (L : (v : V) → (i : Fin q) → Z i → ℂ)
    (hL : ∀ v i, Summable (fun z => ‖L v i z‖))
    (hrow : ∀ v i, HasSum (L v i) (C v (σ i) i))
    (hloop : ∀ v i, a.blackVertex (σ i) = a.whiteVertex i →
      (∑' z, ‖L v i z‖) ≤ R ^ 2)
    (hcross : ∀ v i, a.blackVertex (σ i) ≠ a.whiteVertex i →
      (∑' z, ‖L v i z‖) = ‖C v (σ i) i‖)
    (hK : Summable (fun v => ‖K v‖ * jetKernelOneStepWickMajorant a (C v) R)) :
    (∑' v, K v * ∏ i, C v (σ i) i) =
      ∑' w : V × ((i : Fin q) → Z i), K w.1 * ∏ i, L w.1 i (w.2 i) := by
  have hs := jetWick_split_sites_joint_summable a heven σ hconn Z C K R hR hC L
    hL hloop hcross hK
  rw [hs.of_norm.tsum_prod]
  apply tsum_congr
  intro v
  change K v * (∏ i, C v (σ i) i) = ∑' z : (i : Fin q) → Z i, K v * ∏ i, L v i (z i)
  rw [tsum_mul_left, (jetWick_split_product_hasSum (L v) (fun i => C v (σ i) i)
    (hL v) (hrow v)).tsum_eq]

end TiltedIsing.Impl.RG

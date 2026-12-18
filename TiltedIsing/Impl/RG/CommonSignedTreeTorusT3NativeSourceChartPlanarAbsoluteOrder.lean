-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Joint summability of retained lifts and assembled connected orders -/

public section

namespace TiltedIsing.Impl.RG

/-- Absolute colour masses on retained fibres control the joint sum
after the colour coefficients are assembled within each order. -/
theorem sourcedPlanarOrder_lift_summable_of_colourMass
    {Y : Type*} {D : ℕ → Type*} (f : (r : ℕ) → D r → Y → ℂ)
    (hF : ∀ r d, Summable (fun y => ‖f r d y‖))
    (hMass : Summable (fun p : Σ r, D r => ∑' y, ‖f p.1 p.2 y‖)) :
    Summable (fun p : Y × ℕ => ‖∑' d, f p.2 d p.1‖) := by
  let A := Σ r, D r
  let mass (p : A × Y) := ‖f p.1.1 p.1.2 p.2‖
  have hAY : Summable mass :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun p => hF p.1 p.2, hMass⟩
  have hYA := hAY.prod_symm
  let g (y : Y) (r : ℕ) := ∑' d, ‖f r d y‖
  have hg (y : Y) : Summable (g y) :=
    ((summable_sigma_of_nonneg (fun p : A => norm_nonneg (f p.1 p.2 y))).mp
      (hYA.prod_factor y)).2
  have hG (y : Y) : (∑' r, g y r) = ∑' p : A, mass (p, y) := by
    have h : Summable (fun p : A => mass (p, y)) := hYA.prod_factor y
    exact h.tsum_sigma.symm
  have hAll : Summable (fun p : Y × ℕ => g p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p : Y × ℕ => tsum_nonneg fun _ => norm_nonneg _)).mpr
    refine ⟨hg, ?_⟩
    exact hYA.prod.congr (fun y => (hG y).symm)
  refine hAll.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  have h : Summable (fun d : D p.2 => ‖f p.2 d p.1‖) :=
    (hYA.prod_factor p.1).sigma_factor p.2
  exact norm_tsum_le_tsum_norm h

/-- Ungroup the complete degree, retained selection and colour count into
the canonical colour data used by the raw connected orders. -/
theorem sourcedPlanarColourMass_summable_of_grouped
    (mass : (r : ℕ) → JetKernelOneStepColorDatum (r + 1) → ℝ)
    (hn : ∀ r d, 0 ≤ mass r d)
    (h : Summable (fun z : Σ r : ℕ, Fin (r + 1) → ℕ =>
      ∑ b : {b // b ∈ jetKernelOneStepRetainedBox z.2}, ∑ S, ∑ c,
        mass z.1 (jetKernelOneStepDatumOfFiber (by omega) z.2 b.val S c))) :
    Summable (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 1) => mass z.1 z.2) := by
  classical
  let I := Σ r : ℕ, Fin (r + 1) → ℕ
  let equiv (r : ℕ) := jetKernelOneStepCanonicalEquiv (r := r + 1) (by omega)
  let f (r : ℕ) (u : JetKernelOneStepCanonicalIndex (r + 1)) := mass r ((equiv r).symm u)
  let grouped (z : I) :=
    ∑ b : {b // b ∈ jetKernelOneStepRetainedBox z.2}, ∑ S, ∑ c, f z.1 ⟨z.2, b, S, c⟩
  have hg : Summable grouped := h
  have hNonneg (z : I) : 0 ≤ grouped z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn z.1 _
  obtain ⟨hp, hOrders⟩ := (summable_sigma_of_nonneg hNonneg).mp hg
  have hFibre (r : ℕ) (d : Fin (r + 1) → ℕ) :
      (∑' z : (e : {e // e ∈ jetKernelOneStepRetainedBox d}) ×
        (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) ×
        JetKernelOneStepColorFiber d e.val S, f r ⟨d, z⟩) = grouped ⟨r, d⟩ := by
    rw [tsum_fintype, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_sigma]
  have hf (r : ℕ) : Summable (f r) := by
    apply (summable_sigma_of_nonneg (fun p : JetKernelOneStepCanonicalIndex (r + 1) => hn r _)).mpr
    exact ⟨fun _ => Summable.of_finite, (hp r).congr fun d => (hFibre r d).symm⟩
  have hf' (r : ℕ) : Summable (mass r) := (equiv r).symm.summable_iff.mp (hf r)
  refine (summable_sigma_of_nonneg (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 1) =>
    hn z.1 z.2)).mpr ⟨hf', ?_⟩
  have hEq (r : ℕ) : (∑' d, mass r d) = ∑' q, grouped ⟨r, q⟩ := by
    rw [← (equiv r).symm.tsum_eq (mass r)]
    change (∑' z, f r z) = _
    exact (hf r).tsum_sigma.trans (tsum_congr (hFibre r))
  exact hOrders.congr fun r => (hEq r).symm

end TiltedIsing.Impl.RG

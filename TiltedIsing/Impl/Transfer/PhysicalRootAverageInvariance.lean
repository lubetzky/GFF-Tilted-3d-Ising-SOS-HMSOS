-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosRootAverage

/-! # Translation invariance of the physical root average
§6.2.3 [`sec:hmsos-rooting`]: the average descends to both translation quotients. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

private theorem sum_range_shift_neg (f : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) - 1)) =
      (∑ i ∈ Finset.range n, f (i : ℤ)) + f (-1) - f ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [Nat.cast_succ]
      ring_nf

private theorem sum_range_periodic_neg (f : ℤ → ℝ) (n : ℕ)
    (hperiod : ∀ x, f (x + (n : ℤ)) = f x) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) - 1)) =
      ∑ i ∈ Finset.range n, f (i : ℤ) := by
  have hshift := sum_range_shift_neg f n
  have hend : f (-1) = f ((n : ℤ) - 1) := by
    calc
      f (-1) = f (-1 + (n : ℤ)) := (hperiod (-1)).symm
      _ = f ((n : ℤ) - 1) := by congr 1 <;> omega
  rw [hend] at hshift
  linarith

private theorem sum_range_periodic_pos (f : ℤ → ℝ) (n : ℕ)
    (hperiod : ∀ x, f (x + (n : ℤ)) = f x) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) + 1)) =
      ∑ i ∈ Finset.range n, f (i : ℤ) := by
  have hshift := sum_range_periodic_neg (fun x => f (x + 1)) n (by
    intro x
    have h := hperiod (x + 1)
    convert h using 1 <;> congr 1 <;> omega)
  have hshift' :
      (∑ i ∈ Finset.range n, f (i : ℤ)) =
        ∑ i ∈ Finset.range n, f ((i : ℤ) + 1) := by
    simpa using hshift
  exact hshift'.symm

private theorem sum_range_periodic_shift (f : ℤ → ℝ) (n : ℕ)
    (hperiod : ∀ x, f (x + (n : ℤ)) = f x) (k : ℤ) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) - k)) =
      ∑ i ∈ Finset.range n, f (i : ℤ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hperiod' (x : ℤ) : f (x + (n : ℤ) - (k : ℤ)) = f (x - (k : ℤ)) := by
        convert hperiod (x - (k : ℤ)) using 1 <;> congr 1 <;> omega
      have hstep := sum_range_periodic_neg (fun x => f (x - (k : ℤ))) n hperiod'
      calc
        (∑ i ∈ Finset.range n, f ((i : ℤ) - ((k : ℤ) + 1))) =
            ∑ i ∈ Finset.range n, f (((i : ℤ) - 1) - (k : ℤ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              congr 1 <;> omega
        _ = ∑ i ∈ Finset.range n, f ((i : ℤ) - (k : ℤ)) := hstep
        _ = ∑ i ∈ Finset.range n, f (i : ℤ) := ih
  | pred k ih =>
      have hperiod' (x : ℤ) : f (x + (n : ℤ) + (k : ℤ)) = f (x + (k : ℤ)) := by
        convert hperiod (x + (k : ℤ)) using 1 <;> congr 1 <;> omega
      have hstep := sum_range_periodic_pos (fun x => f (x + (k : ℤ))) n hperiod'
      calc
        (∑ i ∈ Finset.range n, f ((i : ℤ) - (-(k : ℤ) - 1))) =
            ∑ i ∈ Finset.range n, f (((i : ℤ) + 1) + (k : ℤ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              congr 1 <;> omega
        _ = ∑ i ∈ Finset.range n, f ((i : ℤ) + (k : ℤ)) := hstep
        _ = ∑ i ∈ Finset.range n, f (i : ℤ) := by
              simpa using ih

private theorem sum_double_periodic_shift (f : ℤ × ℤ → ℝ) (n : ℕ)
    (hperiod₁ : ∀ x, f (x.1 + (n : ℤ), x.2) = f x)
    (hperiod₂ : ∀ x, f (x.1, x.2 + (n : ℤ)) = f x) (k l : ℤ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      f ((i : ℤ) - k, (j : ℤ) - l)) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) := by
  let g : ℤ → ℝ := fun x =>
    ∑ j ∈ Finset.range n, f (x, (j : ℤ) - l)
  have hg (x : ℤ) : g (x + (n : ℤ)) = g x := by
    dsimp [g]
    apply Finset.sum_congr rfl
    intro j hj
    exact hperiod₁ (x, (j : ℤ) - l)
  have hx := sum_range_periodic_shift g n hg k
  have hy :
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        f ((i : ℤ), (j : ℤ) - l)) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact sum_range_periodic_shift (fun y => f ((i : ℤ), y)) n
      (fun y => hperiod₂ ((i : ℤ), y)) l
  calc
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      f ((i : ℤ) - k, (j : ℤ) - l)) =
        ∑ i ∈ Finset.range n, g ((i : ℤ) - k) := rfl
    _ = ∑ i ∈ Finset.range n, g (i : ℤ) := hx
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        f ((i : ℤ), (j : ℤ) - l) := rfl
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) := hy


/-- Vertical rooting of an unrooted physical height (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosRootOfHeight {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : PhysicalHmsosRoot n Θ₁ Θ₂ :=
  ⟨fun x => H.1 x - H.1 0, by
    constructor
    · apply (Set.ext_iff.mp (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂) _).mpr
      intro x
      obtain ⟨h₁,h₂,h₃⟩ := ((Set.ext_iff.mp (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂) H.1).mp H.2) x
      exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
    · change H.1 (0,0) - H.1 (0,0) = 0
      omega⟩

/-- Winding periods cancel under physical rerooting, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosReroot_periods {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) (z : ℤ × ℤ) :
    physicalHmsosReroot (z.1 + (n : ℕ),z.2) H = physicalHmsosReroot z H ∧
    physicalHmsosReroot (z.1,z.2 + (n : ℕ)) H = physicalHmsosReroot z H := by
  constructor
  all_goals
    apply Subtype.ext
    funext x
    simp only [physicalHmsosReroot_apply,Prod.fst_add,Prod.snd_add]
  · have h₁ := ((physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2.1) (x+z)).1
    have h₂ := ((physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2.1) z).1
    dsimp at h₁ h₂
    change H.1 (x.1 + (z.1 + (n : ℕ)),x.2+z.2) - H.1 (z.1+(n : ℕ),z.2) = _
    rw [show x.1 + (z.1 + (n : ℕ)) = x.1+z.1+(n : ℕ) by ring,h₁,h₂]
    ring
  · have h₁ := ((physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2.1) (x+z)).2.1
    have h₂ := ((physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2.1) z).2.1
    dsimp at h₁ h₂
    change H.1 (x.1+z.1,x.2 + (z.2 + (n : ℕ))) - H.1 (z.1,z.2+(n : ℕ)) = _
    rw [show x.2 + (z.2 + (n : ℕ)) = x.2+z.2+(n : ℕ) by ring,h₁,h₂]
    ring

/-- Every physical base translation permutes the uniform root average
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosRootAverage_reroot {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ) (H : PhysicalHmsosRoot n Θ₁ Θ₂)
    (w : ℤ × ℤ) :
    physicalHmsosRootAverage f (physicalHmsosReroot w H) =
      physicalHmsosRootAverage f H := by
  unfold physicalHmsosRootAverage
  congr 1
  simp only [Fintype.sum_prod_type,physicalHmsosReroot_add]
  have he := sum_double_periodic_shift (fun z => f (physicalHmsosReroot z H))
    (n : ℕ) (fun z => congrArg f (physicalHmsosReroot_periods H z).1)
    (fun z => congrArg f (physicalHmsosReroot_periods H z).2) (-w.1) (-w.2)
  convert (show (∑ i : Fin (n : ℕ), ∑ j : Fin (n : ℕ),
    f (physicalHmsosReroot ((i : ℤ)+w.1,(j : ℤ)+w.2) H)) = _ from by
      simpa only [← Fin.sum_univ_eq_sum_range,sub_neg_eq_add] using he) using 1

/-- The root average is invariant under any common spatial translation of
an unrooted height; this includes both strip-counting actions and lift changes
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosRootAverage_translate {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ) :
    physicalHmsosRootAverage f (physicalHmsosRootOfHeight
      ⟨physicalHmsosTranslate v H.1,physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩) =
    physicalHmsosRootAverage f (physicalHmsosRootOfHeight H) := by
  have he : physicalHmsosRootOfHeight
      ⟨physicalHmsosTranslate v H.1,physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩ =
      physicalHmsosReroot (-v.1,-v.2.1) (physicalHmsosRootOfHeight H) := by
    apply Subtype.ext
    funext x
    simp [physicalHmsosRootOfHeight,physicalHmsosReroot_apply,physicalHmsosTranslate,
      sub_eq_add_neg]
    congr 1
  rw [he,physicalHmsosRootAverage_reroot]

end
end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosRootAverage
public import TiltedIsing.Impl.Transfer.PhysicalSosStripRatio

/-! # Translation invariance of the physical root average

The average descends to both translation quotients. -/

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


/-- Vertical rooting of an unrooted physical height. -/
def physicalSosRootOfHeight {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalSosHeightClass n Θ₁ Θ₂) : PhysicalSosRoot n Θ₁ Θ₂ :=
  ⟨(physicalSosHeightAction (0,0,-H.1 0) H).1, by
    change H.1 (0,0) + -H.1 (0,0) = 0
    omega,
    (physicalSosHeightAction (0,0,-H.1 0) H).2⟩

/-- Winding periods cancel under physical rerooting. -/
theorem physicalSosReroot_periods {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalSosRoot n Θ₁ Θ₂) (z : ℤ × ℤ) :
    physicalSosReroot (z.1 + (n : ℕ),z.2) H = physicalSosReroot z H ∧
    physicalSosReroot (z.1,z.2 + (n : ℕ)) H = physicalSosReroot z H := by
  constructor
  all_goals
    apply Subtype.ext
    funext x
    simp only [physicalSosReroot_apply,Prod.fst_add,Prod.snd_add]
  · have h₁ := (H.2.2 (x+z)).1
    have h₂ := (H.2.2 z).1
    dsimp at h₁ h₂
    change H.1 (x.1 + (z.1 + (n : ℕ)),x.2+z.2) - H.1 (z.1+(n : ℕ),z.2) = _
    rw [show x.1 + (z.1 + (n : ℕ)) = x.1+z.1+(n : ℕ) by ring,h₁,h₂]
    ring
  · have h₁ := (H.2.2 (x+z)).2
    have h₂ := (H.2.2 z).2
    dsimp at h₁ h₂
    change H.1 (x.1+z.1,x.2 + (z.2 + (n : ℕ))) - H.1 (z.1,z.2+(n : ℕ)) = _
    rw [show x.2 + (z.2 + (n : ℕ)) = x.2+z.2+(n : ℕ) by ring,h₁,h₂]
    ring

/-- Every physical base translation permutes the uniform root average. -/
theorem physicalSosRootAverage_reroot {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ) (H : PhysicalSosRoot n Θ₁ Θ₂)
    (w : ℤ × ℤ) :
    physicalSosRootAverage f (physicalSosReroot w H) =
      physicalSosRootAverage f H := by
  unfold physicalSosRootAverage
  congr 1
  simp only [Fintype.sum_prod_type,physicalSosReroot_add]
  have he := sum_double_periodic_shift (fun z => f (physicalSosReroot z H))
    (n : ℕ) (fun z => congrArg f (physicalSosReroot_periods H z).1)
    (fun z => congrArg f (physicalSosReroot_periods H z).2) (-w.1) (-w.2)
  convert (show (∑ i : Fin (n : ℕ), ∑ j : Fin (n : ℕ),
    f (physicalSosReroot ((i : ℤ)+w.1,(j : ℤ)+w.2) H)) = _ from by
      simpa only [← Fin.sum_univ_eq_sum_range,sub_neg_eq_add] using he) using 1

/-- The root average is invariant under any common spatial translation of
an unrooted height; this includes both strip-counting actions and lift changes. -/
theorem physicalSosRootAverage_translate {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ)
    (H : PhysicalSosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ) :
    physicalSosRootAverage f (physicalSosRootOfHeight
      ⟨physicalHmsosTranslate v H.1,physicalSosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩) =
    physicalSosRootAverage f (physicalSosRootOfHeight H) := by
  have he : physicalSosRootOfHeight
      ⟨physicalHmsosTranslate v H.1,physicalSosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩ =
      physicalSosReroot (-v.1,-v.2.1) (physicalSosRootOfHeight H) := by
    apply Subtype.ext
    funext x
    simp [physicalSosRootOfHeight,physicalSosHeightAction,physicalSosReroot_apply,physicalHmsosTranslate,
      sub_eq_add_neg]
  rw [he,physicalSosRootAverage_reroot]

/-- A bounded root average is bounded on the whole physical carrier. -/
theorem physicalSosRootAverage_bounded {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    ∃ B : ℝ, ∀ H, ‖physicalSosRootAverage f H‖ ≤ B := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨((n : ℕ) : ℝ)⁻¹ ^ 2 * ((n : ℕ) : ℝ)^2 * B,?_⟩
  intro H
  unfold physicalSosRootAverage
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    ‖∑ z : Fin (n : ℕ) × Fin (n : ℕ), f (physicalSosReroot
        (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)‖ ≤
        ∑ z : Fin (n : ℕ) × Fin (n : ℕ), ‖f (physicalSosReroot
          (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)‖ := norm_sum_le _ _
    _ ≤ ∑ _z : Fin (n : ℕ) × Fin (n : ℕ), B := Finset.sum_le_sum (fun z _ => hB _)
    _ = ((n : ℕ) : ℝ)^2 * B := by simp [pow_two,Nat.cast_mul]

end
end TiltedIsing.Impl.Transfer

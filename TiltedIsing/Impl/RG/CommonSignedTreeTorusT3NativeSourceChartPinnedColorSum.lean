-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedColor

/-! # Complete selection and colour sum retaining the sourced area gain -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The point cost for the nonroot sourced children survives the sum over
all retained selections and balanced colour sectors at the fixed
incoming degree vector. -/
theorem sourcedBBFColorChartSum_counted_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (tw : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htw : ∀ w z, ‖tw w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hlam : 0 ≤ lam) (hP : 0 ≤ P)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r : ℕ}
    (dg : Fin (r + 1) → ℕ) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (root : Fin (r + 1)) (hroot : (c root).IsSourced)
    {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (c i).src) :
    let pins := (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root}).filter
      (fun i => (c i.val).IsSourced)
    let lineCost := (s ^ 2 * P) ^ pins.card * lam ^ (r - pins.card)
    let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
    let A := 1 / Real.sqrt (2 * ‖ζ‖)
    let T := Real.sqrt cΓ / ρ
    let selected := fun (e : {e // e ∈ E})
      (S : JetKernelOneStepSelections (fun i => dg i + 2) e.val)
      (b : JetKernelOneStepColorFiber dg e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) dg e.val S b).sourcedChart
        Γ tw eOut κ ρ s cΓ hρ hs ζ g c
    ‖sourcedBBFColorChartSum Γ tw eOut κ ρ s cΓ hρ hs ζ g dg c‖ ≤
      ∑ e, ∑ S, ∑ b, ‖selected e S b‖ ∧
    (∑ e, ∑ S, ∑ b, ‖selected e S b‖) ≤
      jetKernelOneStepCountedBranching (fun i => dg i + 2) A T 1 *
        (lineCost * ∏ i, (c i).degreeMass (dg i)) := by
  intro pins lineCost E A T selected
  have hpartition (e : {e // e ∈ E}) (S : JetKernelOneStepSelections (fun i => dg i + 2) e.val) :
      (∑ b : JetKernelOneStepColorFiber dg e.val S,
        ∏ i, (c i).colorMass (dg i) (b.val i)) ≤ ∏ i, (c i).degreeMass (dg i) := by
    let F (b : (i : Fin (r + 1)) → Fin (dg i + 2) → Bool) := ∏ i, (c i).colorMass (dg i) (b i)
    calc
      _ ≤ ∑ b, F b := by
        change (∑ b : JetKernelOneStepColorFiber dg e.val S, F b.val) ≤ ∑ b, F b
        apply Finset.sum_le_sum_of_injOn (fun b : JetKernelOneStepColorFiber dg e.val S => b.val)
          (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => le_rfl)
        intro b _ _
        exact Finset.prod_nonneg (fun i _ => (c i).colorMass_nonneg (dg i) (b i))
      _ ≤ _ := SourcedBBFChild.colorMass_product_le dg c Finset.univ
  let scale (i : Fin (r + 1)) := if i = root then lineCost else 1
  have hcost : 0 ≤ lineCost := by dsimp only [lineCost]; positivity
  have hscale i : 0 ≤ scale i := by
    by_cases h : i = root
    · simpa only [scale, ite_eq_left h] using hcost
    · simp only [scale, ite_eq_right h, zero_le_one]
  have hProd (f : Fin (r + 1) → ℝ) : (∏ i, scale i * f i) = lineCost * ∏ i, f i := by
    rw [Finset.prod_mul_distrib]
    simp only [scale, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have h := sourcedBBFCanonicalChart_norm_le_of_bound (fun i => dg i + 2) E (fun _ h => h)
    (fun i => scale i * (c i).degreeMass (dg i))
    (fun i => mul_nonneg (hscale i) ((c i).degreeMass_nonneg (dg i)))
    A T 1 (by dsimp [A]; positivity) (by dsimp [T]; positivity) zero_le_one
    (fun e S => JetKernelOneStepColorFiber dg e.val S)
    (fun e S b i => scale i * (c i).colorMass (dg i) (b.val i))
    (fun e S => by
      simp only [hProd, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hpartition e S) hcost)
    selected (fun e S b => by
      rw [hProd, one_pow, mul_one]
      have hb := (jetKernelOneStepDatumOfFiber (by omega) dg e.val S b).sourcedChart_norm_le_of_point
        Γ tw htw g ht U V hg hU hV κ ρ s cΓ lam P hκ hρ hs hcΓ hlam hP hgl hPoint
        ζ hζ c root hroot eOut hOut
      refine hb.trans_eq ?_
      change (4 * lineCost / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => dg i + 2 - e.val i)) : ℝ) *
        (∏ i, A ^ e.val i * T ^ (dg i + 2 - e.val i)) *
        (∏ i, (c i).colorMass (dg i) (b.val i)) = _
      ring)
  constructor
  · simpa only [selected, sourcedBBFColorChartSum] using h.1
  · simpa only [hProd] using h.2

end TiltedIsing.Impl.RG

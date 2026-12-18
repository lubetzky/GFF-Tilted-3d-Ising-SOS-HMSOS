-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedMajorant

/-! # The sourced selected datum estimate with the retained area gain -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the signed selected datum with the residual determinant controlled
as a whole. The weighted norm keeps the area gain from the complete
sourced majorant and the original incoming factorials. -/
theorem sourcedJetBBF_datum_norm_le_of_mixedProfiles
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s lam P : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hlam : 0 ≤ lam) (hP : 0 ≤ P)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (hpoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → Q[Γ])
    {ι : Type*} [Fintype ι] (eOut : ι → Q[Γ]) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V : JetLeg × Q[Γ] → H) (hUV : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (heven : ∀ i, Even (a.words i).length)
    (factor : ℝ) (hf : 0 ≤ factor)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (pins : Finset {i : Fin (r + 1) // i ≠ root}) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0}
    let A (i : Fin (r + 1)) (y : Y i) (t : Q[Γ]) :=
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
    ∀ (bulk : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
      (∀ i, 0 ≤ N i) →
      (∀ i : {i : Fin (r + 1) // i ≠ root}, i ∉ pins → ∀ y t, A i.val y t ≤ bulk i.val y) →
      (∀ i : {i : Fin (r + 1) // i ≠ root}, i ∉ pins → (∑ y, bulk i.val y) ≤ N i.val) →
      (∀ i : pins, (∑ y, ∑ t, A i.val.val y t) ≤ N i.val.val) →
      (∑ y, ∑ t, A root y t) ≤ N root →
    let weight (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim eOut x)))
    sourcedOneStepDatumNorm a g K weight factor ≤
      (factor / ∏ i, ((a.words i).length.factorial : ℝ)) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, N i) * ((s ^ 2 * P) ^ pins.card * lam ^ (r - pins.card)))) := by
  intro Y A bulk N hN hdom hBulk hPins hRoot weight
  have hMass := sourcedJetBBF_completeMass_le_of_mixedProfiles Γ a g ht κ s lam P
    hκ hs hlam hP hline hpoint e eOut hOut K root pivot pins bulk N hN hdom hBulk hPins hRoot
  have hWeight (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) : 0 ≤ weight α x := by
    dsimp only [weight]
    positivity
  have hNorm := sourcedOneStep_datum_norm_le_complete a heven g U V 1 zero_le_one
    hUV hU hV K weight hWeight factor hf Summable.of_finite
  exact hNorm.2.trans (mul_le_mul_of_nonneg_left hMass
    (div_nonneg hf (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)))

end TiltedIsing.Impl.RG

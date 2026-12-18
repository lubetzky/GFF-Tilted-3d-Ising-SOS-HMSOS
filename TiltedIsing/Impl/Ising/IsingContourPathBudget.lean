-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingCylinderFillingBudget
public import TiltedIsing.Impl.Ising.ContourKernelGenericPathWeight
import Mathlib.Tactic

/-! # Numerical path budget on actual finite contour families

See the proof of Proposition 6.25 [`prop:ising-contour-kernel`]: instantiate the transfer operator using the actual
infinite matching-cylinder contours and their Boltzmann activities.
Only filling-root geometry remains conditional. The switching/TV clause
of the source step is separate from this numerical walk majorant.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open MatchingCylinder
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The source weighted contour activity `zβ(γ) exp((β/8)m(γ))`. -/
def contourPathActivity {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (β : ℝ) (γ : Contour L height) : ℝ :=
  activity β γ * Real.exp (β / 8 * (mass γ : ℝ))

/-- The transfer operator on any finite allowed contour family, retaining
its original activities (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourTransfer {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (β : ℝ) (s : Finset (Contour L height)) (γ δ : s) : ℝ :=
  if Incompatible γ.val δ.val then contourPathActivity β δ.val else 0

private theorem finiteRestrictedSum_le_tsum {ι : Type*} (s : Finset ι)
    (P : ι → Prop) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : Summable (fun x : {x // P x} => f x.val)) :
    (∑ x ∈ s with P x, f x) ≤ ∑' x : {x // P x}, f x.val := by
  rw [← Finset.sum_subtype_eq_sum_filter]
  exact hs.sum_le_tsum _ (fun x _ => hf x.val)

/-- The numerical weighted-path conclusion of the proof of Proposition 6.25 [`prop:ising-contour-kernel`] on every
finite contour family, with periods and sector-independent constants.
The remaining hypothesis is exactly the authorized filling-root geometry. -/
theorem isingContourPathBudget_of_fillingGeometry (K : ℕ)
    (hgeometry : ∀ (n Θ₁ Θ₂ : ℕ+)
      (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)),
      HasFillingRootGeometry (L := contourSectorLattice n Θ₁ Θ₂ M)
        (height := contourSectorHeight n Θ₁ Θ₂ M) K) :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (s : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
          let level := contourWindowPathLevel (contourTransfer β s)
            (fun γ : s => contourPathActivity β γ.val)
            (fun v (γ : s) => filling γ.val v = true) A
          Summable level ∧ (∑' j, level j) ≤
            C * (A.card : ℝ) * Real.exp (-c * β) / (1 - κβ) := by
  obtain ⟨b, hb, hbudget⟩ := ancestorBudget_allLattices
  refine ⟨max 1000 b, 12 * (2 * (K : ℝ) + 1) ^ 3, 1 / 2,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), by positivity, by norm_num, ?_⟩
  intro β hβ
  have hβ1 : 1000 ≤ β := (le_max_left _ _).trans hβ
  have hβb : b ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨κ, hκ, hκ', ha⟩ := hbudget β hβb
  refine ⟨κ, hκ, hκ', ?_⟩
  intro n Θ₁ Θ₂ M s A
  let L := contourSectorLattice n Θ₁ Θ₂ M
  let height := contourSectorHeight n Θ₁ Θ₂ M
  let w := fun γ : s => contourPathActivity β γ.val
  let m := fun γ : s => (mass γ.val : ℝ)
  let hits := fun v (γ : s) => filling γ.val v = true
  let η : ℝ := (6 * (2 * (K : ℝ) + 1) ^ 3) * Real.exp (-β / 2)
  have hw (γ : s) : 0 ≤ w γ := by dsimp [w, contourPathActivity, activity]; positivity
  have hm (γ : s) : 1 ≤ m γ := by
    change (1 : ℝ) ≤ (mass γ.val : ℝ)
    exact_mod_cast mass_pos γ.val
  have hT (γ δ : s) : 0 ≤ contourTransfer β s γ δ := by
    unfold contourTransfer
    split_ifs
    · exact hw δ
    · rfl
  have hancestor (γ : s) :
      (∑ δ : s, contourTransfer β s γ δ * m δ) ≤ κ * m γ := by
    have h := ha L height γ.val
    have hle := finiteRestrictedSum_le_tsum s (Incompatible γ.val)
      (fun δ => contourPathActivity β δ * (mass δ : ℝ))
      (fun δ => by dsimp [contourPathActivity, activity]; positivity) h.1
    have heq : (∑ δ : s, contourTransfer β s γ δ * m δ) =
        ∑ δ ∈ s with Incompatible γ.val δ, contourPathActivity β δ * (mass δ : ℝ) := by
      symm
      rw [Finset.sum_filter, Finset.sum_subtype (p := fun δ => δ ∈ s) s (by simp)]
      apply Finset.sum_congr rfl
      intro δ hδ
      dsimp [contourTransfer, m]
      split_ifs <;> ring
    exact heq ▸ hle.trans h.2
  have hfilling (v : CubeClass L) (_hv : v ∈ A) :
      (∑ γ : s, if hits v γ then w γ * m γ else 0) ≤ η := by
    have hf := fillingBudget_of_fillingRootGeometry K (hgeometry n Θ₁ Θ₂ M) v β hβ1
    have hle := finiteRestrictedSum_le_tsum s (fun γ => filling γ v = true)
      (fun γ => contourPathActivity β γ * (mass γ : ℝ))
      (fun γ => by dsimp [contourPathActivity, activity]; positivity) hf.1
    have heq : (∑ γ : s, if hits v γ then w γ * m γ else 0) =
        ∑ γ ∈ s with filling γ v = true, contourPathActivity β γ * (mass γ : ℝ) := by
      symm
      rw [Finset.sum_filter, Finset.sum_subtype (p := fun δ => δ ∈ s) s (by simp)]
    rw [heq]
    convert hle.trans hf.2 using 1
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ hγ
    by_cases h : filling γ v = true <;> simp [h]
  have hh := contourCarrierPathWeightBound_of_budgets (contourTransfer β s) w m hits A κ η
    hT hw hm hκ (by linarith) (by dsimp [η]; positivity) hancestor (by
      intro v hv
      convert hfilling v hv using 1
      apply Finset.sum_congr rfl
      intro γ hγ
      by_cases h : hits v γ <;> simp [h])
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  congr 1
  dsimp [η]
  rw [show -(1 / 2 : ℝ) * β = -β / 2 by ring]
  ring

end
end TiltedIsing.Impl.Ising
end

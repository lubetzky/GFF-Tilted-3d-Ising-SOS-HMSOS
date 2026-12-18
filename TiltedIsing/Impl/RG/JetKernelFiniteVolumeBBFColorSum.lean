-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFColorChart
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFCanonicalResponse
import Mathlib.Tactic

/-! # The complete degree-uniform count on the weighted quotient chart -/

@[expose] public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At a complete degree vector, the sign-preserving row sum ranges over
every retained subset and every balanced input color sector. The vacuum
is accounted for by the separate empty-word term. -/
noncomputable def finiteVolumeBBFColorChartSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) {r : ℕ}
    (d : Fin (r + 1) → ℕ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    FiniteVolumeJetChart Γ :=
  finiteVolumeBBFCanonicalChart Γ (fun i :
    Σ (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
      JetKernelOneStepColorFiber d e.val S =>
    (jetKernelOneStepDatumOfFiber (by omega) d i.1.val i.2.1 i.2.2).quotientChart
      Γ twist κ ρ s cΓ hρ hs ζ g u)

set_option backward.isDefEq.respectTransparency false in
/-- The sum of the actual signed selected-row norms pays the existing
counted branching constant. In particular the quotient construction
adds no factor from the number of tori sites or color assignments. -/
theorem finiteVolumeBBFColorChartSum_counted
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htwist : ∀ w z, ‖twist w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hlam : 0 ≤ lam)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r : ℕ}
    (d : Fin (r + 1) → ℕ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    let E := Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt cΓ / ρ
    let selected := fun (e : {e // e ∈ E}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (b : JetKernelOneStepColorFiber d e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).quotientChart
        Γ twist κ ρ s cΓ hρ hs ζ g u
    ‖finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g d u‖ ≤
      ∑ e, ∑ S, ∑ b, ‖selected e S b‖ ∧
    (∑ e, ∑ S, ∑ b, ‖selected e S b‖) ≤
      jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam *
        ∏ i, finiteVolumeJetChartDegreeMass Γ (u i) (d i) := by
  intro E a τ selected
  let mass i := finiteVolumeJetChartDegreeMass Γ (u i) (d i)
  let sector (e : {e // e ∈ E}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (b : JetKernelOneStepColorFiber d e.val S) i :=
    finiteVolumeJetChartColorMass Γ (u i) (d i) (b.val i)
  have hpartition (e : {e // e ∈ E}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ b, ∏ i, sector e S b i) ≤ ∏ i, mass i := by
    let F (b : (i : Fin (r + 1)) → Fin (d i + 2) → Bool) :=
      ∏ i, finiteVolumeJetChartColorMass Γ (u i) (d i) (b i)
    calc
      _ ≤ ∑ b, F b := by
        change (∑ b : JetKernelOneStepColorFiber d e.val S, F b.val) ≤ ∑ b, F b
        apply Finset.sum_le_sum_of_injOn (fun b : JetKernelOneStepColorFiber d e.val S => b.val)
          (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => le_rfl)
        intro b _ _
        apply Finset.prod_nonneg
        intro i _
        unfold finiteVolumeJetChartColorMass
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          by split_ifs <;> positivity))
      _ ≤ _ := finiteVolumeJetChartColorMass_product_le Γ d u Finset.univ
  let D (e : {e // e ∈ E}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (b : JetKernelOneStepColorFiber d e.val S) :=
    (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).quotientNormData
      Γ twist htwist g ht U V hg hU hV κ s lam hκ hs hgl u
  exact finiteVolumeBBFCanonicalChart_norm_le_of_datum Γ (fun i => d i + 2) E
    (fun _ h => h) mass (fun i => finiteVolumeJetChartDegreeMass_nonneg Γ (u i) (d i))
    a τ lam (by dsimp [a]; positivity) (by dsimp [τ]; positivity) hlam
    (fun e S => JetKernelOneStepColorFiber d e.val S) sector hpartition D selected
    (fun e S b => (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).quotientChart_norm_le
      Γ twist htwist g ht U V hg hU hV κ ρ s cΓ lam hκ hρ hs hcΓ hgl ζ hζ u)

end TiltedIsing.Impl.RG

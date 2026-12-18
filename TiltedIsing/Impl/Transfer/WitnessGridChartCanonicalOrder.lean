-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartPhysicalDatum
import Mathlib.Tactic

/-! # Normal sums of projected selected shell rows -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At one perturbative order, the signed sum of the selected planar
charts projects to the periodization of the canonical planar sum.
The quotient comparison supplies convergence of the grouped ordered
degree sums. The planar norm controls the individual canonical datums. -/
theorem witnessGridChartAlternating_canonicalOrder_of_summable
    (D : AdaptedInfraredCutoffData) (r : ℕ) (V : Fin (r + 1) → JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s c₁ cΓ cGram : ℝ) (hρ : 0 < ρ) (hc : 0 < cGram)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D g) κ s c₁ cΓ)
    (hV : ∀ i, (V i).FiniteAt κ ρ s) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    let B (d : JetKernelOneStepColorDatum (r + 1)) :=
      ((JetKernel.oneStepColorContraction (sourceRGShellPairing D g) (r + 1) d V).smul
        (((r + 1).factorial : ℂ)⁻¹)).normalize ζ
    let P (d : JetKernelOneStepColorDatum (r + 1)) :=
      finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ S.scale_pos ζ r d.pairs d.nonconstant
        (finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) (n := d.external)
          d.family ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩ (d.liftedInput V τ ρ s)
          (finiteVolumeBBFLiftedUnitPairing D τ g s cGram))
    let E := jetKernelOneStepCanonicalEquiv (Nat.succ_pos r)
    let R (f : Fin (r + 1) → ℕ) :=
      ∑ i : Σ (e : {e // e ∈ jetKernelOneStepRetainedBox f})
          (L : JetKernelOneStepSelections (fun i => f i + 2) e.val),
          JetKernelOneStepColorFiber f e.val L,
        P (E.symm ⟨f, i⟩)
    ∀ (hτ : ∀ w x, ‖τ w x‖ = 1) (hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1)
      (hB : (∑' d, (B d).normAt κ ρ (s / 2)) < ⊤),
    Summable R →
    witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ (half_pos S.scale_pos) (∑' f, R f) =
      (JetKernel.tsum B).periodizedChart Γ phase hphase κ ρ (s / 2) S.kappa_nonneg hρ
        (half_pos S.scale_pos) ((JetKernel.tsum_normAt_le B κ ρ (s / 2)).trans_lt hB) := by
  classical
  intro τ χ phase B P E R hτ hphase hB hR
  have hs := half_pos S.scale_pos
  let A := witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ hs
  let F d := (B d).periodizedChart Γ phase hphase κ ρ (s / 2) S.kappa_nonneg hρ hs
    ((ENNReal.le_tsum d).trans_lt hB)
  have hF := JetKernel.periodizedChart_tsum B Γ phase hphase κ ρ (s / 2)
    S.kappa_nonneg hρ hs hB
  have hdatum (d : JetKernelOneStepColorDatum (r + 1)) : A (P d) = F d := by
    obtain ⟨h, heq⟩ := witnessGridChartAlternating_selectedDatum
      D d V Γ θ g κ ρ s c₁ cΓ cGram hρ hc ζ hζ S hV hτ hphase
    exact heq
  have hnormal : Summable (F ∘ E.symm) := hF.1.comp_injective E.symm.injective
  change A (∑' f, R f) = _
  rw [A.map_tsum hR, hF.2]
  change (∑' f, A (R f)) = ∑' d, F d
  rw [← E.symm.tsum_eq F]
  change _ = ∑' z : Σ f : Fin (r + 1) → ℕ, Σ e : {e // e ∈ jetKernelOneStepRetainedBox f},
    Σ L : JetKernelOneStepSelections (fun i => f i + 2) e.val, JetKernelOneStepColorFiber f e.val L,
      (F ∘ E.symm) z
  rw [hnormal.tsum_sigma]
  apply tsum_congr
  intro f
  unfold R
  rw [map_sum, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => hdatum (E.symm ⟨f, i⟩)

end TiltedIsing.Impl.Transfer

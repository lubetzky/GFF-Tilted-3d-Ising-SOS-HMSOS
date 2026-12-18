-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartCanonicalOrder
import Mathlib.Tactic

/-! # The projected full-degree shell series -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Project the signed ordered shell series after summing both the
input-degree vectors and the perturbative orders. The two summability
premises are the ordinary winding comparison's ordered-series bounds
and the planar positive canonical norm sum, respectively. -/
theorem witnessGridChartAlternating_canonicalSeries_of_summable
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s c₁ cΓ cGram : ℝ) (hρ : 0 < ρ) (hc : 0 < cGram)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D g) κ s c₁ cΓ)
    (hV : V.FiniteAt κ ρ s) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    let B (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) :=
      ((JetKernel.oneStepColorContraction (sourceRGShellPairing D g) (r + 1) d
        (fun _ => V)).smul (((r + 1).factorial : ℂ)⁻¹)).normalize ζ
    let R (r : ℕ) (f : Fin (r + 1) → ℕ) :=
      ∑ i : Σ (e : {e // e ∈ jetKernelOneStepRetainedBox f})
          (L : JetKernelOneStepSelections (fun i => f i + 2) e.val),
          JetKernelOneStepColorFiber f e.val L,
        let d := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f i.1.val i.2.1 i.2.2
        finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ S.scale_pos ζ r d.pairs d.nonconstant
          (finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) (n := d.external)
            d.family ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩
            (d.liftedInput (fun _ => V) τ ρ s) (finiteVolumeBBFLiftedUnitPairing D τ g s cGram))
    ∀ (hτ : ∀ w x, ‖τ w x‖ = 1) (hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1)
      (hB : (∑' r, ∑' d, (B r d).normAt κ ρ (s / 2)) < ⊤),
    (∀ r, Summable (R r)) → Summable (fun r => ∑' f, R r f) →
    let K (r : ℕ) := JetKernel.tsum (B r)
    ∃ hK : (JetKernel.tsum K).FiniteAt κ ρ (s / 2),
      witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ (half_pos S.scale_pos)
        (∑' r, ∑' f, R r f) =
        (JetKernel.tsum K).periodizedChart Γ phase hphase κ ρ (s / 2)
          S.kappa_nonneg hρ (half_pos S.scale_pos) hK := by
  classical
  intro τ χ phase B R hτ hphase hB hR hsum K
  have hC : (∑' r, (K r).normAt κ ρ (s / 2)) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun r => JetKernel.tsum_normAt_le (B r) κ ρ (s / 2))).trans_lt hB
  let hs := half_pos S.scale_pos
  let A := witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ hs
  have hF := JetKernel.periodizedChart_tsum K Γ phase hphase κ ρ (s / 2) S.kappa_nonneg hρ hs hC
  refine ⟨(JetKernel.tsum_normAt_le K κ ρ (s / 2)).trans_lt hC, ?_⟩
  change A (∑' r, ∑' f, R r f) = _
  rw [A.map_tsum hsum, hF.2]
  apply tsum_congr
  intro r
  have hr : (∑' d, (B r d).normAt κ ρ (s / 2)) < ⊤ := (ENNReal.le_tsum r).trans_lt hB
  exact witnessGridChartAlternating_canonicalOrder_of_summable D r (fun _ => V) Γ θ g
    κ ρ s c₁ cΓ cGram hρ hc ζ hζ S (fun _ => hV) hτ hphase hr (hR r)

end TiltedIsing.Impl.Transfer

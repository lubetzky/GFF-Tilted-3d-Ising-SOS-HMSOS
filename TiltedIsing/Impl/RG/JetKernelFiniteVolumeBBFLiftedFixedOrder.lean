-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartTransport
import Mathlib.Tactic

/-! # Fixed-order localized chart comparison on the shifted grid -/

public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The anchored periodization of the selected lattice contraction,
written in the quotient's periodic gauge. -/
@[expose] noncomputable def finiteVolumeBBFPeriodizedSelected
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (pin : Fin n)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) : ℂ :=
  ∑' y : {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i},
    jetKernelOneStepNormalizedContraction a G K α y.val

/-- Signed sum of pinned residual-determinant differences, with the
same factorial as the selected quotient contraction. -/
@[expose] noncomputable def finiteVolumeBBFWindingSelected
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (pin : Fin n)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) : ℂ :=
  jetKernelOneStepDatumNormalization a * ∑ z : Fin (q + q) → JetLeg × Q[Γ],
    ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin,
      finiteVolumeBBFLiftedWordDefect a K G J
        (fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))) v.val.val

set_option backward.isDefEq.respectTransparency false in
/-- At one fixed branching order and input-degree assignment, the
actual shifted-grid chart minus the selected periodized bulk chart is
the signed sum of the winding rows. Both charts use the same bulk jets. -/
theorem sourceRGShellBounds_quotient_chart_sub_periodized_eq_winding
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (V : Fin (r + 1) → JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < infraredScale D.shell k)
    (hV : ∀ i, (V i).FiniteAt κ ρ (infraredScale D.shell k))
    (ζ : ℂ) (d : Fin (r + 1) → ℕ) (correction : FiniteVolumeJetChart Γ) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (n : ℕ) (β : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
      (χ (β j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ n β j γ, ‖phase n β j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let I := Σ (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
      JetKernelOneStepColorFiber d e.val S
    let dat (i : I) := jetKernelOneStepDatumOfFiber (by omega) d i.1.val i.2.1 i.2.2
    let pin (i : I) : Fin (dat i).external := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le (dat i).nonconstant)⟩
    let encode (i : I) := finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ
      r (dat i).pairs (dat i).nonconstant
    let bulk (i : I) := finiteVolumeBBFPeriodizedSelected Γ (q := (dat i).pairs) (dat i).family
      (pin i) ((dat i).liftedInput V τ ρ s) G
    let wind (i : I) := finiteVolumeBBFWindingSelected Γ (q := (dat i).pairs) (dat i).family
      (pin i) ((dat i).liftedInput V τ ρ s) G J
    (finiteVolumeBBFColorChartSum Γ τ κ ρ s cGram hρ hs ζ J d u - correction) -
      ((∑ i, encode i (bulk i)) - correction) = ∑ i, encode i (wind i) := by
  intro s τ χ phase hphase u G J I dat pin encode bulk wind
  have hrow (i : I) (α : Fin (dat i).external → JetLeg)
      (x : Fin (dat i).external → Q[Γ]) (hx : x (pin i) = 0) :
      jetKernelOneStepNormalizedContraction (q := (dat i).pairs) (dat i).family J
        ((dat i).quotientInput Γ τ κ s u) α x - bulk i α x = wind i α x :=
    (dat i).quotientContraction_sub_periodized_eq_liftSum V Γ θ hθ D k κ ρ c₁ cΓ cGram
      g hm hg hcost hκ hρ hs hV α x (pin i) hx hphase
  exact finiteVolumeBBFColorChartSum_localized_sub_eq_winding Γ τ κ ρ s cGram hρ hs ζ
    J d u bulk wind correction hrow

end TiltedIsing.Impl.RG

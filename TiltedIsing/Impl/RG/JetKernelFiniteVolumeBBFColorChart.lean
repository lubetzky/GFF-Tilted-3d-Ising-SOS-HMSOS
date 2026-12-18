-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFRescaledOutput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
import Mathlib.Tactic

/-! # The signed quotient chart formed by the complete field-selection sum -/

@[expose] public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The half-scale selected chart at one input-degree, retention and
color pattern. Its coefficient is the signed unit Gram contraction
with the physical field normalization restored. -/
noncomputable def JetKernelOneStepColorDatum.quotientChart
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ) : FiniteVolumeJetChart Γ :=
  finiteVolumeBBFRescaledDatumChart Γ twist κ ρ s cΓ hρ hs ζ d.nonconstant
    d.family g (d.quotientInput Γ twist κ s u)

set_option backward.isDefEq.respectTransparency false in
/-- With the same primitive Gram and spatial data, the selected
half-scale chart is bounded by the very same signed mass as in the
bulk count. The estimate holds for arbitrary incoming chart slots. -/
theorem JetKernelOneStepColorDatum.quotientChart_norm_le
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htwist : ∀ w z, ‖twist w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (ζ : ℂ) (hζ : ζ ≠ 0) (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    ‖d.quotientChart Γ twist κ ρ s cΓ hρ hs ζ g u‖ ≤
      (d.quotientNormData Γ twist htwist g ht U V hg hU hV κ s lam hκ hs hgl u).norm
        (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ) := by
  have hbound := finiteVolumeBBFRescaledDatumChart_norm_le Γ twist htwist κ ρ s cΓ
    hκ hρ hs hcΓ ζ hζ d.nonconstant d.external_even d.family g
      (d.quotientInput Γ twist κ s u)
  have hdegree : ∑ i, (d.degree i + 2 - d.retained i) = 2 * d.pairs := by
    have hret (i : Fin (r + 1)) : d.retained i ≤ d.degree i + 2 := by
      rw [← (d.selection i).property, ← Fintype.card_fin (n := d.degree i + 2)]
      exact Finset.card_le_univ _
    have hsum : (∑ i, (d.degree i + 2 - d.retained i)) + ∑ i, d.retained i =
        ∑ i, (d.degree i + 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hret i))
    rw [← d.external_eq, d.total_degree] at hsum
    omega
  have hfactor (a τ : ℝ) :
      (∏ i, a ^ d.retained i * τ ^ (d.degree i + 2 - d.retained i)) =
        a ^ d.external * τ ^ (2 * d.pairs) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← d.external_eq, hdegree]
  simpa only [JetKernelOneStepColorDatum.quotientChart, JetKernelOneStepNormData.norm,
    JetKernelOneStepColorDatum.quotientNormData, finiteVolumeJetBBFNormData, hfactor,
    mul_assoc, JetKernelOneStepColorDatum.external, JetKernelOneStepColorDatum.pairs] using hbound

end TiltedIsing.Impl.RG

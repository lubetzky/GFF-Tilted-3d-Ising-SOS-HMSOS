-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
import Mathlib.Tactic

/-! # Outgoing normalization in the complete sourced chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sourcedDatum_decode_rescale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r q l n : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) (hl : Even l) (h₂ : 2 ≤ l)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + l))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let out (z : ℂ) := sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs z h₂ a g K
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (out ζ) n α x =
      t ^ (n + 2) * sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (out 1) n α x := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
  intro out
  change sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedJetChartOfDegree Γ e 2 κ ρ (s / 2) hρ (by positivity) j
        (sourcedBBFRescaledOutput Γ ρ s cg ζ a g K)) n α x =
    t ^ (n + 2) * sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedJetChartOfDegree Γ e 2 κ ρ (s / 2) hρ (by positivity) j
        (sourcedBBFRescaledOutput Γ ρ s cg 1 a g K)) n α x
  simp only [sourcedJetChartOfDegree_decode]
  by_cases h : j = n
  · subst j
    have hpow : t ^ (n + 2) = ζ⁻¹ ^ ((n + 2) / 2) := by
      rw [← ht, ← pow_mul, show 2 * ((n + 2) / 2) = n + 2 by
        obtain ⟨k, hk⟩ := hl
        omega]
    simp only [sourcedJetRowsOfDegree, dite_true, hpow, sourcedBBFRescaledOutput,
      inv_one, one_pow, mul_one]
    ring
  · simp only [sourcedJetRowsOfDegree, dite_eq_right h, Pi.zero_apply, mul_zero]

/-- The receiving field factor can be moved from each generator into
the chart coefficients before summing over degrees and colours. -/
theorem sourcedBBFGridOrderChart_polynomial_rescale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m cap d f : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ]) (κ ρ s cg : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (ψ : JetLeg → Q[Γ] → GeneratorSpace d) :
    sourcedJetChartPolynomial Γ e κ ρ (s / 2) f ψ
      (sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g c) =
    sourcedJetChartPolynomial Γ e κ ρ (s / 2) f (fun l x => t • ψ l x)
      (sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs 1 g c) := by
  simp only [sourcedBBFGridOrderChart, sourcedBBFColorChartSum, map_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  let D := jetKernelOneStepDatumOfFiber (by omega) (fun j => (b j).val) i.1.val i.2.1 i.2.2
  change sourcedJetChartPolynomial Γ e κ ρ (s / 2) f ψ (D.sourcedChart Γ τ e κ ρ s cg hρ hs ζ g c) =
    sourcedJetChartPolynomial Γ e κ ρ (s / 2) f (fun l x => t • ψ l x)
      (D.sourcedChart Γ τ e κ ρ s cg hρ hs 1 g c)
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun x _ => ?_
  have h : sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (D.sourcedChart Γ τ e κ ρ s cg hρ hs ζ g c)
      n.val α x = t ^ (n.val + 2) * sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
        (D.sourcedChart Γ τ e κ ρ s cg hρ hs 1 g c) n.val α x :=
    sourcedDatum_decode_rescale Γ e κ ρ s cg hρ hs ζ t ht D.external_even
      D.nonconstant D.family g _ α x
  simp only [h, mul_div_assoc, AlternatingMap.map_smul_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_smul]
  congr 1
  ring

namespace Packet3

/-- The generator scale preparing the next physical shell squares to the
inverse field ratio used in its incoming chart. -/
theorem physicalT3HybridFieldScale_succ_sq
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (j : ℕ) :
    physicalT3HybridFieldScale A u (j + 1) ^ 2 = (1 + KernelChart.z (u (j + 1)).1)⁻¹ := by
  let z : ℂ := 1 + KernelChart.z (u (j + 1)).1
  change (z ^ (-(1 / 2 : ℂ))) ^ (2 : ℕ) = z⁻¹
  rw [← Complex.cpow_mul_nat, show (-(1 / 2 : ℂ)) * (2 : ℕ) = -1 by norm_num,
    Complex.cpow_neg_one]

end Packet3

end TiltedIsing.Impl.RG

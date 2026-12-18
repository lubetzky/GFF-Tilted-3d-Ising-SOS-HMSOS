-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
public import TiltedIsing.Impl.RG.JetKernelFlow
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-!
# Class descent of an integration series from its contracted data

The signed series, branching factorials, and single copy of the carry
are those of the actual integration. Once each datum has its Wick-slice
identity, the normal sums define the same integration on low classes.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The field-normalization factor is constant on each degree and
therefore respects the full low forms. -/
theorem JetKernel.LowEquivalent.normalize_form
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.LowEquivalent R L) (ζ : ℂ) :
    (K.normalize ζ).LowEquivalent R (L.normalize ζ) := by
  intro n φ hφ
  have hn (T : JetKernel p) :
      (T.normalize ζ).lowForm n φ = ζ⁻¹ ^ ((n + 2) / 2) * T.lowForm n φ := by
    simp only [JetKernel.normalize, JetKernel.lowForm, mul_assoc, tsum_mul_left,
      ← Finset.mul_sum]
    ring
  rw [hn K, hn L, h n φ hφ]

/-- If the individual signed data respect equivalence, the actual
normally summed integration respects it as well. The convergence
inputs are the two sums of extended norms, with the branching
factorial applied before the norm. -/
theorem JetKernelIntegration.integration_lowEquivalent_of_contractions
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {κ ρ s R R' : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hR : R' ≤ R)
    {K L : JetKernel p} (hKL : K.LowEquivalent R L)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hself : ∀ d, (G.self h d K).LowEquivalent R' (G.self h d L))
    (hbranch : ∀ r d,
      (G.branching h (r + 2) d (fun _ => K)).LowEquivalent R'
        (G.branching h (r + 2) d (fun _ => L)))
    (hsumSelf : ∀ V ∈ ({K, L} : Finset (JetKernel p)),
      (∑' d, (G.self h d V).normAt κ ρ s) < ⊤)
    (hsumBranch : ∀ V ∈ ({K, L} : Finset (JetKernel p)),
      (∑' r : ℕ, ∑' d : G.branchingDatum h (r + 2),
        ((G.branching h (r + 2) d (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
          ).normAt κ ρ s) < ⊤) :
    (G.integration h K).LowEquivalent R' (G.integration h L) := by
  let B (V : JetKernel p) (r : ℕ) (d : G.branchingDatum h (r + 2)) :=
    (G.branching h (r + 2) d (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
  have hsf (V : JetKernel p) (hV : V ∈ ({K, L} : Finset (JetKernel p))) :
      (G.selfPart h V).FiniteAt κ ρ s :=
    (JetKernel.tsum_normAt_le _ κ ρ s).trans_lt (hsumSelf V hV)
  have hbf (V : JetKernel p) (hV : V ∈ ({K, L} : Finset (JetKernel p))) :
      (∑' r : ℕ, (JetKernel.tsum (B V r)).normAt κ ρ s) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun _ => JetKernel.tsum_normAt_le _ κ ρ s)).trans_lt
      (hsumBranch V hV)
  have hbf' (V : JetKernel p) (hV : V ∈ ({K, L} : Finset (JetKernel p))) :
      (G.branchingPart h V).FiniteAt κ ρ s :=
    (JetKernel.tsum_normAt_le _ κ ρ s).trans_lt (hbf V hV)
  have hmemK : K ∈ ({K, L} : Finset (JetKernel p)) := by simp
  have hmemL : L ∈ ({K, L} : Finset (JetKernel p)) := by simp
  have hsc : (G.selfPart h K).LowEquivalent R' (G.selfPart h L) :=
    JetKernel.LowEquivalent.tsum_of_norms hκ hρ hs
      (hsumSelf K hmemK) (hsumSelf L hmemL) hself
  have hbc : (G.branchingPart h K).LowEquivalent R' (G.branchingPart h L) := by
    apply JetKernel.LowEquivalent.tsum_of_norms hκ hρ hs (hbf K hmemK) (hbf L hmemL)
    intro r
    apply JetKernel.LowEquivalent.tsum_of_norms hκ hρ hs
    · exact (ENNReal.le_tsum r).trans_lt (hsumBranch K hmemK)
    · exact (ENNReal.le_tsum r).trans_lt (hsumBranch L hmemL)
    · intro d
      exact (hbranch r d).smul _
  have hlc := (hKL.mono hR).add_of_finiteAt hsc hK hL
    (hsf K hmemK) (hsf L hmemL) hκ hρ hs
  exact hlc.add_of_finiteAt hbc (hK.add (hsf K hmemK) hs.le)
    (hL.add (hsf L hmemL) hs.le) (hbf' K hmemK) (hbf' L hmemL) hκ hρ hs

end TiltedIsing.Impl.RG

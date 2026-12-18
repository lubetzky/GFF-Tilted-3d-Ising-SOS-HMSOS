-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCanonicalColorMass
import Mathlib.Tactic

/-! # Ordinary child masses from the physical zero-source norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- An ordinary child in the localized source contraction has precisely
the mass of the ordinary jet-kernel degree, before its degree factorial
and field-radius weights. The pin may be any occurrence. In particular a
finite ordinary kernel norm gives summability of the complete child mass
used in the color partition (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGChildMassTerm_ordinary_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {V : JetKernel p} {κ ρ s : ℝ}
    (hV : V.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    (b : ℝ) (n : ℕ) (pin : Fin (n + 2)) :
    let F := sourceRGChildMassTerm False pin κ s b V.value
    Summable F ∧ (∑' z, F z) =
      (s ^ 2)⁻¹ * (n + 2).factorial * (V.degreeNorm κ s n).toReal := by
  intro F
  let Z := Fin (n + 2) → JetLeg × (ℤ × ℤ)
  let P : Set Z := {z | (z pin).2 = 0}
  let m (z : Z) :=
    ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z j).2)) *
      ‖(s : ℂ) ^ jetWordOrder (fun j => (z j).1) *
        V.value (n + 2) (fun j => (z j).1) (fun j => (z j).2)‖
  have hmask : V.maskedDegreeNorm κ s n (fun _ => True) = V.degreeNorm κ s n := by
    simp [JetKernel.maskedDegreeNorm, JetKernel.degreeNorm]
  have hM := hV.masked_joint_summable_and_eq hρ hs n pin 1 (fun _ => True)
  have hMp : Summable (fun z : P => m z.val) ∧
      (∑' z : P, m z.val) = (s ^ 2)⁻¹ * (n + 2).factorial *
        (V.degreeNorm κ s n).toReal := by
    simp only [ite_true, norm_one, one_mul, mul_one, JetKernel.rescaleJets, hmask] at hM
    exact hM
  have hF (z : Z) : F z = P.indicator m z := by
    by_cases h : (z pin).2 = 0
    · simp only [F, sourceRGChildMassTerm, ite_false, h, ite_true, m, P,
        Set.indicator_of_mem, Set.mem_ofPred_eq]
      ring
    · simp [F, sourceRGChildMassTerm, m, P, h]
  refine ⟨((summable_subtype_iff_indicator (s := P) (f := m)).mp hMp.1).congr
    (fun z => (hF z).symm), ?_⟩
  rw [tsum_congr hF, ← tsum_subtype P m]
  exact hMp.2

end TiltedIsing.Impl.RG

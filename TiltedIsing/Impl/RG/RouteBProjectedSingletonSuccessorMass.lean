-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalJointMass
import TiltedIsing.Impl.RG.RouteBProjectedOriginBilinearMass
import all TiltedIsing.Impl.RG.DensityInitialContractions

/-! # The three absolute masses for the prepared singleton successor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The singleton disc controls the outgoing fixed-jet root and position
sums, and also supplies the incoming-scale bilinear mass. -/
theorem Item5PrimitivePrefix.orderedSingleton_successorMass_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (c : Fin 3)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hs : s ≤ 1) (hρ : 0 < ρ) (hDegree : 50 * Real.sqrt cΓ ≤ ρ)
    (ζ : ℂ) (hζ : ζ ≠ 0) (hInv : ‖ζ⁻¹‖ ≤ 17 / 16)
    (K : JetKernel D.p) (hK : K.FiniteAt κ ρ s) (hOrd : X.sourcePrepared j [] = K.value)
    (hSmall : c₁ / cΓ * (K.normAt κ ρ s).toReal ≤ 1 / 2)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,c)] z.1 z.2.1 z.2.2‖) :
    let U := X.sourcePrepared j
    let g := X.paired j
    (∀ n (a : Fin n → JetLeg), Summable (fun q : (Fin n → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot g U [(0,c)] q.2 n a q.1‖)) ∧
    (∀ n (a : Fin n → JetLeg), Summable (fun x => ‖orderedField g U [(0,c)] n a x‖)) ∧
    sourceBilinearMass κ s (bilinear (0,c) (orderedField g U [(0,c)])) < ⊤ := by
  classical
  intro U g
  let l : SourceWord := [(0,c)]
  let V (w : SourceWord) : Raw := if w = l then U l else if w = [] then U [] else 0
  have hNil : V [] = U [] := by simp [V, l]
  have hOne : V l = U l := if_pos rfl
  have hV (w : SourceWord) (hw : 0 < w.length) : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖V w z.1 z.2.1 z.2.2‖) := by
    by_cases he : w = l
    · subst w
      simpa only [hOne] using hDisc
    · have hn : w ≠ [] := fun eq => by subst w; simp at hw
      simp only [V, if_neg he, if_neg hn, Pi.zero_apply, norm_zero, mul_zero, summable_zero]
  have hGram : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).mpr (by linarith)
  have hRootBound : Real.sqrt (‖ζ⁻¹‖ / 2) ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hInv]⟩
  have hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4/5 := by
    linarith only [hRootBound,hGram]
  have hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    linarith only [hRootBound,hGram]
  have hSmall' : (c₁ / cΓ) / 2 * (K.normAt κ ρ s).toReal < 1 := by
    linarith only [hSmall]
  have hRoot (n : ℕ) (a : Fin n → JetLeg) :
      Summable (fun q : (Fin n → Pt) × OrderedFieldRoot =>
        ‖orderedFieldRoot g U l q.2 n a q.1‖) := by
    have h := orderedFieldRoot_jointPositions_of_incomingDiscMass G hs hρ K hK V
      (hNil.trans hOrd) hV l (by simp [l]) ζ hζ hSmall' hBranch hSelf a
    refine h.congr ?_
    rintro ⟨x, i⟩
    rcases i with _ | (d | ⟨m,d⟩)
    · simp only [g, orderedFieldRoot, hOne]
    · simp only [g, orderedFieldRoot, hOne]
    · have hOne' : V [(0,c)] = U [(0,c)] := hOne
      simp only [g, orderedFieldRoot, l, allocate_singleton_eq_sum_update, hNil, hOne']
  refine ⟨hRoot, ?_, ?_⟩
  · intro n a
    have h := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp (hRoot n a)
    refine h.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [orderedField_eq_tsum_roots_of_summable g U l n a x (h.1 x)]
    exact norm_tsum_le_tsum_norm (h.1 x)
  · have hOneRoot : Real.sqrt (‖(1 : ℂ)⁻¹‖ / 2) ≤ 3/4 := by
      apply Real.sqrt_le_iff.mpr
      norm_num
    exact orderedSingleton_originBilinearMass_of_discMass X j c G hρ
      (by linarith only [hOneRoot,hGram]) (by linarith only [hOneRoot,hGram])
      K hOrd hK hSmall hDisc

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordMonomial

/-! # Absolute radial majorant of the ordered source words -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped ENNReal BigOperators

/-- The ordered words in a finite source window inherit absolute
summability at the radius of the supported monomial budget. -/
theorem sourceWords_summable_of_weightedCoefficients
    (F : Finset CoefficientRgEdge) (w : FirstBulkSourceMultiIndex → ℂ)
    {R : ℝ} (hR : 0 ≤ R)
    (hcoeff : Summable fun μ : FirstBulkSourceMultiIndex =>
      if μ.support ⊆ F then ‖w μ‖ * R ^ μ.sum (fun _ k => k) else 0) :
    Summable fun u : Σ m : ℕ, Fin m → F =>
      ‖w (counts (Subtype.val ∘ u.2)) * sourceWordFactor (Subtype.val ∘ u.2)‖ * R ^ u.1 := by
  classical
  let b (μ : FirstBulkSourceMultiIndex) : ℝ :=
    if μ.support ⊆ F then ‖w μ‖ * R ^ μ.sum (fun _ k => k) else 0
  let f (u : Σ m : ℕ, Fin m → CoefficientRgEdge) : ℝ≥0∞ :=
    ENNReal.ofReal ‖sourceWordFactor u.2‖ * ENNReal.ofReal (b (counts u.2))
  let j (u : Σ m : ℕ, Fin m → F) : Σ m : ℕ, Fin m → CoefficientRgEdge :=
    ⟨u.1, Subtype.val ∘ u.2⟩
  have hj : Function.Injective j := by
    rintro ⟨m,e⟩ ⟨n,e'⟩ h
    obtain rfl : m = n := congrArg Sigma.fst h
    have he := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk m) (funext fun i => Subtype.ext (congrFun he i))
  have hfinite : (∑' u, f u) ≠ ∞ := by
    rw [ENNReal.tsum_sigma']
    have hdegree (m : ℕ) :
        (∑' e : Fin m → CoefficientRgEdge, f ⟨m,e⟩) =
          ∑' μ, if μ.sum (fun _ k => k) = m then ENNReal.ofReal (b μ) else 0 := by
      simpa only [f, norm_sourceWordFactor, counts] using
        tsum_sourceMultiplicity_factorial m (fun μ => ENNReal.ofReal (b μ))
    simp only [hdegree]
    rw [ENNReal.tsum_comm]
    have he (μ : FirstBulkSourceMultiIndex) :
        (∑' m : ℕ, if μ.sum (fun _ k => k) = m then ENNReal.ofReal (b μ) else 0) =
          ENNReal.ofReal (b μ) :=
      tsum_eq_single (μ.sum (fun _ k => k)) (fun m hm => if_neg (Ne.symm hm)) |>.trans
        (if_pos rfl)
    simp only [he]
    have hb (μ : FirstBulkSourceMultiIndex) : 0 ≤ b μ := by
      unfold b
      split <;> positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg hb hcoeff]
    exact ENNReal.ofReal_ne_top
  have hjfinite := ne_top_of_le_ne_top hfinite (ENNReal.tsum_comp_le_tsum_of_injective hj f)
  have hjreal := ENNReal.summable_toReal hjfinite
  apply hjreal.congr
  intro u
  have hs : (counts (Subtype.val ∘ u.2)).support ⊆ F := by
    intro e he
    rw [Finsupp.mem_support_iff] at he
    change (↑(List.ofFn (Subtype.val ∘ u.2)) : Multiset CoefficientRgEdge).count e ≠ 0 at he
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (Multiset.count_ne_zero.mp he)
    exact hi ▸ (u.2 i).property
  simp only [Function.comp_apply, f, j, b, if_pos hs, counts_degree, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖w
      (counts (Subtype.val ∘ u.2))‖ * R ^ u.1), norm_mul]
  ring

end TiltedIsing.Impl.RG.P188

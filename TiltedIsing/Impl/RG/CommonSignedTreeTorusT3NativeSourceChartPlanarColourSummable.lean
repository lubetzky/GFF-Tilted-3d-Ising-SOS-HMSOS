-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarColourMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarColourSeries
import Mathlib.Tactic

/-! # Absolute sums on the canonical colour index -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- A summable complete-degree mass gives a summable mass over the
individual occurrences inside its finite selection and colour fibres. -/
theorem jetKernelOneStepColor_summable_of_grouped_nonneg {r : ℕ} (hr : 0 < r)
    (f : JetKernelOneStepColorDatum r → ℝ) (hf : ∀ d, 0 ≤ f d)
    (h : Summable (fun dg : Fin r → ℕ =>
      ∑ b : {b // b ∈ jetKernelOneStepRetainedBox dg}, ∑ S, ∑ col,
        f (jetKernelOneStepDatumOfFiber hr dg b.val S col))) :
    Summable f := by
  classical
  let e := (jetKernelOneStepCanonicalEquiv hr).symm
  apply e.summable_iff.mp
  change Summable (fun z : JetKernelOneStepCanonicalIndex r => f (e z))
  apply (summable_sigma_of_nonneg (fun z : JetKernelOneStepCanonicalIndex r => hf (e z))).mpr
  refine ⟨?_, ?_⟩
  · intro dg
    exact (hasSum_fintype _).summable
  · convert h using 1
    funext dg
    simp only [tsum_fintype, Fintype.sum_sigma]
    rfl

/-- On the pinned reserve, the selected chart norms sum over the canonical
colour data in every connected order. -/
theorem periodizedSourcedBBF_orderColour_summable_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ} (e : Fin m → ℤ × ℤ)
    (hm : 0 < m) (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows) :
    let s := infraredScale D.shell k
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
    let G := finiteVolumeBBFLiftedUnitPairing D (finiteVolumeBBFFlavorTwist D.shell.p θ) g s cg
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal ≤ 1 →
    ∀ r : ℕ, Summable (fun d : JetKernelOneStepColorDatum (r + 1) =>
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        ‖d.periodizedMixedChart Γ e D k g θ κ ρ cg hρ ζ
          (fun _ => V) (fun _ => F) (fun i => if a i then m else 0)‖) := by
  classical
  intro s hV hF G hPoint hReserve hSmall r
  have h := periodizedSourcedBBF_absColourSeries_summable_of_point Γ e hm D k g θ hθ
    κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V F hV hF hPoint hReserve hSmall
  have hDegree := h.sigma_factor r
  apply jetKernelOneStepColor_summable_of_grouped_nonneg (Nat.succ_pos r)
  · exact fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  · convert hDegree using 1
    funext dg
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro selection _
    rw [Finset.sum_comm]

end TiltedIsing.Impl.RG

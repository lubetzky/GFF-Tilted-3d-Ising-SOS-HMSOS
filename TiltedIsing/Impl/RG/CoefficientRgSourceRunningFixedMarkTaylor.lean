-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkEngineering
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingAllocationOrder
import Mathlib.Tactic

/-! # Counted Taylor masses for the fixed physical source tuple -/

public section

namespace TiltedIsing.Impl.RG

/-- A different enumeration of the same child fibre leaves the whole
absolute row unchanged. The physical tuple itself is held fixed. -/
theorem sourceRGOutgoingFixedMarkColorRow_labels_eq_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels labels' : ∀ i, Fin (count i) ≃ {l : Fin m // owner l = i})
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (hAnalytic : ∀ (E : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ
      (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A n a u) 0) :
    sourceRGOutgoingFixedMarkColorRow D g H V w j κ d owner e count labels h =
      sourceRGOutgoingFixedMarkColorRow D g H V w j κ d owner e count labels' h := by
  let K (L : ∀ i, Fin (count i) ≃ {l : Fin m // owner l = i})
      (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg)
      (u : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedRunningChild D g H V w j (d.mask i) a u (fun l => e (L i l).val)
  have hK : K labels = K labels' := by
    funext i a u
    let π := (labels' i).trans (labels i).symm
    have he : (fun l => e (labels i l).val) ∘ π = fun l => e (labels' i l).val := by
      funext l
      exact congrArg (fun k : {l : Fin m // owner l = i} => e k.val)
        ((labels i).apply_symm_apply (labels' i l))
    have hv := sourceRGMixedRunningChild_comp_perm_of_analytic D g H V w j (d.mask i) a u
      (fun l => e (labels i l).val) π (fun E => hAnalytic E _ _ _)
    rw [he] at hv
    exact hv.symm
  funext z
  unfold sourceRGOutgoingFixedMarkColorRow
  dsimp only
  change _ * (‖_ * (_ * (jetKernelOneStepInputProduct d.family (K labels) z * _))‖ / _) =
    _ * (‖_ * (_ * (jetKernelOneStepInputProduct d.family (K labels') z * _))‖ / _)
  rw [hK]

/-- The signed Taylor rows at a fixed datum are absolutely summable.
Averaging over the retained permutations leaves the same normalized
fixed-source row for each allocation. -/
theorem sourceRGOutgoingFixedMarkWickTerms_sum_le_of_fixedRows
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r m : ℕ} {E : Finset CoefficientRgEdge} (e : Fin m → E)
    (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (hAnalytic : ∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) :
    let s := infraredScale D.shell j
    let ec := Subtype.val ∘ e
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin m // o k = i}
    let alloc (o : Fin m → Fin (r + 1)) :=
      (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
    ∀ labels : ∀ (o : Fin m → Fin (r + 1)) i,
      Fin (count o i) ≃ {k : Fin m // o k = i},
    let row (o : Fin m → Fin (r + 1)) :=
      sourceRGOutgoingFixedMarkColorRow D g H V w j κ d o ec (count o) (labels o) h
    (∀ o, Summable (row o)) →
    let f (π : Equiv.Perm (Fin d.external))
        (u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin d.external → JetLeg × (ℤ × ℤ))) :=
      let α := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
            (fun _ => sourceRGRawAdd U (δ t)) α x (π, u.1, h)) e‖
    (∀ π, Summable (f π)) ∧
      (∑ π, ∑' u, f π u) / (d.external.factorial : ℝ) ≤ ∑ o, alloc o * ∑' z, row o z := by
  classical
  intro s ec δ U count alloc labels row hRow f
  let C := ∑ o, alloc o * ∑' z, row o z
  have hb (π) : Summable (f π) ∧ (∑' u, f π u) ≤ C := by
    obtain ⟨alternate, hw⟩ :=
      sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_fixedRows D g H V w j κ e d π h
        (hAnalytic E)
    dsimp only at hw
    have hr (o) : sourceRGOutgoingFixedMarkColorRow D g H V w j κ d o ec (count o) (alternate o) h =
        row o :=
      sourceRGOutgoingFixedMarkColorRow_labels_eq_of_analytic D g H V w j κ d o ec
        (count o) (alternate o) (labels o) h hAnalytic
    have hAlt (o) : Summable
        (sourceRGOutgoingFixedMarkColorRow D g H V w j κ d o ec (count o) (alternate o) h) :=
      (hr o).symm ▸ hRow o
    obtain ⟨hf, hle⟩ := hw hAlt
    refine ⟨hf, hle.trans_eq ?_⟩
    change (∑ o, alloc o * ∑' z,
      sourceRGOutgoingFixedMarkColorRow D g H V w j κ d o ec (count o) (alternate o) h z) = C
    simp only [hr, C]
  refine ⟨fun π => (hb π).1, (div_le_iff₀ (by positivity)).mpr ?_⟩
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d.external), C := Finset.sum_le_sum fun π _ => (hb π).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      exact mul_comm _ _

end TiltedIsing.Impl.RG

end

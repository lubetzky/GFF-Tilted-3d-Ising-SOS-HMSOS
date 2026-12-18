-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCommonKineticRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPlaneKineticLimit
import TiltedIsing.Impl.Reference.PositionKineticContactDifference

/-! # Passing the physical cutoff and period in the common plane kinetic sum -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Weighted word convergence preserves every signed kinetic cut and its
summation on the common plane table. The price also bounds the limiting
cuts, so the two physical passages can use the same price. -/
theorem finiteWindowGroupedKineticPlaneRead_tendsto_of_wordVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {ι : Type} (l : Filter ι) [l.NeBot] (z : ι → ℂ) (z₀ : ℂ)
        (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords)
        (M : SelectedScalarInputWord → ℝ≥0∞)
        (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass {f : ℕ} (μ : VM f 0) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      let A (x : ι) := finiteWindowGroupedKineticPlaneRead D (z x) j (U x)
      let B := finiteWindowGroupedKineticPlaneRead D z₀ j V
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z₀‖ ≤ 1/4 → Tendsto z l (𝓝 z₀) →
      (∀ᶠ x in l, ‖z x‖ ≤ 1/4) →
      (∀ q, M q < ⊤) → (∀ q, mass (word V q) ≤ M q) →
      (∀ᶠ x in l, ∀ q, mass (word (U x) q) ≤ M q) →
      (∀ q, Tendsto (fun x => mass (word (U x) q - word V q)) l (𝓝 0)) →
      (∑' p, E p) ≠ ⊤ → (∀ᶠ x in l, ∀ p, ‖A x p‖ₑ ≤ E p) →
      (∀ p, Tendsto (fun x => A x p) l (𝓝 (B p))) ∧
        Tendsto (fun x => ∑' p, A x p) l (𝓝 (∑' p, B p)) ∧
        ∀ p, ‖B p‖ₑ ≤ E p := by
  obtain ⟨κ₀,hκ₀,hLimit⟩ := finiteWindowGroupedPlaneKinetic_tendsto_of_movingInput_and_ratio P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ hκ hκcap ι l hNonempty z z₀ U V M E D R word mass A B
    hg hz₀ hz hGuard hFinite hV hU hDiff hE hPrice
  have hCut (p : Σ r, FiniteWindowGroupedCutIndex r) :
      Tendsto (fun x => A x p) l (𝓝 (B p)) := by
    let cap := ∑ k : Fin (p.1+1), M (p.2.1 k)
    have hCap : cap < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => hFinite (p.2.1 k)
    have hLe (k : Fin (p.1+1)) : M (p.2.1 k) ≤ cap :=
      Finset.single_le_sum (f := fun t : Fin (p.1+1) => M (p.2.1 t))
        (fun _ _ => zero_le) (Finset.mem_univ k)
    exact hLimit i g j κ hκ hκcap p.2 l z z₀ hz₀ U V cap hCap hg hz hGuard
      (fun k => (hV _).trans (hLe k))
      (hU.mono fun _ hx k => (hx _).trans (hLe k)) (fun k => hDiff (p.2.1 k))
  exact ⟨hCut, tendsto_tsum_of_enorm_le_envelope A B E hE hPrice hCut,
    fun p => le_of_tendsto (hCut p).enorm (hPrice.mono fun _ hx => hx p)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

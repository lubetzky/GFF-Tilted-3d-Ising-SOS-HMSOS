-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.FiniteWindowStagedFreeCons
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.PositionTargetSupport

/-! # Translation support of the normalized ordinary log at prescribed covariance -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

private theorem ordinaryInput_consSupported_of_finiteCost
    (w : Window) (H κ : ℝ) (j : ℕ) (X : PreparedCoords w)
    (hCost : stagedOrdinaryNuExt w H κ j X < ⊤) :
    ConsSupported (packet7InitialRadius w.D) w.L (stagedTorus w) (packet9ShellOfCoordinates X) := by
  classical
  unfold stagedOrdinaryNuExt at hCost
  simp only [iInf_lt_iff] at hCost
  obtain ⟨l, hVal, _⟩ := hCost
  intro u hU
  rw [stagedShell_coord, ← hVal, stagedOrdinaryListValue, list_map_sum_eq_fin, Finset.sum_apply] at hU
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
  let t := l[k]
  let : IsFiniteMeasure t.kernel.variation := t.finite_variation
  let A := finiteWindowTransferWord w t.β t.dirs (Fin.elim0 : Fin 0 → ℤ × ℤ) t.kernel
  have hA : (basis _).coord u A ≠ 0 := by
    intro h
    apply hk
    change t.coeff * (basis _).coord u A = 0
    rw [h, mul_zero]
  constructor
  · by_contra hn
    exact hA (finiteWindowTransferWord_coord_eq_zero_of_not_all_phi w t.β t.dirs
      Fin.elim0 t.kernel u hn)
  · by_contra hn
    refine hA (finiteWindowTransferWord_coord_eq_zero_of_nonconserving w t.even_f t.β t.dirs
      Fin.elim0 t.kernel u ?_)
    obtain ⟨z, hz⟩ := not_forall.mp hn
    exact ⟨z, by simpa only [Fin.prod_univ_zero, stagedTorus] using hz⟩

/-- A finite-cost ordinary input is translation-invariant on the torus.
The normalized output preserves this support for any prescribed diagonal
covariance, so its nonzero coordinates lie in the conserving field sector. -/
theorem stagedNormalizedStep_consSupported_of_ordinaryCost
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (H κ : ℝ) (j : ℕ) (X : PreparedCoords w)
    (hCost : stagedOrdinaryNuExt w H κ j X < ⊤) :
    ConsSupported (packet7InitialRadius w.D) w.L (stagedTorus w)
      (logNormalized (integrate C (packet9ShellOfCoordinates X))) := by
  classical
  let c := packet7InitialRadius w.D
  let T := stagedTorus w
  let U := packet9ShellOfCoordinates X
  let V := logNormalized (integrate C U)
  have hS : ConsSupported c w.L T U := ordinaryInput_consSupported_of_finiteCost w H κ j X hCost
  have hV (x : ℝ × ℝ) : nativeOrdinaryTranslate c w.L T x V = V := by
    dsimp only [V]
    rw [nativeOrdinaryTranslate_log, integrate, nativeOrdinaryTranslate_integral,
      consSupported_translate_eq c w.L T U hS x]
  have hΦ : phiProjection _ V = V := by
    dsimp only [V, integrate]
    rw [phiProjection_log, phiProjection_partialWick]
  intro u hu
  have huΦ : ∀ l ∈ u, InPhiBlock l := by
    by_contra h
    exact hu (coord_eq_zero_of_phiProjection_fixed V hΦ u h)
  exact ⟨huΦ, nativeOrdinaryTranslate_neutral_of_coord_ne_zero c w.L T V hV u huΦ hu⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

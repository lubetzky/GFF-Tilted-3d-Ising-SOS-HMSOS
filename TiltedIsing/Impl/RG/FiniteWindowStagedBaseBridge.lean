-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCost
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseSelected
import Mathlib.Tactic

/-! # The presentation bridge from its two halves 

`Packet9StagedMixedValueRead` is the *value half* of the bridge from the retained-subset
coefficients `K.coefficient` of the rooted tuple bound to presentation terms (NOT proved): on the
low mask, the mixed connected tuple is the sum over the retained subsets `K` of the plain words of
the coefficient kernels `ν_K` (`stagedRetainedTerm`). With the cost half
`stagedMixedTuple_costHalf` (`FiniteWindowStagedBaseCost`, proved) it gives the read
`Packet9StagedMixedTupleRead` (`packet9StagedMixedTupleRead_of_value`, proved), hence
`Packet9StagedBaseContraction` at stage `j + 1` (`packet9StagedBaseContraction_of_value`). -/

@[expose] public section

open MeasureTheory Filter
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The term presented by a retained subset: the plain word of the coefficient kernel `ν`, with
the colours and derivative lists of the retained legs, coefficient `1`. -/
def stagedRetainedTerm {w : Window} {r : ℕ} (tt : Fin (r + 1) → StagedTerm w)
    (K : NativePositionRetainedSubset (fun k => (tt k).f) (fun k => (tt k).β))
    (ν : VM K.degree 0) (hν : IsFiniteMeasure ν.variation) : StagedTerm w where
  f := K.degree
  two_le := by
    have h1 := K.degree_pos
    obtain ⟨n, hn⟩ := K.degree_even
    omega
  even_f := K.degree_even
  β := K.colors
  dirs := K.directions (fun k => (tt k).dirs)
  kernel := ν
  coeff := 1
  dirs_len := fun l => (tt (K.pick (.inr (.inr l))).1).dirs_len (K.pick (.inr (.inr l))).2
  finite_variation := hν

theorem finite_retainedSubset {r : ℕ} (f : Fin (r + 1) → ℕ) (β : ∀ k, Fin (f k) → Bool × Bool) :
    Finite (NativePositionRetainedSubset f β) := by
  refine Finite.of_injective (fun K : NativePositionRetainedSubset f β => K.slots) ?_
  intro K K' h
  cases K
  cases K'
  simp only at h
  subst h
  rfl

/-- **The value half of the presentation bridge** (HEURISTIC / NOT proved: the target of the next
passes). Under the guards of the cost half, if the retained-subset coefficient measures `ν_K` of the
tuple `(t₀, τ)` (root `t₀` at the vertex `0`, order factor `(r+1)⁻¹ ∏ coeff`, no source slots) have
finite variation, then on the low-mask the mixed connected tuple, the direction `t₀.value` in the slot
`pos` and the restored words `(τ k).ordinaryValue` in the others, is the sum over `K` of the plain
words of the kernels `ν_K`.

CORRECTION. The kernels
`ν_K` are now the *root-frame* coefficients (`stagedRootFrameGeometry`: root at translation `0`, no
output pin, no phase), whose total variation obeys the same bound (`stagedRootFrameTuple_mass_atRatio`).
The all-restored analogue is the `packet8_finiteWindowTransferTuple_coord_eq_logCoefficients`,
which is stated for transfer-conserving (neutral) coordinates and carries the factor `T²` of the
restored root; here the root is not restored, whence no volume factor and no neutrality; the slot `pos`
is moved to `0` by the symmetry of the cumulant. -/
def Packet9StagedMixedValueRead {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L) (N : ℕ),
    let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
    letI : Fact (0 < packet7InitialRadius w.D / 2 * L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
    ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ ((2 : ℝ) ^ j)⁻¹ * L →
    ∀ (r : ℕ), 0 < r → ∀ (pos : Fin (r + 1)) (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w),
    let tt : Fin (r + 1) → StagedTerm w := Fin.cons t₀ τ
    let ν (K : NativePositionRetainedSubset (fun k => (tt k).f) (fun k => (tt k).β)) :=
      K.coefficient (stagedRootFrameGeometry (selectedTorusGeometryAtRatio w.D (zAt w g j) j L)) 0
        (fun k => (tt k).dirs) (src := fun _ => 0) (fun i : Fin 0 => i.elim0)
        (fun k => (tt k).kernel) (fun _ => 1) ((r + 1 : ℂ)⁻¹ * ∏ k, (tt k).coeff)
    ∀ hfin : (∀ K, IsFiniteMeasure (ν K).variation),
    ∀ S, stagedLowModeMask w S →
      stagedMixedTuple w g j pos t₀.value (fun k => (τ k).ordinaryValue) S =
        ∑' K, (stagedRetainedTerm tt K (ν K) (hfin K)).value S

/-- **The presentation bridge from its two halves** (PROVEN): the value half
`Packet9StagedMixedValueRead` and the cost half `stagedMixedTuple_costHalf` give the read
`Packet9StagedMixedTupleRead`. -/
theorem packet9StagedMixedTupleRead_of_value {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (hval : Packet9StagedMixedValueRead P) : Packet9StagedMixedTupleRead P := by
  classical
  obtain ⟨B, Γ, hB, hΓ, hΓ', hcost⟩ := stagedMixedTuple_costHalf P
  refine ⟨B, Γ, hB, hΓ, hΓ', ?_⟩
  intro i g j L hL N H κ hz0 hz1 hside hH hκ r hr pos
  set w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩ with hw
  intro t₀ τ
  have hc := hcost i g j L hL N H κ hz0 hside hH hκ r hr t₀ τ
  have hv := hval i g j L hL N hz0 hside r hr pos t₀ τ
  dsimp only at hc hv ⊢
  obtain ⟨hfin, hsum⟩ := hc
  haveI : Finite (NativePositionRetainedSubset (fun k => ((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) k).f)
      (fun k => ((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) k).β)) := finite_retainedSubset _ _
  letI := Fintype.ofFinite (NativePositionRetainedSubset
    (fun k => ((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) k).f)
    (fun k => ((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) k).β))
  refine ⟨(Finset.univ.toList).map fun K => stagedRetainedTerm (Fin.cons t₀ τ) K _ (hfin K), ?_, ?_⟩
  · intro S hS
    rw [hv hfin S hS, tsum_fintype]
    unfold stagedListValue
    rw [List.map_map, Finset.sum_map_toList, Finset.sum_apply]
    rfl
  · refine le_trans (le_of_eq ?_) hsum
    rw [tsum_fintype]
    unfold stagedWeightedListCost
    rw [List.map_map, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp [stagedRetainedTerm]

/-- **The base-vertex contraction at stage `j + 1` from the value half and the cluster bound**
(PROVEN UNDER FURTHER ASSUMPTIONS: the value half `Packet9StagedMixedValueRead P`, the cluster
bound `hb` and the ordinary cap `hcap` are hypotheses; the cost half is proved): the composite of
`packet9StagedMixedTupleRead_of_value` and `packet9StagedBaseContraction_of_selectedRead`. -/
theorem packet9StagedBaseContraction_of_value {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (hval : Packet9StagedMixedValueRead P) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L)
      (N : ℕ) {m : ℕ} (F : Fourier m) (H κ t : ℝ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖zAt w g j‖ ≤ 1 / 2 → (j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201) →
      1 ≤ ((2 : ℝ) ^ j)⁻¹ * L → 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₀ →
      scalarPart (integrate (stagedStepCov w g j)
        (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0 →
      stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
        ENNReal.ofReal t →
      packet9PreparedShellCoordinates w g F j 0 ∅ = 0 →
      ∀ T : Set (PreparedCoords w), T ⊆ PreparedTame w →
      (∀ y ∈ T, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
          Summable u ∧ ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ →
            ‖stagedCumulantTest w g j U n (fun _ => packet9PreparedShellCoordinates w g F j 0 +
              s • stagedLowModeProjection w y)‖ ≤ u n) →
      Packet9StagedBaseContraction w g F H j (packet9StagedHfin H w) T (173 / 1200) :=
  packet9StagedBaseContraction_of_selectedRead P (packet9StagedMixedTupleRead_of_value P hval)

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

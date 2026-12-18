-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusReaderEnvelope
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleMarkedGeometry
import TiltedIsing.Impl.RG.HmsosRgAssemblyTorus
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySmallTorus
import TiltedIsing.Impl.Interface.QuotientCrossingCarrier
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The exact torus fat envelopes satisfy the six-class geometry -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal Topology
noncomputable section

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- A nonzero fat torus envelope yields the doubled minimum size and
-- uniform six-class shape, including winding supports.
theorem interfaceRgTorusExtendableFatEnvelopeLiftFirst_geometry {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
      (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
      (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
      (P : RGTorusPattern T) (t : ℝ),
      (interfaceRgTorusExtendableEnvelopeLiftFirst U hn false t β _ hL _ hR T hΛ P).toReal ≠ 0 →
      P ∈ interfaceRgMarkedFamily U β T hΛ ∧
      interfaceHistoryBudget β ≤ (rgTorusPatternSize P : ℝ) ∧
      ∃ ε r : {x : ℝ // 0 < x}, ε.val = interfaceRgWitnessGeometryError U β ∧
        r.val = historyRadius β / 2 ∧ rgIsFatTorusPattern T P ε r := by
  filter_upwards [interfaceRgTorusExtendableFatEnvelopeLiftFirst_mem_interfaceSixClassFamily U,
    eventually_gt_atTop (0 : ℝ)] with β hw hβ
  intro n a b hn hL hR T hshape hΛ P t hfat
  have hP : P ∈ interfaceRgMarkedFamily U β T hΛ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw hn hL hR T hΛ P t ?_⟩
    intro h
    exact hfat (by rw [h, ENNReal.toReal_zero])
  refine ⟨hP, interfaceRgMarkedFamily_size U β T hΛ hP, ?_⟩
  have hε : 0 < interfaceRgWitnessGeometryError U β := by
    unfold interfaceRgWitnessGeometryError
    have hRp : 0 < historyRadius β := by linarith
    have hL' : 0 ≤ historyLength β := by unfold historyLength; positivity
    have hB := interfaceHistoryBudget_nonneg β
    have hC := interfaceWitnessConstantOf_nonneg U
    exact add_pos_of_pos_of_nonneg (div_pos (by norm_num) hRp)
      (mul_nonneg (by norm_num) (mul_nonneg hC
        (add_nonneg (Real.rpow_nonneg hβ.le _) (div_nonneg hL' hB))))
  refine ⟨⟨_, hε⟩, ⟨historyRadius β / 2, by linarith⟩, rfl, rfl, ?_⟩
  exact interfaceRgMarkedFamily_isFat U hβ hR T hshape hΛ P hP _ _ rfl rfl

private theorem periodicTile_card (n Θ₁ Θ₂ : ℕ+) :
    Nat.card (PeriodicTile n Θ₁ Θ₂) = 6 * torusArea n Θ₁ Θ₂ := by
  rw [Nat.card_prod]
  change Nat.card (DiagonalTorus n Θ₁ Θ₂ × Bool) * Nat.card (Fin 3) = _
  rw [Nat.card_prod, diagonalTorus_card]
  simp
  <;> ring

/-- Uniformly over a compact slope range, any torus too small for the witness radius
has fewer tile codes than the minimum interface witness size. -/
theorem auxiliaryLiftFirst_witnessScaleOrSmall (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ β : ℝ in atTop, ∀ n Θ₁ Θ₂ : ℕ+,
      ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K →
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ ∨
        (Nat.card (PeriodicTile n Θ₁ Θ₂) : ℝ) < interfaceHistoryBudget β := by
  obtain ⟨_, C, _, _, hC, hslopes⟩ := compactPositiveSlopes_bounds K hK
  let A : ℝ := 6 * (1 + 2 * C) * (6 / c) ^ 2
  have hdiv : ∀ᶠ β : ℝ in atTop, A < β ^ (12 / 25 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 12 / 25)).eventually_gt_atTop A
  filter_upwards [hdiv, eventually_ge_atTop (1 : ℝ)] with β hβ hβ₁
  intro n Θ₁ Θ₂ hK'
  by_cases hs : historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂
  · exact Or.inl hs
  right
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hp : 1 ≤ β ^ (1 / 100 : ℝ) := Real.one_le_rpow hβ₁ (by norm_num)
  have hceil : historyRadius β ≤ 2 * β ^ (1 / 100 : ℝ) := by
    unfold historyRadius
    linarith [Nat.ceil_lt_add_one (show 0 ≤ β ^ (1 / 100 : ℝ) from Real.rpow_nonneg hβ₀ _)]
  have hn : (0 : ℝ) < n := by positivity
  have hns : (n : ℝ) ≤ (6 / c) * β ^ (1 / 100 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third n Θ₁ Θ₂) hc.le
    have hh := (h.trans (le_of_lt (lt_of_not_ge hs))).trans hceil
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    linarith
  have hθ₁ := (div_le_iff₀ hn).mp (hslopes _ hK').2.1
  have hθ₂ := (div_le_iff₀ hn).mp (hslopes _ hK').2.2
  have harea : (torusArea n Θ₁ Θ₂ : ℝ) ≤ (1 + 2 * C) * (n : ℝ) ^ 2 := by
    unfold torusArea
    push_cast
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) + C * n + C * n) :=
        mul_le_mul_of_nonneg_left (by linarith) hn.le
      _ = _ := by ring
  have hpow : (β ^ (1 / 100 : ℝ)) ^ 2 = β ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_mul_natCast hβ₀]
    norm_num
  have hprod : β ^ (12 / 25 : ℝ) * β ^ (1 / 50 : ℝ) = Real.sqrt β := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hβ₁), Real.sqrt_eq_rpow]
    norm_num
  have hsq : (n : ℝ) ^ 2 ≤ ((6 / c) * β ^ (1 / 100 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hn.le hns _
  calc
    (Nat.card (PeriodicTile n Θ₁ Θ₂) : ℝ) = 6 * (torusArea n Θ₁ Θ₂ : ℝ) := by
      rw [periodicTile_card]
      push_cast
      rfl
    _ ≤ (6 * (1 + 2 * C)) * (n : ℝ) ^ 2 := by linarith
    _ ≤ A * β ^ (1 / 50 : ℝ) := by
      calc
        _ ≤ (6 * (1 + 2 * C)) * ((6 / c) * β ^ (1 / 100 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by rw [mul_pow, hpow]; dsimp [A]; ring
    _ < Real.sqrt β := by
      rw [← hprod]
      exact mul_lt_mul_of_pos_right hβ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hβ₁) _)
    _ ≤ interfaceHistoryBudget β := by
      have hb : Real.sqrt β ≤ historyBudget β := Nat.le_ceil _
      rw [interfaceHistoryBudget]
      linarith [Real.sqrt_nonneg β]

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Uniformly at compact positive slopes, exact nonzero fat torus
-- envelopes have a vanishing rooted entropy rate at the doubled cutoff.
theorem interfaceRgTorusExtendableFatEnvelopeLiftFirst_rootedCount {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)),
        ((a : ℝ) / n, (b : ℝ) / n) ∈ K →
        ∀ (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
          (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (t : ℝ),
          let Q := rgTorusRootedPatterns T root m (fun P =>
            (interfaceRgTorusExtendableEnvelopeLiftFirst U hn false t β _ hL _ hR T hΛ P).toReal ≠ 0)
          (Q.ncard : ℝ) ≤ Real.exp (η β * (m : ℝ)) := by
  obtain ⟨C, c, _, hc, hr, hcount⟩ := interfaceRgMarkedFamily_rootedCount U
  refine ⟨_, hr, ?_⟩
  filter_upwards [hcount, auxiliaryLiftFirst_witnessScaleOrSmall K hK c hc, eventually_gt_atTop (0 : ℝ),
    interfaceRgTorusExtendableFatEnvelopeLiftFirst_mem_interfaceSixClassFamily U] with β hb hsmall hβ hmem
  intro n a b hn hsl hL hR T hΛ root m t Q
  have live {P : RGTorusPattern T} (hP : P ∈ Q) :
      P ∈ interfaceRgMarkedFamily U β T hΛ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem hn hL hR T hΛ P t ?_⟩
    intro hz
    exact hP.2.1 (by rw [hz, ENNReal.toReal_zero])
  by_cases hm : interfaceHistoryBudget β ≤ (m : ℝ)
  · rcases hsmall n a b hsl with hfit | hcapacity
    · have hm' : 0 < m := by
        have hp : 0 < interfaceHistoryBudget β := by
          have hh : Real.sqrt β ≤ historyBudget β := Nat.le_ceil _
          unfold interfaceHistoryBudget
          linarith [Real.sqrt_pos_of_pos hβ]
        exact_mod_cast hp.trans_le hm
      let S := rgTorusRootedPatterns T root m (fun P => P ∈ interfaceRgMarkedFamily U β T hΛ)
      have hsub : Q ⊆ S := fun P hP => ⟨hP.1, live hP, hP.2.2⟩
      have hcard := Set.ncard_le_ncard hsub
      exact (Nat.cast_le.mpr hcard).trans (hb n a b T hΛ root ⟨m, hm'⟩ hfit hm)
    · have hE := interfaceRgMarkedFamily_eq_empty_of_smallTorus U β T hΛ hcapacity
      have hz : Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun P hP => by
        have hh := live hP
        rw [hE] at hh
        exact Finset.notMem_empty P hh
      simp [hz, (Real.exp_pos _).le]
  · have hz : Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun P hP => by
      have hh := interfaceRgMarkedFamily_size U β T hΛ (live hP)
      exact hm (by simpa only [hP.1] using hh)
    simp [hz, (Real.exp_pos _).le]

end
end TiltedIsing.Impl.RG

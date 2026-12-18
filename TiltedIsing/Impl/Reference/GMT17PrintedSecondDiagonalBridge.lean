-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJetIdentities
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointTests
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import all TiltedIsing.Impl.Reference.GMT17NativePlaneConservingReadouts
import TiltedIsing.Impl.Reference.GMT17PrintedCarryJets
import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticMass
import Mathlib.Tactic

/-! # Reduction of the second kinetic identity to the fast diagonal tests -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter Topology
open scoped ENNReal

/-- The point diagonal first moment controls the conserving germ and the
kinetic readout of the normalized point fast series. -/
theorem secondPoint_diagonalGerm_of_torusTests :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ V : Probe 2 2 → ℂ,
      (∀ q, q.color = (fun _ => 0) →
        V q = torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 0) (fun _ => 0))) →
      HasConservingGerm V (fun _ => 0) (latticeOrderedDiagonal (secondOutgoingPoint a)) ∧
        PlaneReadoutsSummable (secondOutgoingPoint a) := by
  obtain ⟨r, _, _, _, hr, _, _, _, H⟩ := secondPreparedPoint_rootedMoments_le
  refine ⟨r, hr, fun a ha V hV => ?_⟩
  let K := secondOutgoingPoint a
  have h₂ := (H a ha).1
  have hs : Summable (fun w : RootedTopWord 0 => ‖rootedTopWeight w * K 0 w.val‖) := by
    simpa only [K, secondOutgoingPoint, secondIncomingPoint, toReal_enorm] using
      ENNReal.summable_toReal (h₂.trans_lt ENNReal.ofReal_lt_top).ne
  have hG := hasConservingGerm_torusPairing_of_color (j := 2) sum_fermiPoint_diagonal
    (continuous_orderedPointDensity K (fun _ => 0) hs) (V := V) hV
  exact ⟨hG.congr (Eventually.of_forall fun p => topNativeOrderedDensity_diagonal K p), (H a ha).2.2⟩

/-- The prepared unary diagonal has a vanishing horizontal jet, so
recovering the fast point germ suffices for the exact printed ratio. -/
theorem printedSecond_diagonal_of_subtractedGerm {U R : Probe 2 2 → ℂ} {G S : FreeMomenta 1 → ℂ}
    {K : PlaneKernel} {z : ℝ} (hK : PlaneReadoutsSummable K)
    (hG : HasConservingGerm U (fun _ => 0) G)
    (hS : HasConservingGerm R (fun _ => 0) S)
    (hU : HasDerivAt (fun t => (2 : ℂ)⁻¹ * G (horizontal t)) (Complex.I * (z : ℂ)) 0)
    (hR : HasDerivAt (S ∘ horizontal) 0 0)
    (hFast : HasConservingGerm (fun q => U q - R q) (fun _ => 0) (latticeOrderedDiagonal K)) :
    (z : ℂ) = planeRatio K := by
  have ht : Tendsto horizontal (𝓝 0) (𝓝 0) := by
    simpa only [horizontal_zero] using (continuous_horizontal.continuousAt (x := 0)).tendsto
  have he :
      (fun t => (2 : ℂ)⁻¹ * (G (horizontal t) - S (horizontal t))) =ᶠ[𝓝 0]
        planeHorizontalDiagonalSymbol K 0 :=
    (ht.eventually ((hG.sub hS).eventuallyEq hFast)).mono fun t h => by
      change (2 : ℂ)⁻¹ * (G (horizontal t) - S (horizontal t)) = _
      rw [show G (horizontal t) - S (horizontal t) = latticeOrderedDiagonal K (horizontal t) from h,
        latticeOrderedDiagonal_half_horizontal]
  have hR' : HasDerivAt (fun t => (2 : ℂ)⁻¹ * S (horizontal t)) 0 0 := by
    simpa only [Function.comp_apply, mul_zero] using hR.const_mul ((2 : ℂ)⁻¹)
  have hs : HasDerivAt (fun t => (2 : ℂ)⁻¹ * (G (horizontal t) - S (horizontal t)))
      (Complex.I * (z : ℂ)) 0 := by
    rw [show (fun t => (2 : ℂ)⁻¹ * (G (horizontal t) - S (horizontal t))) =
      (fun t => (2 : ℂ)⁻¹ * G (horizontal t)) - (fun t => (2 : ℂ)⁻¹ * S (horizontal t)) from
        funext fun t => mul_sub _ _ _]
    simpa only [sub_zero] using hU.sub hR'
  have hEq := (hs.congr_of_eventuallyEq he.symm).unique
    (planeHorizontalDiagonalSymbol_hasDerivAt_of_summable K 0 hK)
  rw [planeRatio, ← hEq, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Reassembling the signed fast diagonal tree tests suffices for the
kinetic identity. The all-slow part is controlled through the outer sum. -/
theorem secondDiagonalIdentity_of_fast_hasSum
    (hFast : ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ,
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      ∀ q : Probe 2 2, q.color = (fun _ => 0) →
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        HasSum (fun τ : ShellTree 1 => torusPairing q (fun k => ∑' p : τ.Positions 1,
          (secondTreeFastWords a s τ 0 p).symbol 0 q.color k))
          (torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 0) (fun _ => 0)))) :
    SecondDiagonalIdentity := by
  obtain ⟨r₁, hr₁, HF⟩ := hFast
  obtain ⟨r₂, hr₂, HS⟩ := secondUnarySlow_diagonal_germ_of_guards
  obtain ⟨r₃, hr₃, HP⟩ := secondPoint_diagonalGerm_of_torusTests
  obtain ⟨r₄, _, hr₄, _, HR⟩ := secondPreparedKernel_pinned_support_mass_le 1 le_rfl 0
  let r := min r₁ (min r₂ (min r₃ r₄))
  refine ⟨r, lt_min hr₁ (lt_min hr₂ (lt_min hr₃ hr₄)), ?_⟩
  intro a ha w z U ell z₂ hz hw hStep hJets
  have ha₁ := ha.trans (min_le_left _ _)
  have ha₂ := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₃ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₄ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  have hsmall : ‖(z : ℂ)‖ ≤ 1 / 2 := by
    rw [hz]
    exact (HR a ha₄).1
  have hZ : ∀ i : Fin 2, 1 + (s i).2 ≠ 0 := by
    intro i
    fin_cases i
    · norm_num [s]
    · change 1 + z ≠ 0
      rw [Complex.norm_real, Real.norm_eq_abs] at hsmall
      linarith only [(abs_le.mp hsmall).1]
  obtain ⟨R, hR₀, hR, _⟩ := HS a ha₂ w z hZ hStep.1
  let L (q : Probe 2 2) := ∑' τ : ShellTree 0, torusPairing q (fun k => ∑' p : τ.Positions 0,
    (secondUnarySlowWords a s τ 0 p).symbol 0 q.color k)
  have htest (q : Probe 2 2) (hq : q.color = (fun _ => 0)) :
      U 0 q - localQuartic 2 w 0 q - L q =
        torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 0) (fun _ => 0)) := by
    let fast := torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 0) (fun _ => 0))
    have hsf := hStep.second_slow_hasSum_of_fast_hasSum (hsmall.trans_lt (by norm_num))
      hZ 0 q fast (HF a ha₁ w z hz hw q hq)
    let G (τ : ShellTree 1) := torusPairing q (fun k => ∑' p : τ.Positions 1,
      (secondTreeSlowWords a s τ 0 p).symbol 0 q.color k)
    have hs₂ : (∑' τ : ShellTree 1, G τ) = L q := by
      have hs : Summable G := hsf.summable
      change Summable (fun τ : ShellTree 0 ⊕ (Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0) => G τ) at hs
      change (∑' τ : ShellTree 0 ⊕ (Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0), G τ) = _
      rw [(hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective)]
      have hr (τ : Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0) : G (Sum.inr τ) = 0 := by
        simp [G, secondTreeSlowWords, TreeWords.symbol, torusPairing]
      simp only [hr, tsum_zero, add_zero]
      rfl
    have hs := hsf.tsum_eq
    change (∑' τ : ShellTree 1, G τ) = U 0 q - localQuartic 2 w 0 q - fast at hs
    rw [hs₂] at hs
    linear_combination -hs
  obtain ⟨_, G, _, hG, _, hG₀⟩ := hJets.sub_localQuartic w
  obtain ⟨hPoint, hMass⟩ := HP a ha₃ (fun q => U 0 q - localQuartic 2 w 0 q - L q) htest
  exact printedSecond_diagonal_of_subtractedGerm hMass hG hR hG₀ hR₀ hPoint

end TiltedIsing.Impl.Reference.GMT17Printed

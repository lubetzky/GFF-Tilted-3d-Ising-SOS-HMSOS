-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrderedSectorSum

/-! # Two-source endpoint mass at the selected input prices -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Sum the two retained source sectors with their actual Item 5 source
price. The mixed sample pays the doubled field price from UV normalization. -/
theorem routeBPhaseZeroTaylorRun_initialMass_le_of_sampledRows
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (C : ℝ≥0∞) {d κ τ ρ : ℝ}
    (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hq : ‖(1 + nativeStepRatio (physicalNativeShellChart A) g 0)⁻¹‖ ≤ 2) :
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let w := packet7InitialRadius G / 2
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    12 * κ * Real.sqrt s ≤ 2 * τ →
    (∀ (l : Fin 3) (t : Bool),
      ‖c l (referenceLatticeOrientedFlavor G (if t then 0 else 1)) /
        ((s : ℂ) * Weak51.packet9InitialDensity G g (if t then 1 else -1))‖ₑ ≤ C) →
    item5EndpointMass (Item5Expansion.positiveWords
      (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).initial) κ d s ρ ≤
    ∑ m ∈ Finset.range 2, ENNReal.ofReal (ρ^(m+1)) *
      (((ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) *
        ((m+1).factorial : ℝ≥0∞) * C^(m+1)) * 3^(m+1)) *
        (∑' f : ℕ, ENNReal.ofReal ((2*d*s/w)^f) *
          if hf : 2 ≤ f then routeBReferenceSampledSourceRows G b τ (m+1) f hf (W f (m+1) hf)
          else 0)) := by
  classical
  intro G s w W hRate hC
  refine (routeBPhaseZeroTaylorRun_initialMass_le_of_ordered A b g c V hfin κ d ρ hd hq).trans ?_
  let bound (m : ℕ) :=
    (((ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) *
      ((m+1).factorial : ℝ≥0∞) * C^(m+1)) * 3^(m+1)) *
      (∑' f : ℕ, ENNReal.ofReal ((2*d*s/w)^f) *
        if hf : 2 ≤ f then routeBReferenceSampledSourceRows G b τ (m+1) f hf (W f (m+1) hf)
        else 0))
  unfold item5EndpointMass
  refine (ENNReal.tsum_le_tsum (g := fun m =>
    if m ≤ 1 then ENNReal.ofReal (ρ^(m+1)) * bound m else 0) (fun m => ?_)).trans_eq ?_
  · by_cases hm : m ≤ 1
    · rw [if_pos hm]
      apply mul_le_mul_right
      simp only [bound, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun f => ?_
      have h := routeBReferencePhaseZeroOrderedSource_jointSectorMass_le
        G b g c W f m C (show 0 ≤ 2*d by positivity) hκ hRate hC
      by_cases hf : 2 ≤ f
      · refine h.trans_eq ?_
        simp only [dif_pos (show 2 ≤ f ∧ m ≤ 1 from ⟨hf, hm⟩), dif_pos hf]
        ac_rfl
      · simpa [hf] using h
    · have h (f : ℕ) := routeBReferencePhaseZeroOrderedSource_jointSectorMass_le
        G b g c W f m C (show 0 ≤ 2*d by positivity) hκ hRate hC
      have hz (f : ℕ) : jointSectorMass (Item5Expansion.positiveWords
          (routeBSourceEndpoint 1 (routeBReferencePhaseZeroOrderedSource G b g c W)))
          κ (2*d) s f m = 0 := by
        exact le_antisymm (by simpa [hm] using h f) zero_le
      have hZero : (∑' f, jointSectorMass (Item5Expansion.positiveWords
          (routeBSourceEndpoint 1 (routeBReferencePhaseZeroOrderedSource G b g c W)))
          κ (2*d) s f m) = 0 := (tsum_congr hz).trans tsum_zero
      change ENNReal.ofReal (ρ^(m+1)) * _ ≤ _
      rw [hZero, mul_zero, if_neg hm]
  · rw [tsum_eq_sum (s := Finset.range 2) (fun m hm => by
      simp only [Finset.mem_range] at hm
      exact if_neg (by omega))]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m ≤ 1 := by
      simp only [Finset.mem_range] at hm
      omega
    simp only [if_pos hm', bound]

end TiltedIsing.Impl.RG.Packet3

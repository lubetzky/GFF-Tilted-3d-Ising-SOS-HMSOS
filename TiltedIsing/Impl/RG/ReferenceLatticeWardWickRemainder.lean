-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWickWeightBound
public import TiltedIsing.Impl.RG.SharpTwoEdgeWickRemainder
import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleTail
import TiltedIsing.Impl.RG.ReferenceLatticePhysicalCycleLimits
import TiltedIsing.Impl.RG.ReferenceDensityFourierLoopLabels
import Mathlib.Tactic

/-! # Non-paired terms in the general-lattice Ward coefficients
With a nonzero external transfer, the non-paired connected terms vanish in
the fixed-volume ultraviolet limit, also after summing interaction transfers.
-/

public section

open Classical Filter Topology

namespace TiltedIsing.Impl.RG

/-- The non-paired connected contribution to the physical fixed-order
Wick sum at a fixed assignment of the transfers. -/
@[expose] noncomputable def referenceLatticeTorusNonPairedWickWeight
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) : ℂ :=
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
    if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
        ¬ (Function.Involutive σ ∧ ∀ i, σ i ≠ i) then
      ∏ j : Quotient S, referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk S i = j} =>
          referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (p i.val))
        (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
          (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)
    else 0

/-- The unpaired connected contributions for the physical torus
propagators vanish at every fixed nonzero external transfer. Each
interaction transfer and chirality label is kept fixed in this limit. -/
theorem referenceLatticeTorusNonPairedWick_tendsto_zero
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ)
    (z : Fin m ⊕ₗ Fin r → Bool) (hz : ∀ i, z (owner i) = decide (p i = 0))
    (s : Fin q) (hs : p s ≠ 0) :
    Tendsto (fun N => referenceLatticeTorusNonPairedWickWeight profile B hB N owner χ p)
      atTop (𝓝 0) := by
  obtain ⟨A, hlim, hlinear, hpair, hlong⟩ := referenceLatticeTorusCycleLimits_of_zeroBubble
    profile B hB (referenceLatticeTorusBubble_zero_tendsto profile B hB) χ p
  have h := referenceDensityNonPairedWick_tendsto_zero_of_cycleLimits
    owner p z hz s hs (fun N => Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum profile B hB N))))
    (fun N i => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i) (p i))
    (fun N k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
      (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)
    A hlim hlinear hpair hlong
  simpa only [referenceLatticeTorusNonPairedWickWeight] using h

/-- Restricting to the non-paired connected cycle partitions preserves
the transfer-uniform fixed-order bound. -/
theorem referenceLatticeTorusNonPairedWickWeight_uniformBound
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbubble : ∀ (N : ℕ) (ω : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeTorusBubble profile B hB N ω p‖ ≤ C₀) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N χ p, ‖referenceLatticeTorusNonPairedWickWeight profile B hB N owner χ p‖ ≤ C := by
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  let I := (Finset.univ : Finset (Equiv.Perm (Fin q))).image P
  let Block (S : Setoid (Fin q)) (j : Quotient S) := {i : Fin q // Quotient.mk S i = j}
  have hB (S : Setoid (Fin q)) (j : Quotient S) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : Block S j → Bool) (p : Block S j → ℤ × ℤ),
        ‖referenceDensityGroupedCycleWeight
          (fun i => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i) (p i))
          (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
            (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)‖ ≤ C := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep j
    exact referenceLatticeGroupedCycleWeight_uniformBound_of_bubbleBound
      profile B hB (⟨i, hi⟩ : Block S j) C₀ hC₀ hbubble
  choose C hC using hB
  have hn (S : Setoid (Fin q)) : 0 ≤ ∏ j, C S j :=
    Finset.prod_nonneg fun j _ => (hC S j).1
  refine ⟨∑ S ∈ I, ∏ j, C S j, Finset.sum_nonneg (fun S _ => hn S), ?_⟩
  intro N χ p
  unfold referenceLatticeTorusNonPairedWickWeight
  dsimp only
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro S _
  split_ifs
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
      (hC S j).2 N (fun i => χ i.val) (fun i => p i.val))
  · simpa only [norm_zero] using hn S

/-- The non-paired contribution remains zero after summing the
interaction transfers with an absolutely summable Fourier potential.
The predicate selects the transfers retained at each UV cutoff. -/
theorem referenceLatticeTorusNonPairedWickTransferSum_tendsto_zero
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbubble : ∀ (N : ℕ) (ω : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeTorusBubble profile B hB N ω p‖ ≤ C₀) {m r q : ℕ}
    (owner : Fin q → Fin m ⊕ₗ Fin r) (χ : Fin q → Bool)
    (p : (Fin r → ℤ × ℤ) → Fin q → ℤ × ℤ)
    (z : (Fin r → ℤ × ℤ) → Fin m ⊕ₗ Fin r → Bool)
    (hz : ∀ t i, z t (owner i) = decide (p t i = 0))
    (s : Fin q) (hs : ∀ t, p t s ≠ 0)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun x => ‖v x‖))
    (allowed : ℕ → (Fin r → ℤ × ℤ) → Bool) :
    Tendsto (fun N => ∑' t : Fin r → ℤ × ℤ, (∏ i, v (t i)) *
      (if allowed N t then referenceLatticeTorusNonPairedWickWeight profile B hB N owner χ (p t) else 0))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := referenceLatticeTorusNonPairedWickWeight_uniformBound profile B hB C₀ hC₀ hbubble owner
  let F N t := if allowed N t then referenceLatticeTorusNonPairedWickWeight profile B hB N owner χ (p t) else 0
  have hDom N t : ‖F N t‖ ≤ C := by
    dsimp only [F]
    split_ifs
    · exact hbound N χ (p t)
    · simpa using hC
  have hLim t : Tendsto (fun N => F N t) atTop (𝓝 0) := by
    have ht := referenceLatticeTorusNonPairedWick_tendsto_zero profile B hB owner χ (p t) (z t) (hz t) s (hs t)
    rw [Metric.tendsto_nhds] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with N hN
    dsimp only [F]
    split_ifs
    · exact hN
    · simpa using hε
  simpa only [mul_zero, tsum_zero] using
    referenceDensityTransferSum_tendsto_of_uniformBound r v hv F (fun _ => 0) C hDom hLim

end TiltedIsing.Impl.RG

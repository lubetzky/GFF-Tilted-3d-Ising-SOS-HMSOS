-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroSectorConvergence
public import TiltedIsing.Impl.RG.ReferenceLatticeWickWeightBound
import TiltedIsing.Impl.RG.ReferenceDensityFourierLoopLabels

/-! # Summed zero-sector cancellation on a fixed lattice -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- A finite sum over transfer labels is the corresponding sum over all
labels with the cutoff selector inserted. -/
theorem referenceLatticeFiniteTransferSum_eq_tsum
    {A : Type*} {r : ℕ} (S : Finset A) (F : (Fin r → A) → ℂ) :
    (∑ p : Fin r → {a // a ∈ S}, F (fun i => (p i).val)) =
      ∑' p : Fin r → A, if ∀ i, p i ∈ S then F p else 0 := by
  let T := Fintype.piFinset (fun _ : Fin r => S)
  have hT (p : Fin r → A) : p ∈ T ↔ ∀ i, p i ∈ S := Fintype.mem_piFinset
  rw [tsum_eq_sum (s := T) (fun p hp => ite_eq_right (hp ∘ (hT p).mpr))]
  let he : (Fin r → {a // a ∈ S}) ≃ {p // p ∈ T} :=
    { toFun := fun p => ⟨fun i => (p i).val, (hT _).mpr fun i => (p i).property⟩
      invFun := fun p i => ⟨p.val i, (hT p.val).mp p.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_subtype (p := (· ∈ T)) T (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv he
  intro p
  have hh : ∀ i, (he p).val i ∈ S := (hT _).mp (he p).property
  rw [ite_eq_left hh]
  rfl

/-- A summable family of transfer weights may be taken through the ultraviolet
limit when every selected grouped weight contains a zero and a nonzero leg.
The cutoff-dependent selector allows restriction to the actual finite transfer set. -/
theorem referenceLatticeCarrierGroupedWickTransferSum_tendsto_zero
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {V : Type*} [Fintype V] [LinearOrder V] (degree : V → ℕ)
    (r : ℕ) (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖))
    (χ : (Fin r → ℤ × ℤ) → (x : V) → Fin (degree x) → Bool)
    (p : (Fin r → ℤ × ℤ) → (x : V) → Fin (degree x) → ℤ × ℤ)
    (z : (Fin r → ℤ × ℤ) → V → Bool)
    (hz : ∀ t x i, z t x = decide (p t x i = 0))
    (select : ℕ → (Fin r → ℤ × ℤ) → Prop) [∀ N t, Decidable (select N t)]
    (hlegs : ∀ N t, select N t → ∃ (x y : V) (i : Fin (degree x)) (j : Fin (degree y)),
      p t x i = 0 ∧ p t y j ≠ 0) :
    Tendsto (fun N => ∑' t : Fin r → ℤ × ℤ, (∏ i, v (t i)) *
      (if select N t then referenceLatticeCarrierGroupedWickWeight
        (referenceLatticeDatum profile (a • S) hB N) degree (χ t) (p t) else 0))
      atTop (𝓝 0) := by
  obtain ⟨C, hC₀, hC⟩ := referenceLatticeCarrierGroupedWickWeight_uniformBound_of_compactShape
    profile K hK hdet hvol S hS a ha hB degree
  let F N t := if select N t then referenceLatticeCarrierGroupedWickWeight
    (referenceLatticeDatum profile (a • S) hB N) degree (χ t) (p t) else 0
  have hbound (N : ℕ) (t : Fin r → ℤ × ℤ) : ‖F N t‖ ≤ C := by
    dsimp only [F]
    split_ifs
    · exact hC N (χ t) (p t)
    · simpa using hC₀
  have hlim (t : Fin r → ℤ × ℤ) : Tendsto (fun N => F N t) atTop (𝓝 0) := by
    by_cases hs : ∃ N, select N t
    · obtain ⟨N, hN⟩ := hs
      obtain ⟨x, y, i, j, hi, hj⟩ := hlegs N t hN
      have ht := referenceLatticeCarrierGroupedWickWeight_tendsto_zero profile (a • S) hB
        degree (χ t) (p t) (z t) (hz t) x y i j hi hj
      rw [Metric.tendsto_nhds] at ht ⊢
      intro ε hε
      filter_upwards [ht ε hε] with N hN
      dsimp only [F]
      split_ifs
      · exact hN
      · simpa using hε
    · have hzero : ∀ N, F N t = 0 := by
        intro N
        have hn : ¬ select N t := fun h => hs ⟨N, h⟩
        simp [F, hn]
      simp_rw [hzero]
      exact tendsto_const_nhds
  simpa [F] using referenceDensityTransferSum_tendsto_of_uniformBound r v hv F (fun _ => 0)
    C hbound hlim

end TiltedIsing.Impl.RG

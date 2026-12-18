-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedCutoffLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit

/-! # Fixed-period cutoff limits for the ordered allocated cuts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The actual ordered retained cut passes through the physical cutoff
limit with its allocation fixed. Finiteness of the incoming measures is
needed only on the cutoff tail. In particular the two-mark allocation
may give both ordered marks to the same incoming vertex. -/
theorem finiteWindowGroupedCut_cutoff_tendsto_of_allocatedWords
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (g : ℝ) (j : ℕ)
    (z₀ : ℂ) (hz₀ : ‖z₀‖ < 1/2) (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords)
    {m r : ℕ} (col : Fin m → Fin 3) (alloc : Fin m → Fin (r+1))
    (p : FiniteWindowGroupedCutIndex r) :
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let T := packet7InitialRadius D/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let K := finiteWindowGroupedCut p.1 p.2
    let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
    let keep := finiteWindowAllocationSlots alloc
    let word (Y : SelectedPlaneWords) (k : Fin (r+1)) :=
      Y (p.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.1 k).2
        (fun i => col (keep.symm ⟨k,i⟩))
    let raw (z : ℂ) (Y : SelectedPlaneWords) :=
      K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs keep
        (word Y) (fun _ => 1) ((r+1 : ℂ)⁻¹)
    Tendsto (fun N => zAt (w N) g j) atTop (𝓝 z₀) →
    (∀ᶠ N : ℕ in atTop, ∀ k, IsFiniteMeasure (word (U N) k).variation) →
    (∀ k, Tendsto (fun N => VectorMeasure.etvDist (word (U N) k) (word V k)) atTop (𝓝 0)) →
    Tendsto (fun N => VectorMeasure.etvDist (raw (zAt (w N) g j) (U N)) (raw z₀ V)) atTop (𝓝 0) := by
  classical
  intro w T K dirs keep word raw hRatio hFinite hLim
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (word V k).variation := by
    obtain ⟨N,hN,hD⟩ := (hFinite.and ((hLim k).eventually_lt_const ENNReal.zero_lt_top)).exists
    letI := hN k
    apply finiteVariation_of_etvDist_lt_top _ (word (U N) k)
    rwa [VectorMeasure.etvDist_comm]
  let U' (N : ℕ) := if ∀ k, IsFiniteMeasure (word (U N) k).variation then U N else V
  letI (N : ℕ) (k : Fin (r+1)) : IsFiniteMeasure (word (U' N) k).variation := by
    by_cases h : ∀ k, IsFiniteMeasure (word (U N) k).variation
    · simpa only [U',ite_eq_left h] using h k
    · rw [show U' N = V from ite_eq_right h]
      infer_instance
  have hAgree : U' =ᶠ[atTop] U := hFinite.mono fun N hN => ite_eq_left hN
  have h : Tendsto (fun N => VectorMeasure.etvDist (raw (zAt (w N) g j) (U' N)) (raw z₀ V))
      atTop (𝓝 0) := finiteWindowRetainedCut_etvDist_tendsto_of_cutoff_and_ratio D hL j
    (fun N => zAt (w N) g j) z₀ hz₀ hRatio K 0 dirs keep ((r+1 : ℂ)⁻¹)
    (fun N => word (U' N)) (word V) (fun k => (hLim k).congr' (hAgree.symm.mono fun N hN => by rw [hN]))
  exact h.congr' (hAgree.mono fun N hN => by rw [hN])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

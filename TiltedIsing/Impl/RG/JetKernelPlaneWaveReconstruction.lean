-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
public import TiltedIsing.Impl.RG.JetKernelSmoothLowProbe
import Mathlib.Tactic

/-! # Recovering the symbol with one summable field and plane-wave tails

Reconstruction at interior first momenta. Field
labels are selected through actual densities, and every jet is still
a derivative of the same field. This module does not change the
closed-carrier meaning of physical symbol equivalence.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A finite product of atomic spectra is the atomic joint spectrum. -/
theorem jetMeasure_pi_dirac {n : ℕ} (q : Fin n → ℂ) :
    Measure.pi (fun i => Measure.dirac (q i)) = Measure.dirac q := by
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Set.mem_univ_pi]
  by_cases h : ∀ i, q i ∈ s i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- A prescribed first probe and genuine plane waves in all other slots. -/
@[expose] noncomputable def jetPlaneWaveProbeFields {R : ℝ} {n : ℕ}
    (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℂ)
    (hq : ∀ i, ‖q i‖ ≤ R) (φ : JetLowFunction R (α 0)) :
    (i : Fin (n + 1)) → JetLowFunction R (α i) :=
  Fin.cases φ (fun i => JetLowFunction.planeWave R (α i.succ) (q i.succ) (hq i.succ))

/-- Reciprocal physical momentum is exactly the reciprocal condition
selected by the first lattice Fourier series. -/
theorem jetPhysicalCarrier_anchor_reciprocal {p : Fin 2 → ℝ × ℝ} {R : ℝ}
    {n : ℕ} (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℂ)
    (hq : JetPhysicalCarrier p R α (fun i => ((q i).re, (q i).im))) :
    InfraredReciprocalMomentum
      (-(jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
        jetRestMomentum α (fun i => q i.succ)) - jetSignedCoordinates (α 0) (q 0)) := by
  have he : ∑ i, infraredPhysicalMomenta p α
      (fun i => ((q i).re, (q i).im)) i =
      jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
        (jetSignedCoordinates (α 0) (q 0) + jetRestMomentum α (fun i => q i.succ)) := by
    simp only [infraredPhysicalMomenta, jetInfraredSignedMomentum_add,
      jetInfraredSignedMomentum_coordinates, Finset.sum_add_distrib]
    congr 1
    exact Fin.sum_univ_succ _
  have hh := jetReciprocalMomentum_neg hq.2
  rw [he] at hh
  convert hh using 1 <;> abel

/-- The complete actual form of one summable probe and plane-wave tails
is the full symbol, with the exact source factorial retained. -/
theorem JetKernel.lowForm_planeWaveProbe_eq_symbol {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℂ)
    (hq : ∀ i, ‖q i‖ ≤ R)
    (hphysical : JetPhysicalCarrier p R α (fun i => ((q i).re, (q i).im)))
    (φ : JetLowFunction R (α 0))
    (hφ : ∀ m : JetMultiIndex, Summable (fun b : ℤ × ℤ => ‖(φ.jet m).latticeValue b‖))
    (hR : 0 < R) (hRπ : R < Real.pi)
    (hK : ∀ m : Fin (n + 2) → JetMultiIndex,
      Summable (fun z : RGAnchoredPositionTuple (n + 1) =>
        ‖K.value (n + 2) (fun i => (α i, m i)) z.val‖)) :
    K.lowForm n (jetLowSelectLabels α (jetPlaneWaveProbeFields α q hq φ)) =
      (Nat.factorial (n + 2) : ℂ)⁻¹ *
        (jetLatticeFourier φ.latticeValue (jetSignedCoordinates (α 0) (q 0)) *
          K.symbol (n + 1) α (fun i => ((q i).re, (q i).im))) := by
  let Ψ := jetLowSelectLabels α (jetPlaneWaveProbeFields α q hq φ)
  have hΨ : Ψ.SummableFirst := jetLowSelectLabels_summableFirst α _ hφ
  have hm : Ψ.restMeasure α = Measure.dirac (fun i : Fin (n + 1) => q i.succ) := by
    change Measure.pi (fun i : Fin (n + 1) => Measure.dirac (q i.succ)) = _
    exact jetMeasure_pi_dirac _
  have hh := K.jetSum_sectorForm_eq_integral (n + 1) Ψ α hK hΨ
  rw [hm, integral_dirac] at hh
  have hkπ : ‖jetSignedCoordinates (α 0) (q 0)‖ ≤ Real.pi :=
    (jetSignedCoordinates_norm_le _ _).trans ((hq 0).trans hRπ.le)
  rw [K.lowSectorFourier_jetSum_eq_symbol (n + 1) Ψ α q hR hRπ hΨ hkπ
    (jetPhysicalCarrier_anchor_reciprocal α q hphysical)] at hh
  have hwords : K.lowForm n Ψ = (Nat.factorial (n + 2) : ℂ)⁻¹ *
      (∑ m : Fin (n + 2) → JetMultiIndex,
        K.sectorForm (n + 1) (fun i => (α i, m i))
          (fun b => Ψ.jetValue 0 (α 0, m 0) b)
          (fun x => ∏ i : Fin (n + 1),
            Ψ.jetValue i.succ (α i.succ, m i.succ) (x i.succ))) := by
    change K.lowForm n (jetLowSelectLabels α (jetPlaneWaveProbeFields α q hq φ)) = _
    rw [K.lowForm_selectLabels]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    unfold sectorForm
    apply tsum_congr
    intro x
    dsimp only [Ψ]
    simp only [jetLowSelectLabels_jetValue, ite_true]
    have hp := Fin.prod_univ_succ (fun i : Fin (n + 2) =>
      (((jetPlaneWaveProbeFields α q hq φ) i).jet (m i)).latticeValue (x i))
    rw [hp]
    exact (mul_assoc _ _ _).symm
  change K.lowForm n Ψ = _
  rw [hwords, hh]
  simp [Ψ, jetLowSelectLabels, jetPlaneWaveProbeFields, JetLowFunction.planeWave]

/-- Form equivalence recovers the full symbol at every physical point
whose first momentum lies strictly inside the low ball. -/
theorem JetKernel.LowEquivalent.symbol_eq_of_first_interior
    {p : Fin 2 → ℝ × ℝ} {R κ ρ s : ℝ} {K L : JetKernel p}
    (h : K.LowEquivalent R L) (hR : 0 < R) (hRπ : R < Real.pi)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℂ)
    (hq : JetPhysicalCarrier p R α (fun i => ((q i).re, (q i).im)))
    (h0 : ‖q 0‖ < R) :
    K.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) =
      L.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) := by
  have hqn : ∀ i, ‖q i‖ ≤ R := by
    intro i
    simpa only [← jetComplexCoordinates_norm, Complex.eta] using hq.1 i
  have hkπ : ‖jetSignedCoordinates (α 0) (q 0)‖ ≤ Real.pi :=
    (jetSignedCoordinates_norm_le _ _).trans ((hqn 0).trans hRπ.le)
  obtain ⟨φ, hφ, hFT⟩ := jetLow_summable_probe hR hRπ (α 0)
    (jetSignedCoordinates (α 0) (q 0))
    (by rwa [jetSignedCoordinates_euclidean_norm]) hkπ
  let Ψ := jetLowSelectLabels α (jetPlaneWaveProbeFields α q hqn φ)
  have hh := h n Ψ (jetLowSelectLabels_summableFirst α _ hφ)
  change K.lowForm n (jetLowSelectLabels α (jetPlaneWaveProbeFields α q hqn φ)) =
    L.lowForm n (jetLowSelectLabels α (jetPlaneWaveProbeFields α q hqn φ)) at hh
  rw [K.lowForm_planeWaveProbe_eq_symbol n α q hqn hq φ hφ hR hRπ
      (fun m => hK.pinned_summable hκ hρ hs n _),
    L.lowForm_planeWaveProbe_eq_symbol n α q hqn hq φ hφ hR hRπ
      (fun m => hL.pinned_summable hκ hρ hs n _), hFT, one_mul, one_mul] at hh
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n + 2))) hh

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import TiltedIsing.Impl.RG.JetKernelSymbolLowCongruence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # The summable anchor on the closed cell ball -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter MeasureTheory
open scoped Topology

private theorem latticeFourier_continuous (f : Position → ℂ)
    (hf : Summable fun x => ‖f x‖) : Continuous (jetLatticeFourier f) := by
  unfold jetLatticeFourier
  exact continuous_tsum (fun x => continuous_const.mul (by
    unfold renormalizedLatticeCharacter sourceMomentumDot rgIntegerDisplacement
    fun_prop)) hf (fun x q => by simp)

private theorem latticeFourier_zero_at_boundary {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (hR : 0 < R) (hRπ : R < Real.pi)
    (hφ : Summable fun x => ‖φ.latticeValue x‖)
    (k : Momentum) (hk : ‖k‖ ≤ Real.pi) (h : R ≤ momentumNorm k) :
    jetLatticeFourier φ.latticeValue k = 0 := by
  rcases lt_or_eq_of_le h with h | h
  · exact φ.latticeFourier_eq_zero_of_radius_lt hR hRπ hφ k hk h
  let P (t : ℝ) : Momentum := (1 + t) • k
  have hc : Continuous P := by
    unfold P
    fun_prop
  have hlim : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 k) := by
    have hz : P 0 = k := by simp [P]
    rw [← hz]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.comp nhdsWithin_le_nhds
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, jetLatticeFourier φ.latticeValue (P t) = 0 := by
    have hkπ : ‖k‖ < Real.pi := (momentumProductNorm_le k).trans_lt (h ▸ hRπ)
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hkπ)]
      with t ht ht'
    have htpos : 0 < t := ht
    apply φ.latticeFourier_eq_zero_of_radius_lt hR hRπ hφ (P t) ht'.le
    have hP : (⟨(P t).1, (P t).2⟩ : ℂ) = (1 + t) • (⟨k.1, k.2⟩ : ℂ) := by
      apply Complex.ext <;> simp [P, Complex.real_smul]
    rw [← jetComplexCoordinates_norm, hP]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + t),
      jetComplexCoordinates_norm, ← h]
    nlinarith [mul_pos htpos hR]
  exact tendsto_nhds_unique ((latticeFourier_continuous _ hφ).continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

/-- Interior equality of the conserving symbols in the first leg
determines the full low form on the closed ball. The Fourier series
of the summable anchor vanishes on its boundary. -/
theorem printedPrepared_lowForm_eq_of_interior_anchor
    {p : Fin 2 → ℝ × ℝ} {n : ℕ} {r : ℝ} {K L : JetKernel p}
    (hr : 0 < r) (hπ : r < Real.pi)
    (hK : ∀ a : Fin (n + 2) → JetLeg,
      Summable fun z : RGAnchoredPositionTuple (n + 1) => ‖K.value (n + 2) a z.val‖)
    (hL : ∀ a : Fin (n + 2) → JetLeg,
      Summable fun z : RGAnchoredPositionTuple (n + 1) => ‖L.value (n + 2) a z.val‖)
    (he : ∀ (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℂ),
      JetPhysicalCarrier p r α (fun i => ((q i).re, (q i).im)) → ‖q 0‖ < r →
        K.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) =
          L.symbol (n + 1) α (fun i => ((q i).re, (q i).im)))
    (φ : JetLowFamily r (n + 2)) (hφ : φ.SummableFirst) :
    K.lowForm n φ = L.lowForm n φ := by
  rw [K.lowForm_eq_sum_jetSectors n φ, L.lowForm_eq_sum_jetSectors n φ]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [K.jetSum_sectorForm_eq_integral (n + 1) φ α (fun m => hK _) hφ,
    L.jetSum_sectorForm_eq_integral (n + 1) φ α (fun m => hL _) hφ]
  letI spectrumFinite : ∀ i : Fin (n + 1), IsFiniteMeasure (φ i.succ (α i.succ)).spectralMeasure :=
    fun i => (φ i.succ (α i.succ)).finite
  have hs : ∀ᵐ q ∂φ.restMeasure α, ∀ i, ‖q i‖ ≤ r := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval
      (fun i : Fin (n + 1) => (φ i.succ (α i.succ)).spectralMeasure) i).ae
      (φ i.succ (α i.succ)).support
  apply integral_congr_ae
  filter_upwards [hs] with q hq
  let P := jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))
  obtain ⟨k, hkπ, hrec, hfourier⟩ :=
    jetMomentum_centralRepresentative (-(P + jetRestMomentum α q))
  by_cases hk : momentumNorm k < r
  · let qs : Fin (n + 2) → ℂ := Fin.cons (jetUnsignedCoordinates (α 0) k) q
    have hsig : jetSignedCoordinates (α 0) (qs 0) = k :=
      jetSigned_unsignedCoordinates _ _
    have hqrec : InfraredReciprocalMomentum
        (-(jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
          jetRestMomentum α (fun i => qs i.succ)) - jetSignedCoordinates (α 0) (qs 0)) := by
      simpa only [qs, Fin.cons_zero, Fin.cons_succ, jetSigned_unsignedCoordinates] using hrec
    have h0 : ‖qs 0‖ < r := by
      simpa only [qs, Fin.cons_zero, jetUnsignedCoordinates_norm] using hk
    have hh := he α qs (jetPhysicalCarrier_selectedAnchor α q k hk.le hq hrec) h0
    have hKs := K.lowSectorFourier_jetSum_eq_symbol (n + 1) φ α qs hr hπ hφ
      (hsig ▸ hkπ) hqrec
    have hLs := L.lowSectorFourier_jetSum_eq_symbol (n + 1) φ α qs hr hπ hφ
      (hsig ▸ hkπ) hqrec
    simp only [qs, Fin.cons_succ] at hKs hLs
    rw [hKs, hLs, hh]
  · apply Finset.sum_congr rfl
    intro m _
    have hz : jetLatticeFourier (fun b => φ.jetValue 0 (α 0, m 0) b)
        (-(jetWordMomentum p (fun i => (α i, m i)) + jetRestMomentum α q)) = 0 := by
      change jetLatticeFourier (fun b => φ.jetValue 0 (α 0, m 0) b)
        (-(P + jetRestMomentum α q)) = 0
      rw [hfourier]
      exact latticeFourier_zero_at_boundary ((φ 0 (α 0)).jet (m 0)) hr hπ
        (hφ (α 0, m 0)) k hkπ (le_of_not_gt hk)
    simp only [JetKernel.lowSectorFourier, hz, zero_mul]

end TiltedIsing.Impl.Reference.GMT17Printed

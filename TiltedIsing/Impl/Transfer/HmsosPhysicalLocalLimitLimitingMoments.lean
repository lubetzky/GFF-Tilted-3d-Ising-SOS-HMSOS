-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnnealedRooting
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDisplacementMoments

/-! # Assemble limiting HMSOS displacement moments from the witness theorem

§6.3.1 [`sec:hmsos-reconstruction`]. The finite-volume tail is used only at each fixed
radius, eventually within the first transverse period.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

private theorem windingOne_eventually_ge
    {n Θ₁ Θ₂ : ℕ → ℕ+} {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) (r : ℕ) :
    ∀ᶠ k in atTop, r ≤ (Θ₁ k : ℕ) := by
  have hs : ∀ᶠ k in atTop, θ₁ / 2 < ((Θ₁ k : ℕ) : ℝ) / (n k : ℕ) :=
    hw.2.1.eventually (lt_mem_nhds (by linarith : θ₁ / 2 < θ₁))
  filter_upwards [hs, hw.1.eventually_ge_atTop ⌈(r : ℝ) / (θ₁ / 2)⌉₊] with k hk hn
  have hbound : (r : ℝ) / (θ₁ / 2) ≤ (n k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hnpos : (0 : ℝ) < (n k : ℝ) := by positivity
  have hcut := (div_le_iff₀ (half_pos hθ₁)).mp hbound
  have hk' := (lt_div_iff₀ hnpos).mp hk
  have hr : (r : ℝ) ≤ (Θ₁ k : ℝ) := by nlinarith
  exact_mod_cast hr

/-- The limiting-moments node follows from the exact interacting witness
tail and the proved physical-law and annealed-witness identities. -/
theorem hmsosJointExponentialLimitingMoments_of_referenceWitnessTail
    (htail : HmsosPhysicalReferenceWitnessTail) :
    HmsosJointExponentialLimitingMomentsStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂
  let K := Set.Icc (θ₁ / 2) (θ₁ + 1) ×ˢ Set.Icc (θ₂ / 2) (θ₂ + 1)
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
    rintro p ⟨hp₁, hp₂⟩
    exact ⟨(half_pos hθ₁).trans_le hp₁.1, (half_pos hθ₂).trans_le hp₂.1⟩
  have hθ : (θ₁, θ₂) ∈ interior K := by
    unfold K
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨C,c,hC,hc,ht⟩ :=
    hmsosAnnealedDisplacementTail_of_referenceWitnessTail htail K hK
  obtain ⟨β₀,hβ₀⟩ := eventually_atTop.mp ht
  have hm (p : {p : ℝ // 0 < p}) :=
    hmsosDisplacement_moments_of_limit_tail C c p.1 hC hc p.2
  choose Cp hCp hmoment using hm
  let Cp' (p : ℝ) := if hp : 0 < p then Cp ⟨p,hp⟩ else 1
  refine ⟨max β₀ 1,C,c,c/4,Cp', by positivity, hC,hc, by positivity,
    fun p hp => by simpa only [Cp', dite_eq_left hp] using hCp ⟨p,hp⟩, ?_⟩
  intro β hβ n Θ₁ Θ₂ hw
  have hβone := (le_max_right β₀ 1).trans hβ
  have hβpos := zero_lt_one.trans_le hβone
  obtain ⟨hnorm,N,hN⟩ := hβ₀ β ((le_max_left _ _).trans hβ)
  let μ (k : ℕ) := hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)
  let b (r : ℕ) := C * Real.exp (-c * β * r) +
    C * Real.exp (-c * witnessBudget β * r)
  have hslope : ∀ᶠ k in atTop,
      (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ), ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ)) ∈ K :=
    (hw.2.1.prodMk_nhds hw.2.2).eventually (mem_interior_iff_mem_nhds.mp hθ)
  have heventual (r : ℕ) (hr : 1 ≤ r) :
      ∀ᶠ k in atTop, μ k {x | (r : ℤ) ≤ |x|} ≤ ENNReal.ofReal (b r) := by
    filter_upwards [hw.1.eventually_ge_atTop N, hslope,
      windingOne_eventually_ge hθ₁ hw r] with k hk hsk hrk
    have htail := hN (n k) (Θ₁ k) (Θ₂ k) hk hsk r hr hrk
    rw [hmsosAnnealedDisplacementMass_eq_rootMeasure β hβpos] at htail
    letI := hmsosPhysicalRootDisplacementMeasure_probability β hβpos (n k) (Θ₁ k) (Θ₂ k)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ k) _)]
    exact ENNReal.ofReal_le_ofReal htail
  have hB : 0 < witnessBudget β := by
    unfold witnessBudget witnessPowerScale
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hβpos (1/2)))
  have he (d : ℝ) (hd : 0 < d) :
      Tendsto (fun r : ℕ => C * Real.exp (-d * r)) atTop (𝓝 0) := by
    have hx : Tendsto (fun r : ℕ => -d * (r : ℝ)) atTop atBot :=
      by
        simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
          ((tendsto_const_mul_atTop_of_pos hd).2 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hx).const_mul C
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, neg_mul, add_zero] using (he (c*β) (mul_pos hc hβpos)).add
      (he (c*witnessBudget β) (mul_pos hc hB))
  refine ⟨hmsosDisplacementsTight_of_eventual_tail μ
    (fun k => hmsosPhysicalRootDisplacementMeasure_probability β hβpos _ _ _) b hb heventual, ?_⟩
  intro ν hν
  have hlim (r : ℕ) (hr : 1 ≤ r) :=
    hmsosDisplacementSubsequentialLimit_event_le μ ν hν {x | (r : ℤ) ≤ |x|}
      (b r) (heventual r hr)
  refine ⟨fun r hr => ?_, fun p hp => ?_⟩
  · have hd : 0 ≤ b r := by dsimp [b]; positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlim r hr)).trans_eq
      (ENNReal.toReal_ofReal hd)
  · simpa only [Cp', dite_eq_left hp] using hmoment ⟨p,hp⟩ β hβone ν hlim

end
end TiltedIsing.Impl.Transfer
end

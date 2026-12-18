-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthSampledNativeTrack
public import TiltedIsing.Impl.RG.DensityShortLagBirthTrackContacts
public import TiltedIsing.Impl.RG.DensityShortLagCanonicalBirth
public import TiltedIsing.Impl.RG.DensityShortLagBirthPlaneNeutral
public import TiltedIsing.Impl.RG.DensityShortLagPinnedOrdinary
import TiltedIsing.Impl.RG.RouteBReferenceBulkSupport
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonalZero
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped ENNReal Topology

/-- The restored pinned reference and the moving native birth use the same
ordinary seed, so their active and passive diagonal reads agree. -/
theorem shortLag_birthDiagonalReads_of_pinnedUV_and_ordinaryCeilings
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hSupport : 0 < support) (hs : s.val / 2 ≤ 1)
    (hUV : s.val ≤ (packet8ShortLagOrdinaryUVScaleCap ⟨support, hSupport⟩).val)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P)) {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hHistory : ∀ i (g : ℂ), ‖g‖ < r → ∀ j,
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ M * ‖g‖ ∧ ‖packet7C3ComplexQuartic D j g‖ ≤ M * ‖g‖) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
      let A := movingNativeChart (P.O i.1 i.2)
      let D := packet7C3SelectedChart P i
      ∀ (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
        (hfin : ∀ f m hf χ α, (∑' q, (((g : ℂ) /
          (packet7C3Parameters D).discriminant)^q • V f m hf χ α q).variation Set.univ) ≠ ⊤),
      V.PinnedViaUV D → (∀ j, 1 + routeBReferenceIncoming D g j ≠ 0) →
      let Q := (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A bWide g c V hfin)).toPrimitive
      ∀ (e : Fin 3) (v : Fin 2) (k : ℕ), 0 < k → ∀ n (u : Fin 2),
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor D v)
        Tendsto (fun L : ℝ => if u = v then nativeBirthColumn D g w L (k+n) k else 0)
          atTop (𝓝 (Q.unitMatrix (k+n) k (0,e) (u,u) (v,v))) := by
  obtain ⟨hB1, hExact⟩ := packet8ShortLagOrdinaryUVScaleCap_spec hUV
  obtain ⟨θ, Γ, capP, capS, hθ, hΓ, hCapP, hCapS, hRead⟩ :=
    shortLag_birthDiagonalReads_of_nativeTrackMass P
  obtain ⟨C, dBulk, hdBulk, hCS, hGram, hBulk⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P hCapS hr hM hHistory
  obtain ⟨_, dSymbol, θS, GS, capO, _, _, hdSymbol, hθS, hCapO, hSymbol⟩ :=
    shortLag_ordinarySymbol_of_uvCaps_and_ordinaryTrack P hSupport hB1 hExact hr hM hHistory hCapS
  obtain ⟨_, dSeed, _, _, hdSeed, _, hSeed⟩ :=
    (selectedOrdinaryUVSeed_exactMomentumSupport support 1 hSupport one_pos).choose_spec.2 W s b P hExact
  obtain ⟨θP, ΓP, capContact, dContact, hθP, hCapContact, hdContact, hContact⟩ :=
    shortLag_nativeBirthColumn_and_passiveContact_of_ordinaryTrack P
  obtain ⟨capN, hCapN, hNeutral⟩ := shortLag_nativeBirthTrack_neutral_of_mass P
  let a := max 1 (4 * planeRhoFloor support)
  let width := 2 * (a + 4 * Real.sqrt Γ)
  let G := max (max GS ΓP) (width ^ 2)
  let cap := min capN (min capContact (min capO capP))
  have ha : 1 ≤ a := le_max_left ..
  have hwidth : 0 < width := by dsimp [width]; positivity
  have hCap : 0 < cap := lt_min hCapN (lt_min hCapContact (lt_min hCapO hCapP))
  obtain ⟨dTrack, κ, ρ, B, hdTrack, hκ, hκCap, hρ, hG, hB, hTrack⟩ :=
    shortLag_selectedCanonicalBirth_of_rate_and_ratios P hRate G cap hCap
  have hWide {q : ℝ} (hq : q ≤ G) : 20 * Real.sqrt q ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num)).trans hG
  let activity := (1 / (8 * max θ (max θP θS))) / B
  have hActivity : 0 < activity := by positivity
  refine ⟨min (min dTrack dBulk) (min (min dSymbol dSeed) (min dContact activity)),
    lt_min (lt_min hdTrack hdBulk) (lt_min (lt_min hdSymbol hdSeed) (lt_min hdContact hActivity)), ?_⟩
  intro i g hg A D bWide c V hfin hPinned hGuard Q e v k hk n u
  have hgC : ‖(g : ℂ)‖ < min (min dTrack dBulk) (min (min dSymbol dSeed) (min dContact activity)) := by
    simpa only [Complex.norm_real] using hg
  obtain ⟨⟨hgT, hgB⟩, ⟨hgS, hgSeed⟩, hgP, hgA⟩ :=
    lt_min_iff.mp hgC |>.imp lt_min_iff.mp
      (fun h => (lt_min_iff.mp h).imp lt_min_iff.mp lt_min_iff.mp)
  have hAct : B * ‖(g : ℂ)‖ < 1 / (8 * max θ (max θP θS)) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp hgA
  have hActAt {t : ℝ} (ht : 0 < t) (ht' : t ≤ max θ (max θP θS)) :
      B * ‖(g : ℂ)‖ < 1 / (8 * t) :=
    hAct.trans_le (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ht' (by norm_num)))
  let O := bulk D (selectedOrdinaryUVEndpoint P i) (g : ℂ)
  have hBounds (j : ℕ) := hBulk i (g : ℂ) hgB j
  have hRatio (j : ℕ) : ‖nativeStepRatio D g j‖ ≤ 1/201 := (hBounds j).1
  obtain ⟨U, hOrd, hNeutralO, hTrackBirth⟩ := hTrack i (g : ℂ) hgT hRatio
  have hθO : θS * (B * ‖(g : ℂ)‖) ≤ 1/2 := by
    have h := hActAt hθS ((le_max_right ..).trans (le_max_right ..))
    have hh := (lt_div_iff₀ (show 0 < 8*θS by positivity)).mp h
    nlinarith only [hh]
  have hOrdSymbol := hSymbol i (g : ℂ) hgS κ ρ B hκ
    (hκCap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    (hWide ((le_max_left ..).trans (le_max_left ..))) hθO U hOrd hNeutralO
  have hAtBirth := hContact i (g : ℂ) κ ρ B hgP hκ
    (hκCap.trans ((min_le_right ..).trans (min_le_left ..)))
    (hWide ((le_max_right ..).trans (le_max_left ..))) hB
    (hActAt hθP ((le_max_left ..).trans (le_max_right ..))) U
    (selectedOrdinaryUVSeedWords P i g) hOrd
  have hNeutralBirth := hNeutral i (g : ℂ) κ ρ hκ.le (hκCap.trans (min_le_left ..))
    (zero_lt_one.trans_le hρ) (selectedOrdinaryUVSeedWords P i g)
    (fun j => (hRatio j).trans (by norm_num)) hNeutralO
  have hSupportSeed := (hSeed i (g : ℂ) hgSeed.le).2.2.1
  rw [← nativeStepRatio_zero_eq] at hSupportSeed
  have hρC : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_, hSharp⟩ := compactDiagonal_gramReserves hρC hGram
  let q := C.c₁ / C.cΓ
  have hq : 0 < q := div_pos C.c₁_pos C.cΓ_pos
  let x := (1/2) / q
  have hx : 0 ≤ x := div_nonneg (by norm_num) hq.le
  have hqx : q*x ≤ 1 := by
    dsimp only [x]
    rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    norm_num
  have hNorm (j : ℕ) : (O j).normAt C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_toReal (hBounds j).2.2.2.2.1.ne]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact (hBounds j).2.2.2.2.2)
  have hExactAt j := (routeB_bulk_exactMomentumSupport_of_shellBounds D
    (selectedOrdinaryUVEndpoint P i) (g : ℂ) C.κ_pos hρC hx hqx hSupportSeed hRatio hSharp
    (fun j => (hBounds j).2.2.2.1.1.2) hNorm j).1
  have hPrepared := shortLag_restoredPreparedOrdinary_eq_selectedBulk_of_pinnedUV
    P i bWide g c V hfin hPinned hGuard
  obtain ⟨hZero, hState⟩ := shortLag_restoredReference_receivingHistory A bWide g c V hfin hGuard
  have hScale (j : ℕ) : infraredScale D.shell j ≤ 1 := by
    apply (infraredScale_le_dStar D.shell j).trans
    have h := packet7W4_selectedChart_infraredScale_zero P i
    rw [infraredScale, pow_zero, div_one] at h
    exact h.trans_le hs
  have hWidthReserve : Γ ≤ (width/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [width]; linarith) 2
  have hρWidth : 2 * width ≤ ρ := by
    have h := hWide (le_max_right (max GS ΓP) (width ^ 2))
    rw [Real.sqrt_sq hwidth.le] at h
    linarith only [h, hwidth]
  have hθAct : ENNReal.ofReal θ * ENNReal.ofReal (B * ‖(g : ℂ)‖) ≤ 1/2 := by
    have h := hActAt hθ (le_max_left ..)
    have hh := (lt_div_iff₀ (show 0 < 8*θ by positivity)).mp h
    rw [← ENNReal.ofReal_mul hθ.le]
    exact (ENNReal.ofReal_le_ofReal (show θ * (B * ‖(g : ℂ)‖) ≤ 1/2 by nlinarith only [hh])).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one]
      simp)
  refine hRead i (g : ℂ) Q hZero (fun j => (hState j).1)
    (fun j => (hState j).2.2) (fun j => (hBounds j).2.1) (c₁ := C.c₁)
    C.κ_pos hCS hρC hGram O ?_ ?_ (fun j => ⟨hRatio j, hScale j⟩)
    hκ (hκCap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    ha hwidth (by dsimp [width]; linarith [Real.sqrt_nonneg Γ]) (by dsimp [width]; linarith [Real.sqrt_nonneg Γ])
    hWidthReserve hρWidth hθAct (le_max_right ..) U hOrd hOrdSymbol e v k hk ?_ ?_ ?_ ?_ ?_ n u
  · intro j
    refine ⟨?_, hPrepared j, (hState j).2.1, ?_, (hBounds j).2.2.2.2.1, (hBounds j).2.2.2.2.2⟩
    · rw [(hState j).1]
      exact (hBounds j).2.2.2.1.1.2
    · rw [(hState j).2.2]
      exact (hBounds (j+1)).2.2.1
  · exact fun j => ⟨bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g j, hExactAt j⟩
  · intro n
    exact hNeutralBirth _ _ (fun m => (hTrackBirth _ _ m).1)
      (fun m => (hTrackBirth _ _ m).2.1) n
  · exact fun n => (hAtBirth _ _ n).1
  · exact fun n => (hAtBirth _ _ n).2.1 1
  · exact fun n => (hAtBirth _ _ n).2.2.1
  · exact fun n => (hAtBirth _ _ n).2.2.2

end TiltedIsing.Impl.Reference.Packet7R1

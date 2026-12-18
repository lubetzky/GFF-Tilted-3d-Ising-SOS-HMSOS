-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRescaledBasisGerm
public import TiltedIsing.Impl.RG.UVPositiveBasisPeriod
public import TiltedIsing.Impl.RG.UVScalarBasisPeriod
public import TiltedIsing.Impl.RG.UVPureCouplingPeriod
import all TiltedIsing.Impl.RG.UVPhysicalCommonBall

public import TiltedIsing.Impl.RG.UVJointGermOfBasisWords
public import TiltedIsing.Impl.RG.UVScalarBasisControl
import TiltedIsing.Impl.RG.UVProjectedOrderSupport
import TiltedIsing.Impl.RG.UVPureCouplingSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # The physical fixed-period UV germ of finitely many labelled modes -/

public section

open Filter Topology
open scoped NNReal ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The finite weight stays nonzero and its centred scalar and retained positive-field
coordinates have convergent cutoff series after one positive source rescaling. -/
@[expose] def Packet9UVPhysicalRescaledBallAt
    (D : AdaptedInfraredCutoffData) (L : ℝ) {m : ℕ} (w : Fin m → ℤˣ)
    (n : Fin m → ℤ × ℤ) (R : ℝ≥0) : Prop :=
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let E := ℂ × (Fin m → ℂ)
  let J := fun (i : Fin m) => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
  ∃ δ > (0 : ℝ), ∃ B : Finset (Fin (4 * irDim c L)) → ℕ → ℝ≥0,
    let W (N : ℤ) (z : E) := gmt20SignedUVWeight P packet7C3UVProfile c
      packet7Gaussian z.1 J L N ((δ : ℂ) • z.2)
    (∀ᶠ N : ℤ in atTop, ∀ z ∈ Metric.eball 0 (R : ℝ≥0∞), scalarPart (W N z) ≠ 0) ∧
    ∀ S, Summable (fun j => B S j * R^j) ∧
      let raw (N : ℤ) (z : E) := if S = ∅ then
        Complex.log (scalarPart (W N z) / scalarPart (W N (z.1, 0)))
        else (basis _).coord S (logNormalized (W N z))
      ∃ (uN : ℤ → FormalMultilinearSeries ℂ E ℂ) (u : FormalMultilinearSeries ℂ E ℂ),
        (∀ᶠ N in atTop, ∀ j, ‖uN N j‖₊ ≤ B S j) ∧
        (∀ j, Tendsto (fun N => uN N j) atTop (𝓝 (u j))) ∧
        (∀ᶠ N in atTop, HasFPowerSeriesOnBall (raw N) (uN N) 0 R) ∧
        HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) u 0 R

/-- A single coupling radius serves every admissible period and finite list of
labelled transfers, after choosing the positive source rescaling. -/
theorem packet9UV_physicalRescaledBall_uniformInPeriod
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D/2)*L →
      ∀ {m : ℕ} (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w n R := by
  classical
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  obtain ⟨Apos, hApos, Hpos⟩ := packet9UV_positiveBasisControl_uniformInPeriod D hs ε hε hsmall
  obtain ⟨Ascalar, hAscalar, Hscalar⟩ :=
    packet9UV_scalarBasisControl_uniformInPeriod D hs top ε hε hsmall
  obtain ⟨Rvac, hRvac, Hvac⟩ := packet9UV_pureCouplingSeries_uniformInPeriod D hs ε hε hsmall
  let G : ℝ := max Apos Ascalar
  have hG : 0 < G := hApos.trans_le (le_max_left _ _)
  let R₁ : ℝ≥0 := Real.toNNReal (4*G)⁻¹
  let R := min Rvac R₁
  have hR : 0 < R := lt_min hRvac (Real.toNNReal_pos.mpr (by positivity))
  have hGR : 2 * G * (R : ℝ) ≤ 1/2 := by
    have h : (R : ℝ) ≤ (4*G)⁻¹ := by
      have := (show (R : ℝ) ≤ (R₁ : ℝ) by exact_mod_cast min_le_right Rvac R₁)
      simpa only [R₁, Real.coe_toNNReal _ (by positivity : 0 ≤ (4*G)⁻¹)] using this
    calc
      2 * G * (R : ℝ) ≤ 2 * G * (4 * G)⁻¹ := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1/2 := by field_simp [hG.ne'] <;> norm_num
  refine ⟨R, hR, ?_⟩
  intro L hL hT₁ m w n
  unfold Packet9UVPhysicalRescaledBallAt
  intro c P E J
  let : Fact (0 < (packet7InitialRadius D / 2)*L) := ⟨mul_pos hs hL⟩
  let N (M : ℕ) : ℤ := (M : ℤ)+k+1
  have hCut : ∀ᶠ M : ℕ in atTop, c ≤ gmt20NativeUVRadius (N M) := by
    have hb : (0 : ℝ) < 2^(k+2) := by positivity
    have h := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      hb).eventually_ge_atTop c
    refine h.mono fun M hM => ?_
    unfold gmt20NativeUVRadius N
    rw [show (M : ℤ)+k+1+1 = (M : ℤ)+(k+2) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    exact hM
  let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod 0
  let coeff (M : ℕ) (S : Finset (Fin (4*irDim c L))) (l : ℕ) (z : E) :=
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius (N M)) c L
      (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L (N M))
        (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L (N M) +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L (N M) J z.2)) l))
  let center (S : Finset (Fin (4*irDim c L)))
      (p : ℕ → FormalMultilinearSeries ℂ E ℂ) (M l : ℕ) :=
    p M l - if S = ∅ then (p M l).compContinuousLinearMap (fun _ => drop) else 0
  have hConstruct (S : Finset (Fin (4*irDim c L))) :
      ∃ p : ℕ → FormalMultilinearSeries ℂ E ℂ,
        (∀ M l z, p M l (fun _ => z) = coeff M S l z) ∧
        (∃ C ≥ (0 : ℝ), ∀ᶠ M : ℕ in atTop,
          ∀ l (i : Fin l → Unit ⊕ Fin m), ‖center S p M l (packet9UV_jointBasis m ∘ i)‖ ≤ C*G^l) ∧
        ∀ l (i : Fin l → Unit ⊕ Fin m), ∃ z : ℂ,
          Tendsto (fun M => center S p M l (packet9UV_jointBasis m ∘ i)) atTop (𝓝 z) := by
    by_cases hS : S = ∅
    · subst S
      obtain ⟨p, hD, ⟨C, hC, hb⟩, hc⟩ := Hscalar hL k hk hT₁ (htop L hL) w n
      have hRate : Ascalar ≤ G := le_max_right _ _
      have hb' : ∀ᶠ M : ℕ in atTop, ∀ l (i : Fin l → Unit ⊕ Fin m),
          ‖center ∅ p M l (packet9UV_jointBasis m ∘ i)‖ ≤ C*G^l := by
        filter_upwards [hb] with M hM l i
        exact (hM l i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hAscalar.le hRate l) hC)
      exact ⟨p, hD, ⟨C, hC, hb'⟩, hc⟩
    by_cases hzero : Odd S.card ∨ ¬ ∀ i ∈ S, InPhiBlock i
    · refine ⟨fun _ => 0, fun M l z => ?_, ⟨0, le_rfl, ?_⟩, fun l i => ?_⟩
      · change 0 = coeff M S l z
        exact (packet9UV_projectedOrder_eq_zero_of_odd_or_outsidePhi D L (N M) J z l S hzero).symm
      · exact Eventually.of_forall fun M l i => by simp [center, hS]
      · exact ⟨0, by simpa [center, hS] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))⟩
    have hPhi : ∀ i ∈ S, InPhiBlock i := not_not.mp (not_or.mp hzero).2
    have hEven : Even S.card := (Nat.even_or_odd S.card).resolve_right (not_or.mp hzero).1
    have hPos : 2 ≤ S.card := by
      obtain ⟨a, ha⟩ := hEven
      have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      omega
    obtain ⟨u, v, hcard, hv, hev⟩ := phiWord_of_support S hPhi
    obtain ⟨p, hD, ⟨C, hC, hb⟩, hc⟩ := Hpos hL k hk hT₁ top (htop L hL) hCut
      w n u (hcard.symm ▸ hEven) (hcard.symm ▸ hPos) v hv
    have hRate : Apos ≤ G := le_max_left _ _
    have hb' : ∀ᶠ M : ℕ in atTop, ∀ l (i : Fin l → Unit ⊕ Fin m),
        ‖center S p M l (packet9UV_jointBasis m ∘ i)‖ ≤ C*G^l := by
      filter_upwards [hb] with M hM l i
      simp only [center, ite_eq_right hS, sub_zero]
      exact (hM l i).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hApos.le hRate l) hC)
    refine ⟨p, ?_, ⟨C, hC, hb'⟩, by simpa only [center, ite_eq_right hS, sub_zero] using hc⟩
    intro M l z
    unfold coeff
    rw [← hev]
    exact hD M l z
  choose p hDiag hBound hConv using hConstruct
  choose C hC hNorm using hBound
  let C₁ : ℝ := ∑ S, C S
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun S _ => hC S
  have hAll : ∀ᶠ M : ℕ in atTop,
      ∀ S l i, ‖center S (p S) M l (packet9UV_jointBasis m ∘ i)‖ ≤ C₁*G^l :=
    (eventually_all.mpr hNorm).mono fun M h S l i => (h S l i).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ S)) (by positivity))
  let M (N' : ℤ) := (N'-k-1).toNat
  have hAtTop : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun j => ?_
    refine ⟨(j : ℤ)+k+1, fun t ht => ?_⟩
    change j ≤ (t-k-1).toNat
    omega
  have hShift : ∀ᶠ N' : ℤ in atTop, N (M N') = N' ∧ 1 ≤ M N' := by
    filter_upwards [eventually_ge_atTop (k+2)] with N' hN'
    dsimp [N, M]
    omega
  let pN (N' : ℤ) (S : Finset (Fin (4*irDim c L))) := p S (M N')
  have hCenterEq (N' : ℤ) (S : Finset (Fin (4 * irDim c L))) (l : ℕ) :
      (pN N' S l - if S = ∅ then (pN N' ∅ l).compContinuousLinearMap (fun _ => drop) else 0) =
        center S (p S) (M N') l := by
    by_cases h : S = ∅
    · subst S
      rfl
    · simp only [center, pN, ite_eq_right h]
  refine packet9UV_rescaledBasisGerm_of_bounds D L J C₁ G hC₁ hG hR hGR pN ?_ ?_ ?_ ?_
  · filter_upwards [hAtTop.eventually hAll] with N' hn S l i
    change ‖(pN N' S l - if S = ∅ then (pN N' ∅ l).compContinuousLinearMap (fun _ => drop)
      else 0) (packet9UV_jointBasis m ∘ i)‖ ≤ _
    rw [hCenterEq]
    exact hn S l i
  · intro S l i
    obtain ⟨z, hz⟩ := hConv S l i
    refine ⟨z, ?_⟩
    change Tendsto (fun N' => (pN N' S l - if S = ∅ then
      (pN N' ∅ l).compContinuousLinearMap (fun _ => drop) else 0)
        (packet9UV_jointBasis m ∘ i)) atTop (𝓝 z)
    simp_rw [hCenterEq]
    exact hz.comp hAtTop

  · refine hShift.mono fun N' h => ?_
    refine (Hvac hL hT₁ k hk top (htop L hL) m (M N') h.2 (pN N' ∅) ?_).of_nonneg_of_le
      (fun _ => by positivity) fun l => ?_
    · intro l g
      simpa only [coeff, scalarPart, gmt20SignedUVSourceTerm_zero, add_zero] using
        hDiag ∅ (M N') l ((g : ℂ), 0)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast min_le_left Rvac R₁) _)
        (norm_nonneg _)
  · filter_upwards [hShift] with N' h S l z
    have hD := hDiag S (M N') l z
    dsimp only [coeff] at hD
    rw [h.1] at hD
    exact hD

end TiltedIsing.Impl.RG.Weak51

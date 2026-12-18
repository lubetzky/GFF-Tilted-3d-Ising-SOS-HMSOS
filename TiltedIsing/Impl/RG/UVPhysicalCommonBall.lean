-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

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

private theorem phiWord_of_support {c L : ℝ}
    (S : Finset (Fin (4*irDim c L))) (hPhi : ∀ i ∈ S, InPhiBlock i) :
    ∃ (u : Finset (Fin (2*irDim c L))) (v : Fin u.card → IRPair c L × Bool),
      u.card = S.card ∧ Function.Injective v ∧
        (Finset.univ.image (fun i => phiIdx (irEquiv c L (v i).1) (v i).2)) = S := by
  classical
  let u := Finset.univ.filter (fun j : Fin (2*irDim c L) => phiEmb _ j ∈ S)
  have hMap : u.map (phiEmb _) = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      let j : Fin (2*irDim c L) := ⟨i.val, hPhi i hi⟩
      have h : phiEmb _ j = i := Fin.ext rfl
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.symm ▸ hi⟩, h⟩
  have hcard : S.card = u.card := (congrArg Finset.card hMap).symm.trans (Finset.card_map _)
  have hChoice (i : Fin u.card) :
      ∃ v : IRPair c L × Bool, phiIdx (irEquiv c L v.1) v.2 = S.orderEmbOfFin hcard i := by
    let j := S.orderEmbOfFin hcard i
    have hj := hPhi j (Finset.orderEmbOfFin_mem S hcard i)
    obtain ⟨a, p, ha⟩ | ⟨a, p, ha⟩ := gen_cases j
    · exact ⟨((irEquiv c L).symm a, p), by rw [Equiv.apply_symm_apply, ← ha]⟩
    · change j.val < 2*irDim c L at hj
      rw [ha] at hj
      exfalso
      cases p <;> simp [xiIdx] at hj <;> omega
  choose v hv using hChoice
  refine ⟨u, v, hcard.symm, fun i j h => ?_, ?_⟩
  · apply (S.orderEmbOfFin hcard).injective
    rw [← hv i, ← hv j, h]
  · ext i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩
      rw [hv]
      exact Finset.orderEmbOfFin_mem S hcard j
    · intro hi
      have hr : i ∈ Set.range (S.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      obtain ⟨j, hj⟩ := hr
      exact ⟨j, Finset.mem_univ _, (hv j).trans hj⟩

/-- At one fixed admissible period, a finite list of physical plane-wave
sources has a common joint UV ball with the coupling. It carries the
actual vacuum ratio logarithm and all retained positive-field
coordinates, with the UV limit taken before the source derivatives. -/
theorem packet9UV_physicalCommonBall_planeWaves
    {m : ℕ} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ) :
    let E := ℂ × (Fin m → ℂ)
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let Z N (z : E) := scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c
      packet7Gaussian z.1 J L N z.2)
    let raw N S g t := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N t))
    ∃ R : ℝ≥0, 0 < R ∧
      (∀ᶠ N : ℤ in atTop, ∀ z : E, z ∈ Metric.eball 0 (R : ℝ≥0∞) → Z N z ≠ 0) ∧
      (∃ p : FormalMultilinearSeries ℂ E ℂ,
        HasFPowerSeriesOnBall (fun z : E => limUnder (atTop : Filter ℤ)
          (fun N => Complex.log (Z N z / Z N (z.1,0)))) p 0 R) ∧
      ∀ S : Finset (Fin (4 * irDim c L)), S.Nonempty →
        let F g t := limUnder (atTop : Filter ℤ) (fun N => raw N S g t)
        ∃ p : FormalMultilinearSeries ℂ E ℂ,
          HasFPowerSeriesOnBall (fun z : E => F z.1 z.2) p 0 R ∧
          ∀ r, Tendsto (fun N => taylorV2 r (raw N S)) atTop (𝓝 (taylorV2 r F)) := by
  classical
  intro E c P J Z raw
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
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
        (∃ C ≥ (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ M : ℕ in atTop,
          ∀ l (i : Fin l → Unit ⊕ Fin m), ‖center S p M l (packet9UV_jointBasis m ∘ i)‖ ≤ C*A^l) ∧
        ∀ l (i : Fin l → Unit ⊕ Fin m), ∃ z : ℂ,
          Tendsto (fun M => center S p M l (packet9UV_jointBasis m ∘ i)) atTop (𝓝 z) := by
    by_cases hS : S = ∅
    · subst S
      obtain ⟨p, hD, hb, hc⟩ := packet9UV_scalarBasisControl_of_selectedBand D hL k hs hk hT₁ top
        (htop L hL) ε hε hsmall w n
      exact ⟨p, hD, by simpa only [center, if_true] using hb,
        by simpa only [center, if_true] using hc⟩
    by_cases hzero : Odd S.card ∨ ¬ ∀ i ∈ S, InPhiBlock i
    · refine ⟨fun _ => 0, fun M l z => ?_, ⟨0, le_rfl, 1, zero_lt_one, ?_⟩, fun l i => ?_⟩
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
    obtain ⟨p, hD, hb, hc⟩ := packet9UV_positiveBasisControl_of_selectedBand D hL k hs hk hT₁ top
      (htop L hL) hCut ε hε hsmall w n u (hcard.symm ▸ hEven) (hcard.symm ▸ hPos) v hv
    refine ⟨p, ?_, by simpa only [center, if_neg hS, sub_zero] using hb,
      by simpa only [center, if_neg hS, sub_zero] using hc⟩
    intro M l z
    unfold coeff
    rw [← hev]
    exact hD M l z
  choose p hDiag hBound hConv using hConstruct
  choose C hC A hA hNorm using hBound
  let C₁ : ℝ := ∑ S, C S
  let A₁ : ℝ := 1 + ∑ S, A S
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun S _ => hC S
  have hA₁ : 0 < A₁ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun S _ => (hA S).le)
  have hAS (S : Finset (Fin (4 * irDim c L))) : A S ≤ A₁ := by
    exact (Finset.single_le_sum (f := A) (fun j _ => (hA j).le) (Finset.mem_univ S)).trans
      (le_add_of_nonneg_left zero_lt_one.le)
  have hAll : ∀ᶠ M : ℕ in atTop,
      ∀ S l i, ‖center S (p S) M l (packet9UV_jointBasis m ∘ i)‖ ≤ C₁*A₁^l :=
    (eventually_all.mpr hNorm).mono fun M h S l i => (h S l i).trans
      (mul_le_mul
        (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ S))
        (pow_le_pow_left₀ (hA S).le (hAS S) _)
        (pow_nonneg (hA S).le _) hC₁)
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
    · simp only [center, pN, if_neg h]
  refine packet9UV_physicalJointGerm_of_basisWords D L (packet9UV_jointBasis m) J
    C₁ A₁ hC₁ hA₁ pN ?_ ?_ ?_ ?_
  · obtain ⟨R, hR, H⟩ := packet9UV_pureCouplingSeries_summable_of_selectedBand D hL k hs hk hT₁
      top (htop L hL) ε hε hsmall (m := m)
    refine ⟨R, hR, hShift.mono fun N' h => ?_⟩
    exact H (M N') h.2 (pN N' ∅) fun l g => by
      simpa only [coeff, scalarPart, gmt20SignedUVSourceTerm_zero, add_zero] using
        hDiag ∅ (M N') l ((g : ℂ), 0)
  · filter_upwards [hShift] with N' h S l z
    have hD := hDiag S (M N') l z
    dsimp only [coeff] at hD
    rw [h.1] at hD
    exact hD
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

end TiltedIsing.Impl.RG.Weak51

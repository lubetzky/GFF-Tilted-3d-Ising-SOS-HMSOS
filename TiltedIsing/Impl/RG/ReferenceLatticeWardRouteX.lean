-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardChainLimit
public import TiltedIsing.Impl.RG.ReferenceLatticeWardRouteXVacuum
public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroSeriesBound
import TiltedIsing.Impl.RG.SharpTwoEdgeWardDecay
import Mathlib.Tactic

/-! # Route X at fixed volume on the general period lattice -/

public section

open Classical PowerSeries Filter Topology Metric TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

open PowerSeriesEval ReferenceLatticePowerSeriesEval

/-- Once the limiting vacuum is zero-free, the finite vacuum is eventually bounded
below on every smaller closed disc. -/
theorem referenceLatticeWardVacuum_eventually_norm_ge_of_zeroFree
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    {γ M a R s : ℝ} (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (hs : 0 < s) (hsR : s < R) (hRγ : R < γ)
    (φ : ℕ → ℂ)
    (hφ : ∀ n, Tendsto (fun N => coeff n (referenceLatticeWardVacuumSeries P χ B hB N))
      atTop (𝓝 (φ n)))
    (hzero : ∀ g : ℂ, ‖g‖ < R → ∑' n, φ n * g ^ n ≠ 0) :
    TendstoUniformlyOn (fun N g => ∑' n, coeff n
      (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ n)
      (fun g => ∑' n, φ n * g ^ n) atTop (closedBall 0 s) ∧
    ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ g : ℂ, ‖g‖ ≤ s →
      δ ≤ ‖∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ n‖ := by
  let W := referenceLatticeWardVacuumSeries P χ B hB
  have hunif := tendstoUniformlyOn_tsum_coeff (f := W) hs.le hsR
    (fun N n => referenceLatticeWardVacuumSeries_coeff_bound_of_analyticBound hU
      (hs.trans hsR) hRγ N n) hφ
  refine ⟨hunif, ?_⟩
  have hcontN (N : ℕ) : Continuous (fun g : ℂ => ∑' n, coeff n (W N) * g ^ n) := by
    have hsum (g : ℂ) : ∑' n, coeff n (W N) * g ^ n =
        ∑ n ∈ Finset.range (referenceLatticeCarrierWardExpDegree (referenceLatticeDatum χ B hB N)),
          coeff n (W N) * g ^ n :=
      tsum_eq_sum fun n hn => by
        rw [referenceLatticeWardMomentSeries_coeff_eq_zero P χ B hB N _ _ n
          (by simpa using hn), zero_mul]
    simp_rw [hsum]
    fun_prop
  have hcont := hunif.continuousOn (Eventually.of_forall fun N => (hcontN N).continuousOn).frequently
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : ℂ) s).exists_isMinOn
    (nonempty_closedBall.2 hs.le) hcont.norm
  let d := ‖∑' n, φ n * z ^ n‖
  have hd : 0 < d := norm_pos_iff.mpr (hzero z ((mem_closedBall_zero_iff.mp hz).trans_lt hsR))
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (d / 2) (half_pos hd)] with N hN g hg
  have hmem := mem_closedBall_zero_iff.mpr hg
  have hdist := hN g hmem
  have hm : d ≤ ‖∑' n, φ n * g ^ n‖ := isMinOn_iff.mp hmin g hmem
  have ht := norm_sub_norm_le (∑' n, φ n * g ^ n) (∑' n, coeff n (W N) * g ^ n)
  rw [dist_eq_norm] at hdist
  change d / 2 ≤ ‖∑' n, coeff n (W N) * g ^ n‖
  linarith

/-- The actual volume-normalized connected mixed insertion in the source model. -/
@[expose] noncomputable def referenceLatticeWardCutoffTransfer
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (k : ℤ × ℤ) (ω : Bool) : ℂ :=
  let D := referenceLatticeDatum χ B hB N
  let W := referenceLatticeGMT20WardInsertion P χ B hB N
  let X := referenceLatticeCarrierSourceInsertion D (referenceLatticeWardTransferSources k ω 0)
  let Y := referenceLatticeCarrierSourceInsertion D (referenceLatticeWardTransferSources k ω 1)
  D.volume * (W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2)

/-- Absolute convergence of the vacuum reciprocal identifies the actual connected
insertion with the sum of its Taylor series. -/
theorem referenceLatticeWardCutoffTransfer_hasSum_of_inverse
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (k : ℤ × ℤ) (ω : Bool)
    (hInv : AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹ (P.bareQuartic : ℂ)) :
    referenceLatticeGMT20WardInsertion P χ B hB N 1 ≠ 0 ∧
    HasSum (fun r => referenceLatticeWardTransferCoefficient P χ B hB N k ω r *
      (P.bareQuartic : ℂ) ^ r) (referenceLatticeWardCutoffTransfer P χ B hB N k ω) := by
  let D := referenceLatticeDatum χ B hB N
  let J := referenceLatticeWardTransferSources k ω
  have heq : referenceLatticeWardMomentSeries P χ B hB N J ∅ =
      referenceLatticeWardVacuumSeries P χ B hB N :=
    referenceLatticeCarrierWardTwoSourceSeries_empty P D _ _ _ J _
  have h := referenceLatticeCarrierWardConnected_hasSum_of_inverse P D
    (referenceLatticePeriodicMomentum B) (referenceLatticeVolume B)
    (referenceLatticeVolume_pos B hB).ne' J (by
      change AbsConv (referenceLatticeWardMomentSeries P χ B hB N J ∅)⁻¹ _
      rwa [heq])
  refine ⟨h.1, ?_⟩
  unfold referenceLatticeWardCutoffTransfer referenceLatticeGMT20WardInsertion
  refine (h.2.mul_left D.volume).congr_fun fun r => ?_
  simp only [referenceLatticeWardTransferCoefficient, mul_assoc]
  rfl

/-- Evaluating the vacuum series at the actual bare coupling gives the Ward partition. -/
theorem referenceLatticeWardVacuumSeries_tsum_eq_insertion
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) :
    ∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * (P.bareQuartic : ℂ) ^ n =
        referenceLatticeGMT20WardInsertion P χ B hB N 1 := by
  let D := referenceLatticeDatum χ B hB N
  let pm := referenceLatticePeriodicMomentum B
  let vol := referenceLatticeVolume B
  let hvol := (referenceLatticeVolume_pos B hB).ne'
  have h := (referenceLatticeCarrierWardTwoSourceSeries_hasSum P D pm vol hvol
    (fun _ => ∅) ∅).2
  simp only [Finset.prod_empty, Subalgebra.coe_one] at h
  change HasSum (fun n => coeff n (referenceLatticeWardVacuumSeries P χ B hB N) *
    (P.bareQuartic : ℂ) ^ n) (referenceLatticeGMT20WardInsertion P χ B hB N 1) at h
  exact h.tsum_eq

/-- A positive lower bound on the finite vacuum yields absolute convergence of its reciprocal. -/
private theorem referenceLatticeWardVacuum_eventually_absConv_of_lowerBound
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    {δ s : ℝ} (hδ : 0 < δ) (hg : ‖(P.bareQuartic : ℂ)‖ < s)
    (hlow : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ ≤ s →
      δ ≤ ‖∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * z ^ n‖) :
    ∀ᶠ N in atTop, AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹
      (P.bareQuartic : ℂ) := by
  have hNzero : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ < s →
      ∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * z ^ n ≠ 0 := by
    filter_upwards [hlow] with N hN z hz hzero
    have h := hN z hz.le
    rw [hzero, norm_zero] at h
    exact hδ.not_ge h
  filter_upwards [hNzero] with N hN
  have hfin := referenceLatticeWardMomentSeries_coeff_eq_zero P χ B hB N (fun _ => ∅) ∅
  apply absConv_inv_of_polynomial_of_zeroFree
    (referenceLatticeWardVacuumSeries_constantCoeff P χ B hB N) _ hfin s _ (P.bareQuartic : ℂ) hg
  intro z hz
  have heq : (∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * z ^ n) =
      ∑ n ∈ Finset.range (referenceLatticeCarrierWardExpDegree (referenceLatticeDatum χ B hB N)),
        coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * z ^ n :=
    tsum_eq_sum fun n hn => by rw [hfin n (by simpa using hn), zero_mul]
  rw [← heq]
  exact hN z hz

/-- The fixed-volume vacuum lower bound and (U) give a summable transfer envelope. -/
private theorem referenceLatticeWardTransfer_eventually_envelope_of_lowerBound
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    {γ M a ε s δ : ℝ} (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (ha : 0 < a) (hε : 0 < ε) (hεγ : ε < γ) (hεs : ε < s) (hδ : 0 < δ)
    (hlow : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ ≤ s →
      δ ≤ ‖∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * z ^ n‖) :
    ∃ A : (ℤ × ℤ) → ℝ, Summable A ∧ ∀ᶠ N in atTop, ∀ k ω r,
      ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * ε ^ r ≤ A k := by
  let A := fun k : ℤ × ℤ => referenceLatticeVolume B * (M / δ) *
    Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))
  have hsum : Summable A := by
    have h := summable_exp_neg_mul_abs_add (c := 2 * a) (by positivity)
      (referenceLatticeVolume B * (M / δ))
    simpa only [show 2 * a / 2 = a by ring] using h
  refine ⟨A, hsum, ?_⟩
  filter_upwards [hlow] with N hlowN k ω r
  have hzeroN (z : ℂ) (hz : ‖z‖ < s) :
      ∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * z ^ n ≠ 0 := by
    intro hz'
    have h := hlowN z hz.le
    rw [hz', norm_zero] at h
    exact hδ.not_ge h
  have h := referenceLatticeWardTransferCoefficient_norm_mul_pow_le_of_circle_of_gaussianWidth P hP χ B hB
    N k ω hε hεs hδ hzeroN
    (fun z hz => (hU N z (hz ▸ hεγ)).2 k ω)
    (fun z hz => hlowN z (hz ▸ hεs.le)) r
  exact h.trans (le_of_eq (by dsimp [A]; ring))

private theorem referenceLatticeWardFixedVolume_vacuum_of_limits
    (P : GMT20WardTorusParameters) {width : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P width) (hwidth : 0 < width)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    {γ M a C c R ε s : ℝ} (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (ha : 0 < a) (hC : 0 ≤ C) (hc : 0 ≤ c) (hR : 0 < R) (hRγ : R < γ)
    (hRc : R * c ≤ 1 / 2) (hε : 0 < ε) (hεs : ε < s) (hsR : s < R)
    (hg : ‖(P.bareQuartic : ℂ)‖ < ε)
    (b : Bool → (ℤ × ℤ) → ℕ → ℂ)
    (hb : ∀ ω k r, Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ B hB N k ω r)
      atTop (𝓝 (b ω k r)))
    (hbB : ∀ ω k r, ‖b ω k r‖ ≤ C * c ^ r) :
    ∃ A : (ℤ × ℤ) → ℝ, ∃ w : ℂ,
      Summable A ∧ w ≠ 0 ∧
      (∀ᶠ N in atTop, AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹
        (P.bareQuartic : ℂ)) ∧
      Tendsto (fun N => (referenceLatticeGMT20WardInsertion P χ B hB N 1)⁻¹)
        atTop (𝓝 w⁻¹) ∧
      (∀ᶠ N in atTop, ∀ k ω r,
        ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * ε ^ r ≤ A k) := by
  obtain ⟨φ, hφ, _, hφzero⟩ := referenceLatticeWardPartition_limit_zeroFree_of_transferLimits_of_gaussianWidth
    P hP hwidth χ B hB hU ha.le hC hc hR hRγ (hRc.trans_lt (by norm_num))
    (b false) (hb false) (hbB false)
  obtain ⟨hu, δ, hδ, hlow⟩ := referenceLatticeWardVacuum_eventually_norm_ge_of_zeroFree
    P χ B hB hU (hε.trans hεs) hsR hRγ φ hφ hφzero
  let g : ℂ := P.bareQuartic
  let w := ∑' n, φ n * g ^ n
  have hw : w ≠ 0 := hφzero g (hg.trans (hεs.trans hsR))
  have hInv := referenceLatticeWardVacuum_eventually_absConv_of_lowerBound P χ B hB
    hδ (hg.trans hεs) hlow
  have hWinv : Tendsto (fun N => (referenceLatticeGMT20WardInsertion P χ B hB N 1)⁻¹)
      atTop (𝓝 w⁻¹) := by
    have ht := hu.tendsto_at (mem_closedBall_zero_iff.mpr (hg.trans hεs).le)
    refine (ht.inv₀ hw).congr fun N => ?_
    exact congrArg Inv.inv (referenceLatticeWardVacuumSeries_tsum_eq_insertion P χ B hB N)
  obtain ⟨A, hsum, hA⟩ := referenceLatticeWardTransfer_eventually_envelope_of_lowerBound
    P hP χ B hB hU ha hε (hεs.trans (hsR.trans hRγ)) hεs hδ hlow
  exact ⟨A, w, hsum, hw, hInv, hWinv, hA⟩

/-- A fixed-volume Cauchy envelope and the coefficient limits give the evaluated
transfer by dominated convergence in the interaction order. -/
theorem referenceLatticeWardCutoffTransfer_tendsto_of_coefficientBound
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ℤ × ℤ) (ω : Bool) (b : ℕ → ℂ) {ε A : ℝ} (hε : 0 < ε)
    (hg : ‖(P.bareQuartic : ℂ)‖ < ε)
    (hInv : ∀ᶠ N in atTop, AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹
      (P.bareQuartic : ℂ))
    (hA : ∀ᶠ N in atTop, ∀ r,
      ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * ε ^ r ≤ A)
    (hb : ∀ r, Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ B hB N k ω r)
      atTop (𝓝 (b r))) :
    Tendsto (fun N => referenceLatticeWardCutoffTransfer P χ B hB N k ω)
      atTop (𝓝 (∑' r, b r * (P.bareQuartic : ℂ) ^ r)) := by
  let g : ℂ := P.bareQuartic
  let q := ‖g‖ / ε
  have hq : 0 ≤ q := div_nonneg (norm_nonneg _) hε.le
  have hq1 : q < 1 := (div_lt_one hε).2 hg
  have hsum := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hq hq1).mul_left A)
    (fun r => (hb r).mul_const (g ^ r)) (by
      filter_upwards [hA] with N hN r
      rw [norm_mul, norm_pow, show q ^ r = ‖g‖ ^ r / ε ^ r from div_pow _ _ _]
      calc
        _ = (‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * ε ^ r) *
              (‖g‖ ^ r / ε ^ r) := by field_simp
        _ ≤ A * (‖g‖ ^ r / ε ^ r) :=
          mul_le_mul_of_nonneg_right (hN r) (by positivity))
  refine hsum.congr' ?_
  filter_upwards [hInv] with N hN
  exact (referenceLatticeWardCutoffTransfer_hasSum_of_inverse P χ B hB N k ω hN).2.tsum_eq

/-- Statement (At each fixed torus of the compact unit-area shape family and physical area at least one,
the coupling threshold is common. The reciprocal vacuum series eventually converges absolutely
and the evaluated reciprocal tends to a nonzero limiting inverse. The transfer envelope is
summable at each fixed torus and bounds all orders, labels, and both chiralities eventually
in the ultraviolet cutoff. The coefficient limits agree with the explicit chain at nonzero
transfer, and the evaluated zero transfer is bounded by a common constant. -/
theorem referenceLatticeWardFixedVolume_inputs_of_routeX_of_gaussianWidth
    (P : GMT20WardTorusParameters) {width δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P width) (hδ : 0 < δ) (hwidth : δ ≤ width)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ g : ℝ, ‖(g : ℂ)‖ < ε →
      let P' := { P with bareQuartic := g }
      ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0,
        ∃ A : (ℤ × ℤ) → ℝ, ∃ b : Bool → (ℤ × ℤ) → ℕ → ℂ, ∃ w : ℂ,
          Summable A ∧ w ≠ 0 ∧
          (∀ᶠ N in atTop, AbsConv (referenceLatticeWardVacuumSeries P' χ B hB N)⁻¹
            (P'.bareQuartic : ℂ)) ∧
          Tendsto (fun N => (referenceLatticeGMT20WardInsertion P' χ B hB N 1)⁻¹)
            atTop (𝓝 w⁻¹) ∧
          (∀ᶠ N in atTop, ∀ k ω r,
            ‖referenceLatticeWardTransferCoefficient P' χ B hB N k ω r‖ * ε ^ r ≤ A k) ∧
          (∀ k, k ≠ 0 → ∀ ω r, b ω k r = referenceLatticeWardExplicitChain P' B k ω r) ∧
          (∀ k ω, Tendsto (fun N => referenceLatticeWardCutoffTransfer P' χ B hB N k ω)
            atTop (𝓝 (∑' r, b ω k r * (P'.bareQuartic : ℂ) ^ r))) ∧
          ∀ ω, ‖∑' r, b ω 0 r * (P'.bareQuartic : ℂ) ^ r‖ ≤ C := by
  have hdet (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K) : S.det ≠ 0 := by
    intro hz
    have h := hvol S hS
    simp [referenceLatticeVolume, hz] at h
  obtain ⟨γ, hγ, hAnalytic⟩ :=
    referenceLatticeWardFixedVolumeAnalyticBound_gaussianWidth P hP hδ hwidth χ K hK hvol
  obtain ⟨C₀, c₀, hC₀, hc₀, hzero⟩ :=
    referenceLatticeWardZeroTransferCoefficient_gaussianWidth_area_uniform P hP (hδ.trans_le hwidth) χ K hK hdet hvol
  obtain ⟨C₁, c₁, hC₁, hc₁, hchain⟩ :=
    referenceLatticeWardExplicitChain_uniformBound_of_gaussianWidth P hP
  let C := max C₀ C₁
  let c := max c₀ c₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hc : 0 < c := hc₀.trans_le (le_max_left _ _)
  let R := min (γ / 2) (1 / (2 * c))
  have hR : 0 < R := lt_min (half_pos hγ) (by positivity)
  have hRγ : R < γ := (min_le_left _ _).trans_lt (by linarith)
  have hRc : R * c ≤ 1 / 2 := by
    apply (le_div_iff₀ hc).mp
    exact (min_le_right _ _).trans (by field_simp <;> norm_num)
  let ε := R / 2
  let s := 3 * R / 4
  have hε : 0 < ε := half_pos hR
  have hεs : ε < s := by dsimp [ε, s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  refine ⟨ε, 2 * C, hε, by positivity, ?_⟩
  intro g hg P' S hS V hV B hB
  obtain ⟨M, a, ha, hU⟩ := hAnalytic S hS V hV hB
  obtain ⟨b₀, hb₀, hb₀B⟩ := hzero S hS (hdet S hS) V hV hB
  let b := fun ω k r => if k = 0 then b₀ ω r else referenceLatticeWardExplicitChain P' B k ω r
  have hb (ω : Bool) (k : ℤ × ℤ) (r : ℕ) :
      Tendsto (fun N => referenceLatticeWardTransferCoefficient P' χ B hB N k ω r)
        atTop (𝓝 (b ω k r)) := by
    by_cases hk : k = 0
    · subst k
      have hzero' : Tendsto (fun N => referenceLatticeWardZeroTransferCoefficient P' χ B hB N ω r)
          atTop (𝓝 (b₀ ω r)) := hb₀ ω r
      simpa only [b, ite_true, referenceLatticeWardTransferCoefficient_zero] using hzero'
    · have hPot : ReferenceLatticeWardHasGaussianWidth P' width := hP
      simpa only [b, if_neg hk] using referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_gaussianWidth
        P' hPot (hδ.trans_le hwidth) χ K hK hdet hvol S hS V hV hB k hk ω r
  have hbB (ω : Bool) (k : ℤ × ℤ) (r : ℕ) : ‖b ω k r‖ ≤ C * c ^ r := by
    by_cases hk : k = 0
    · simp only [b, hk, ite_true]
      exact (hb₀B ω r).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ hc₀.le (le_max_left _ _) _) (by positivity) hC.le)
    · simp only [b, if_neg hk]
      exact (hchain B hB k hk ω r).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ hc₁.le (le_max_right _ _) _) (by positivity) hC.le)
  have hPot : ReferenceLatticeWardHasGaussianWidth P' width := hP
  have hU' : ReferenceLatticeWardFixedVolumeAnalyticBound P' χ B hB γ M a := hU
  obtain ⟨A, w, hA, hw, hInv, hWinv, hcoeff⟩ :=
    referenceLatticeWardFixedVolume_vacuum_of_limits P' hPot (hδ.trans_le hwidth) χ B hB hU' ha hC.le hc.le
      hR hRγ hRc hε hεs hsR hg b hb hbB
  refine ⟨A, b, w, hA, hw, hInv, hWinv, hcoeff, fun k hk ω r => if_neg hk, ?_, ?_⟩
  · intro k ω
    exact referenceLatticeWardCutoffTransfer_tendsto_of_coefficientBound P' χ B hB k ω
      (b ω k) hε hg hInv (hcoeff.mono fun N hN r => hN k ω r) (hb ω k)
  · intro ω
    let coupling : ℂ := P'.bareQuartic
    have hg' : c * ‖coupling‖ ≤ 1 / 2 := calc
      _ ≤ c * R := mul_le_mul_of_nonneg_left (hg.trans (hεs.trans hsR)).le hc.le
      _ ≤ _ := by simpa only [mul_comm] using hRc
    have h := (referenceLattice_geometricSeries_norm_tsum_le (b ω 0) C c hC.le hc.le
      (hbB ω 0) coupling (hg'.trans_lt (by norm_num))).2
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- The route-X inputs for the unit-width potential. -/
theorem referenceLatticeWardFixedVolume_inputs_of_routeX
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ‖(P.bareQuartic : ℂ)‖ < ε →
        ∃ A : (ℤ × ℤ) → ℝ, ∃ b : Bool → (ℤ × ℤ) → ℕ → ℂ, ∃ w : ℂ,
          Summable A ∧ w ≠ 0 ∧
          (∀ᶠ N in atTop, AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹
            (P.bareQuartic : ℂ)) ∧
          Tendsto (fun N => (referenceLatticeGMT20WardInsertion P χ B hB N 1)⁻¹)
            atTop (𝓝 w⁻¹) ∧
          (∀ᶠ N in atTop, ∀ k ω r,
            ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * ε ^ r ≤ A k) ∧
          (∀ k, k ≠ 0 → ∀ ω r, b ω k r = referenceLatticeWardExplicitChain P B k ω r) ∧
          (∀ k ω, Tendsto (fun N => referenceLatticeWardCutoffTransfer P χ B hB N k ω)
            atTop (𝓝 (∑' r, b ω k r * (P.bareQuartic : ℂ) ^ r))) ∧
          ∀ ω, ‖∑' r, b ω 0 r * (P.bareQuartic : ℂ) ^ r‖ ≤ C := by
  obtain ⟨ε, C, hε, hC, h⟩ := referenceLatticeWardFixedVolume_inputs_of_routeX_of_gaussianWidth P
    (referenceLatticeWardHasGaussianWidth_one P hP) zero_lt_one le_rfl χ K hK hvol
  exact ⟨ε, C, hε, hC, fun S hS V hV hB hg => h P.bareQuartic hg S hS V hV hB⟩

end TiltedIsing.Impl.RG

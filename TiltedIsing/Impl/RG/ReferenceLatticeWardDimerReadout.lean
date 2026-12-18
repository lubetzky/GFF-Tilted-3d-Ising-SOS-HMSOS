-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGeneratingPolynomial
public import TiltedIsing.Impl.RG.ReferenceLatticeWardNestedLimit
public import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
public import TiltedIsing.Impl.RG.ReferenceLatticeWardDensityTransport
import Mathlib.Tactic

open Filter
open scoped Topology

/-! # The dimer Ward carrier at fixed period before ultraviolet removal -/

public section

namespace TiltedIsing.Impl.RG

/-- The dimer cutoff index `j = -N` keeps the adapted periods fixed as the
ultraviolet cutoff is removed. -/
theorem referenceLatticeAdaptedScale_neg_cutoff (s₀ : ℝ) (N : ℕ) :
    referenceLatticeAdaptedScale s₀ (-(N : ℤ)) N = s₀ := by
  unfold referenceLatticeAdaptedScale
  rw [neg_neg, zpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]

/-- The actual fixed adapted period matrix on the dimer torus. -/
noncomputable def referenceLatticeDimerFixedWardPeriod
    (D : AdaptedInfraredCutoffData) (Γ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  referenceLatticeAdaptedPeriodMatrix (referenceLatticeOrientedMatrix D) Γ D.shell.dStar.1

/-- The fixed Ward period is invertible on a full-rank dimer torus. -/
theorem referenceLatticeDimerFixedWardPeriod_det_ne_zero
    (D : AdaptedInfraredCutoffData) {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0) :
    (referenceLatticeDimerFixedWardPeriod D Γ).det ≠ 0 :=
  referenceLatticeAdaptedPeriodMatrix_det_ne_zero (referenceLatticeOriented_det_pos D).ne'
    hΓ D.shell.dStar.2.ne'

/-- The finite dimer carrier at index `-N` uses one period matrix and the
same dimer-family profile at every ultraviolet cutoff. -/
theorem referenceLatticeDimerDatum_neg_cutoff_eq_fixed
    (D : AdaptedInfraredCutoffData) {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0) (N : ℕ) :
    referenceLatticeDimerDatum D Γ hΓ (-(N : ℤ)) N =
      referenceLatticeDatum (referenceLatticeDimerProfile D) (referenceLatticeDimerFixedWardPeriod D Γ)
        (referenceLatticeDimerFixedWardPeriod_det_ne_zero D hΓ) N := by
  unfold referenceLatticeDimerDatum
  have hp : referenceLatticeDimerPeriodMatrix D Γ (-(N : ℤ)) N =
      referenceLatticeDimerFixedWardPeriod D Γ := by
    unfold referenceLatticeDimerPeriodMatrix referenceLatticeDimerFixedWardPeriod
    rw [referenceLatticeAdaptedScale_neg_cutoff]
  have heq (B C : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
      (h : B = C) : referenceLatticeDatum (referenceLatticeDimerProfile D) B hB N =
        referenceLatticeDatum (referenceLatticeDimerProfile D) C hC N := by
    subst C
    rfl
  exact heq _ _ _ _ hp

/-- Statement (The exact dimer partition bridge on the fixed ultraviolet period uses the
dimer-family profile, bare-coupling factor `Δ`, and source factor
`θ_ω Δ / s₀`. Its Gaussian width in the fixed adapted momentum is
`s₀ / √Δ` by `referenceLatticeWardGaussianWeight_adapted`. -/
theorem referenceLatticeDimerFixedWardPartition_eq_gmt20
    (D : AdaptedInfraredCutoffData) {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (N : ℕ) (g : ℂ) (v : ℤ × ℤ → ℂ) (J : ReferenceDensityTorusSource) :
    let A := referenceLatticeOrientedMatrix D
    referenceLatticeCarrierPartition
      (referenceLatticeDatum (referenceLatticeDimerProfile D) (referenceLatticeDimerFixedWardPeriod D Γ)
        (referenceLatticeDimerFixedWardPeriod_det_ne_zero D hΓ) N) g v J =
      referenceLatticeCarrierPartition (referenceLatticeDimerGMT20Datum D Γ hΓ (-(N : ℤ)))
        ((A.det : ℂ) * g) v
        (referenceLatticeSourceScale
          (fun ω => ((A.det / D.shell.dStar.1 : ℝ) : ℂ) * referenceLatticeGMT20ChiralPhase ω)
          (referenceLatticeBridgeSourceFactor_ne_zero (referenceLatticeOriented_det_pos D)
            D.shell.dStar.2) J) := by
  intro A
  have h := referenceLatticeDimerPartition_eq_gmt20 D hΓ (-(N : ℤ)) N g v J
  simp only [referenceLatticeDimerDatum_neg_cutoff_eq_fixed] at h
  have hs := referenceLatticeAdaptedScale_neg_cutoff D.shell.dStar.1 N
  have heq (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') (hcc : c = c') :
      referenceLatticeSourceScale
        (fun ω => ((A.det / c : ℝ) : ℂ) * referenceLatticeGMT20ChiralPhase ω)
        (referenceLatticeBridgeSourceFactor_ne_zero (referenceLatticeOriented_det_pos D) hc) J =
      referenceLatticeSourceScale
        (fun ω => ((A.det / c' : ℝ) : ℂ) * referenceLatticeGMT20ChiralPhase ω)
        (referenceLatticeBridgeSourceFactor_ne_zero (referenceLatticeOriented_det_pos D) hc') J := by
    subst c'
    rfl
  rw [heq _ _ (referenceLatticeAdaptedScale_pos D.shell.dStar.2 _ _) D.shell.dStar.2 hs] at h
  exact h

/-- The fixed dimer periods sample the Gaussian with the transported
width in the adapted momentum chart. -/
theorem referenceLatticeDimerFixedWardGaussian_eq_transported
    (D : AdaptedInfraredCutoffData) {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (k : ℤ × ℤ) :
    let A := referenceLatticeOrientedMatrix D
    let p := referenceLatticePeriodicMomentum (referenceLatticeDimerFixedWardPeriod D Γ) k
    referenceLatticeWardGaussianWeight 0
      ((Real.sqrt A.det)⁻¹ • referenceLatticeMatrixApply A (referenceLatticePeriodicMomentum Γ k)) =
      Real.exp (-((D.shell.dStar.1 / Real.sqrt A.det) ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / 4) :=
  referenceLatticeWardGaussianWeight_adapted _ _ (referenceLatticeOriented_det_pos D)
    hΓ _ D.shell.dStar.2.ne' k

/-- The width of the potential in the adapted dimer chart. -/
@[expose] noncomputable def referenceLatticeDimerFixedWardWidth (D : AdaptedInfraredCutoffData) : ℝ :=
  D.shell.dStar.1 / Real.sqrt (referenceLatticeOrientedMatrix D).det

theorem referenceLatticeDimerFixedWardWidth_pos (D : AdaptedInfraredCutoffData) :
    0 < referenceLatticeDimerFixedWardWidth D :=
  div_pos D.shell.dStar.2 (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))

/-- The single physical Gaussian sampled on the dimer period lattice. -/
@[expose] noncomputable def referenceLatticeDimerFixedWardSample (D : AdaptedInfraredCutoffData)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) : ℂ :=
  referenceLatticeWardGaussianWeight 0
    ((Real.sqrt (referenceLatticeOrientedMatrix D).det)⁻¹ •
      referenceLatticeMatrixApply (referenceLatticeOrientedMatrix D) (referenceLatticePeriodicMomentum Γ k))

/-- The adapted source position is mapped back to the dimer position by the exact datum bridge. -/
@[expose] noncomputable def referenceLatticeDimerFixedWardPosition (D : AdaptedInfraredCutoffData)
    (x : ℝ × ℝ) : ℝ × ℝ :=
  D.shell.dStar.1⁻¹ • referenceLatticeMatrixApply (referenceLatticeOrientedMatrix D).transpose x

private theorem referenceLatticeDimerFixedWardPosition_zero (D : AdaptedInfraredCutoffData) :
    referenceLatticeDimerFixedWardPosition D 0 = 0 := by
  ext <;> simp [referenceLatticeDimerFixedWardPosition, referenceLatticeMatrixApply]

/-- Statement (At each cutoff on the fixed actual period, the evaluated connected mixed-density
readout transports at coupling `Δ * g`. The two opposite chiral source phases
multiply to one, leaving the factor `(Δ / s₀)²`. The separation on the dimer
carrier is the transported position and the potential is the shared sample. -/
theorem referenceLatticeDimerFixedWardDensityCovariance_eq_gmt20
    (D : AdaptedInfraredCutoffData) {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (N : ℕ) (g : ℂ) (ω : Bool) (x : ℝ × ℝ) :
    let Δ := (referenceLatticeOrientedMatrix D).det
    let B := referenceLatticeDimerFixedWardPeriod D Γ
    let v := referenceLatticeDimerFixedWardSample D Γ
    referenceLatticeCarrierWardDensityCovariance
      (referenceLatticeDatum (referenceLatticeDimerProfile D) B
        (referenceLatticeDimerFixedWardPeriod_det_ne_zero D hΓ) N) g v (!ω) ω x 0 =
      ((Δ / D.shell.dStar.1 : ℝ) : ℂ) ^ 2 *
        referenceLatticeCarrierWardDensityCovariance (referenceLatticeDimerGMT20Datum D Γ hΓ (-(N : ℤ)))
          ((Δ : ℂ) * g) v (!ω) ω (referenceLatticeDimerFixedWardPosition D x) 0 := by
  intro Δ B v
  rw [← referenceLatticeDimerDatum_neg_cutoff_eq_fixed D hΓ N,
    referenceLatticeDimerDatum_eq_gmt20, referenceLatticeCarrierWardDensityCovariance_rescale]
  simp only [referenceLatticeAdaptedScale_neg_cutoff]
  let s := D.shell.dStar.1
  let θ := referenceLatticeGMT20ChiralPhase
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.2.ne'
  have hΔ : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (referenceLatticeOriented_det_pos D).ne'
  have he : θ (!ω) * θ ω = 1 := by
    cases ω
    · exact referenceLatticeGMT20ChiralPhase_mul
    · rw [mul_comm]
      exact referenceLatticeGMT20ChiralPhase_mul
  have hcoupling : g * ((s : ℂ) * θ true * ((s : ℂ) * θ false) / ((s ^ 2 / Δ : ℝ) : ℂ)) =
      (Δ : ℂ) * g := by
    push_cast
    rw [show (s : ℂ) * θ true * ((s : ℂ) * θ false) =
      (s : ℂ) ^ 2 * (θ true * θ false) by ring, referenceLatticeGMT20ChiralPhase_mul]
    field_simp
  have hsource : ((s : ℂ) * θ (!ω) / ((s ^ 2 / Δ : ℝ) : ℂ)) *
      ((s : ℂ) * θ ω / ((s ^ 2 / Δ : ℝ) : ℂ)) = ((Δ / s : ℝ) : ℂ) ^ 2 := by
    push_cast
    rw [div_mul_div_comm, show (s : ℂ) * θ (!ω) * ((s : ℂ) * θ ω) =
      (s : ℂ) ^ 2 * (θ (!ω) * θ ω) by ring, he]
    field_simp
  change _ = _
  rw [hcoupling, hsource]
  change _ * referenceLatticeCarrierWardDensityCovariance _ _ _ _ _
    (referenceLatticeDimerFixedWardPosition D x) (referenceLatticeDimerFixedWardPosition D 0) = _
  rw [referenceLatticeDimerFixedWardPosition_zero]

/-- Unit pair normalization in the adapted chart, with the transported width. -/
@[expose] noncomputable def referenceLatticeDimerFixedWardParameters (D : AdaptedInfraredCutoffData) :
    GMT20WardTorusParameters :=
  referenceLatticeWardWithGaussianWidth
    (GMT20WardTorusParameters.gaussian (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) (by exact LinearMap.det_id)
      ⟨1, zero_lt_one⟩ ⟨1, zero_lt_one⟩ 0)
    (referenceLatticeDimerFixedWardWidth D) (referenceLatticeDimerFixedWardWidth_pos D)

private theorem referenceLatticeDimerFixedWardParameters_hasWidth (D : AdaptedInfraredCutoffData) :
    ReferenceLatticeWardHasGaussianWidth (referenceLatticeDimerFixedWardParameters D)
      (referenceLatticeDimerFixedWardWidth D) :=
  referenceLatticeWardWithGaussianWidth_hasWidth _ _ _

/-- The exact periodic sample of the adapted Ward parameter record on the fixed dimer period. -/
theorem referenceLatticeDimerFixedWardSample_eq_fourier
    (D : AdaptedInfraredCutoffData) {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (k : ℤ × ℤ) :
    (referenceLatticeDimerFixedWardParameters D).adaptedPotentialFourier
        (referenceLatticePeriodicMomentum (referenceLatticeDimerFixedWardPeriod D Γ) k) =
      referenceLatticeDimerFixedWardSample D Γ k := by
  rw [referenceLatticeDimerFixedWardParameters_hasWidth D, referenceLatticeDimerFixedWardSample]
  exact congrArg Complex.ofReal (by
    rw [referenceLatticeDimerFixedWardGaussian_eq_transported D hΓ]
    simp only [referenceLatticeWardGaussianWidthWeight, referenceLatticeDimerFixedWardWidth,
      Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, neg_zero, zero_sub, neg_div])

/-- Statement ([`sec:height-covariance`]).
For fixed dimer data and a compact family of unit-area adapted shapes, one common
bare-coupling threshold precedes every coupling and every full-rank dimer exhaustion.
At each actual period, the shared-profile mixed covariance with the sample
has a UV limit, and its vacuum is eventually nonzero. As the areas tend to
infinity, those limits converge to the Fourier integral in the adapted chart
with width `s₀ / √Δ`, coupling `u / Δ` and the two inverse source factors. -/
theorem referenceLatticeDimerMixedDensity_nestedLimit
    (D : AdaptedInfraredCutoffData)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ u : ℝ, ‖(u : ℂ)‖ < ε →
      ∀ (Γ S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (V : ℕ → ℝ)
        (hΓ : ∀ n, (Γ n).det ≠ 0),
        (∀ n, S n ∈ K) → (∀ n, 1 ≤ V n) → Tendsto V atTop atTop →
        (∀ n, referenceLatticeDimerFixedWardPeriod D (Γ n) = Real.sqrt (V n) • S n) →
        ∀ (ω : Bool) (x : ℝ × ℝ),
          let Δ := (referenceLatticeOrientedMatrix D).det
          let ρ := referenceLatticeDimerFixedWardWidth D
          let d := ((4 * Real.pi : ℝ) : ℂ)⁻¹
          let a := ((u / Δ : ℝ) : ℂ)
          let f := (((Δ / D.shell.dStar.1 : ℝ) : ℂ) ^ 2)⁻¹
          ∃ F : ℕ → ℂ,
            (∀ n,
              let E (N : ℕ) := referenceLatticeDimerGMT20Datum D (Γ n) (hΓ n) (-(N : ℤ))
              let v := referenceLatticeDimerFixedWardSample D (Γ n)
              (∀ᶠ N in atTop, referenceLatticeCarrierWardInsertion (E N) (u : ℂ) v 1 ≠ 0) ∧
              Tendsto (fun N => referenceLatticeCarrierWardDensityCovariance (E N)
                (u : ℂ) v (!ω) ω (referenceLatticeDimerFixedWardPosition D x) 0)
                atTop (𝓝 (F n))) ∧
            Tendsto F atTop (𝓝 (f * (((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
              ∫ p : ℝ × ℝ, gmt20WardSymbol d a (ρ • p) * Complex.exp
                (Complex.I * (momentumPairing p x : ℂ)))) := by
  let Δ := (referenceLatticeOrientedMatrix D).det
  have hΔ : 0 < Δ := referenceLatticeOriented_det_pos D
  let ρ := referenceLatticeDimerFixedWardWidth D
  have hρ : 0 < ρ := referenceLatticeDimerFixedWardWidth_pos D
  let P := referenceLatticeDimerFixedWardParameters D
  obtain ⟨r, hr, h⟩ := referenceLatticeMixedDensity_nestedLimit_of_gaussianWidth P
    (referenceLatticeDimerFixedWardParameters_hasWidth D) hρ le_rfl
    (referenceLatticeDimerProfile D) K hK hvol
  refine ⟨Δ * r, mul_pos hΔ hr, ?_⟩
  intro u hu Γ S V hΓ hS hV hlim hper ω x _ _ d a f
  let g := u / Δ
  have hg : ‖(g : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, show g = u / Δ from rfl, abs_div, abs_of_pos hΔ,
      div_lt_iff₀ hΔ]
    simpa [Complex.norm_real, Real.norm_eq_abs, mul_comm] using hu
  let P' := { P with bareQuartic := g }
  have hZ : P'.wavefunction.val = 1 := rfl
  have hΔ' : P'.discriminant.val = 1 := rfl
  have hd : referenceLatticeWardBubbleScale P' / ((4 * Real.pi : ℝ) : ℂ) = d := by
    simp [referenceLatticeWardBubbleScale, hZ, hΔ', d]
  have ha : ((P'.bareQuartic * P'.wavefunction.val ^ 2 : ℝ) : ℂ) = a := by
    simp only [hZ, one_pow, mul_one]
    rfl
  have hcoupling : (Δ : ℂ) * (g : ℂ) = (u : ℂ) := by
    rw [show g = u / Δ from rfl, Complex.ofReal_div]
    rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hΔ.ne')]
  let B n := Real.sqrt (V n) • S n
  have hB (n : ℕ) : (B n).det ≠ 0 := by
    change (Real.sqrt (V n) • S n).det ≠ 0
    rw [← hper n]
    exact referenceLatticeDimerFixedWardPeriod_det_ne_zero D (hΓ n)
  obtain ⟨G, hG, hGl⟩ := h g hg S V hS hV hlim hB ω x
  rw [hd, ha] at hGl
  refine ⟨fun n => f * G n, ?_, ?_⟩
  · intro n
    have hf : ((Δ / D.shell.dStar.1 : ℝ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (div_ne_zero hΔ.ne' D.shell.dStar.2.ne'))
    have hgn := hG n
    have hfB := referenceLatticeDimerFixedWardPeriod_det_ne_zero D (hΓ n)
    have hsample : (fun p => P'.adaptedPotentialFourier
        (referenceLatticePeriodicMomentum (referenceLatticeDimerFixedWardPeriod D (Γ n)) p)) =
        referenceLatticeDimerFixedWardSample D (Γ n) :=
      funext (referenceLatticeDimerFixedWardSample_eq_fourier D (hΓ n))
    have hgn' :
        (∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P' (referenceLatticeDimerProfile D)
          (referenceLatticeDimerFixedWardPeriod D (Γ n)) hfB N 1 ≠ 0) ∧
        Tendsto (fun N => referenceLatticeTwoEdgeCovariance P' (referenceLatticeDimerProfile D)
          (referenceLatticeDimerFixedWardPeriod D (Γ n)) hfB N false (!ω) ω
          (referenceLatticeWardDualPosition P' x)) atTop (𝓝 (G n)) := by
      have htransport (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (e : B₁ = B₂)
          (h₁ : B₁.det ≠ 0) (h₂ : B₂.det ≠ 0) :
          ((∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P' (referenceLatticeDimerProfile D)
            B₂ h₂ N 1 ≠ 0) ∧
            Tendsto (fun N => referenceLatticeTwoEdgeCovariance P' (referenceLatticeDimerProfile D)
              B₂ h₂ N false (!ω) ω (referenceLatticeWardDualPosition P' x)) atTop (𝓝 (G n))) →
          ((∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P' (referenceLatticeDimerProfile D)
            B₁ h₁ N 1 ≠ 0) ∧
            Tendsto (fun N => referenceLatticeTwoEdgeCovariance P' (referenceLatticeDimerProfile D)
              B₁ h₁ N false (!ω) ω (referenceLatticeWardDualPosition P' x)) atTop (𝓝 (G n))) := by
        subst B₂
        exact id
      exact htransport _ _ (hper n) hfB (hB n) hgn
    constructor
    · refine hgn'.1.mono fun N hN => ?_
      rw [referenceLatticeGMT20WardInsertion_eq_unit_normalization P' hZ hΔ', hsample] at hN
      have hunit := referenceLatticeCarrierWardInsertion_one
        (referenceLatticeDatum (referenceLatticeDimerProfile D)
          (referenceLatticeDimerFixedWardPeriod D (Γ n)) hfB N)
        (g : ℂ) (referenceLatticeDimerFixedWardSample D (Γ n))
      have hvac : referenceLatticeCarrierPartition
          (referenceLatticeDatum (referenceLatticeDimerProfile D)
            (referenceLatticeDimerFixedWardPeriod D (Γ n)) hfB N)
          (g : ℂ) (referenceLatticeDimerFixedWardSample D (Γ n)) ∅ ≠ 0 :=
        fun hz => hN (hunit.trans hz)
      intro hz
      have hdimer := referenceLatticeCarrierWardInsertion_one
        (referenceLatticeDimerGMT20Datum D (Γ n) (hΓ n) (-(N : ℤ)))
        (u : ℂ) (referenceLatticeDimerFixedWardSample D (Γ n))
      have hbridge := referenceLatticeDimerFixedWardPartition_eq_gmt20 D (hΓ n) N (g : ℂ)
        (referenceLatticeDimerFixedWardSample D (Γ n)) ∅
      dsimp only at hbridge
      change _ = referenceLatticeCarrierPartition _ ((Δ : ℂ) * (g : ℂ)) _ _ at hbridge
      rw [hcoupling, referenceLatticeSourceScale, Finset.map_empty] at hbridge
      exact hvac (hbridge.trans (hdimer.symm.trans hz))
    · refine (hgn'.2.const_mul f).congr fun N => ?_
      rw [referenceLatticeTwoEdgeCovariance_eq_unit_density P' hZ hΔ', hsample]
      change f * referenceLatticeCarrierWardDensityCovariance _ (g : ℂ) _ _ _ _ _ = _
      rw [referenceLatticeDimerFixedWardDensityCovariance_eq_gmt20 D (hΓ n), hcoupling]
      change (((Δ / D.shell.dStar.1 : ℝ) : ℂ) ^ 2)⁻¹ * (_ * _) = _
      rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  · simpa only [mul_assoc] using hGl.const_mul f

end TiltedIsing.Impl.RG

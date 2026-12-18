-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVSpatialShellJets
public import TiltedIsing.Impl.RG.ReferenceLatticeTorusGreen
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic

/-! # Unit-scale Fourier decay for the real-offset shell -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff FourierTransform Topology

private theorem packet8LinearJetsOnRadiusFour (l : (ℝ × ℝ) →L[ℝ] ℂ)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ 4) (a b : ℕ) :
    ‖shellMultiPartial l (a, b) q‖ ≤
      (4 * ‖l‖ + 1) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ l.contDiff.contDiffOn
    q (Set.mem_univ q) a b).trans
  generalize a + b = n
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    calc
      ‖l q‖ ≤ ‖l‖ * ‖q‖ := l.le_opNorm q
      _ ≤ ‖l‖ * 4 := mul_le_mul_of_nonneg_left hq (norm_nonneg l)
      _ ≤ 4 * ‖l‖ + 1 := by nlinarith [norm_nonneg l]
  rcases n with _ | n
  · rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one, l.fderiv]
    norm_num only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
    nlinarith [norm_nonneg l]
  · have hz : ‖iteratedFDeriv ℝ (n + 1 + 1) l q‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
      rw [show fderiv ℝ (⇑l) = (fun _ => l) by funext y; exact l.fderiv]
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    rw [hz]
    positivity

private theorem packet8PartialOffsetScale_bounds {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    1 / 2 ≤ Real.rpow 2 (-θ) ∧ Real.rpow 2 (-θ) ≤ 1 := by
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
      (by linarith : (-1 : ℝ) ≤ -θ)
    have hhalf : Real.rpow 2 (-1 : ℝ) = (1 / 2 : ℝ) := by
      change (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ)
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) 1, Real.rpow_one]
      norm_num
    rw [← hhalf]
    exact h
  · simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
      (show -θ ≤ 0 by linarith)

/-- Uniform factorial-square coordinate jets for the real-offset multiplier
at unit spatial scale. -/
theorem packet8GaussianPartialShellMultiplier_zero_offset_jets
    (D : AdaptedInfraredCutoffData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ chirality : Bool,
        ContDiff ℝ ∞ (packet8GaussianPartialShellMultiplier D 0 θ chirality) ∧
        ∀ q a b, ‖shellMultiPartial (packet8GaussianPartialShellMultiplier D 0 θ chirality)
          (a, b) q‖ ≤ A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hoffset⟩ :=
    packet8GaussianPartialShellOffsetCutoff_uniform_jets D
  let K : Set (ℝ × ℝ) := {q | 1 ≤ momentumNorm q ∧ momentumNorm q ≤ 4}
  have hnormCont : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hKclosed : IsClosed K := by
    dsimp [K]
    exact (isClosed_le continuous_const hnormCont).inter
      (isClosed_le hnormCont continuous_const)
  let A₁ := 4 * max ‖referenceDensityShellDispersionLinearMap true‖
    ‖referenceDensityShellDispersionLinearMap false‖ + 1
  let S₁ := max B₀ (4 * (1 + A₁))
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  have hS₁ : 0 < S₁ := by dsimp [S₁]; exact hB₀.trans_le (le_max_left _ _)
  refine ⟨A₀, 2 * S₁,
    hA₀, by positivity, ?_⟩
  intro θ hθ₀ hθ₁ chirality
  let scl : ℝ := Real.rpow 2 (-θ)
  have hscl := packet8PartialOffsetScale_bounds hθ₀ hθ₁
  have hcutEq : (fun p => (packet8GaussianPartialShellCutoff D 0 θ p : ℂ)) =
      packet8GaussianPartialShellOffsetCutoff D scl := by
    funext p
    have hscale : Real.rpow 2 (-(0 : ℝ) - θ) = scl := by simp [scl]
    have hone : Real.rpow 2 (-(0 : ℝ)) = 1 := by norm_num
    simp [packet8GaussianPartialShellCutoff, packet8GaussianPartialShellOffsetCutoff,
      scl, hscale, hone]
  obtain ⟨hcutSmooth, hcutJets⟩ := hoffset scl hscl.1 hscl.2
  have hcutSmooth' : ContDiff ℝ ∞
      (fun p => (packet8GaussianPartialShellCutoff D 0 θ p : ℂ)) := by
    rw [hcutEq]
    exact hcutSmooth
  have hcutJets' (p : ℝ × ℝ) (i j : ℕ) :
      ‖shellMultiPartial (fun y =>
        (packet8GaussianPartialShellCutoff D 0 θ y : ℂ)) (i, j) p‖ ≤
        A₀ * B₀ ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
    rw [hcutEq]
    exact hcutJets p i j
  let U : Set (ℝ × ℝ) := {p | 0 < momentumNorm p}
  let V : Set (ℝ × ℝ) := {p | momentumNorm p < 1} ∪ {p | 4 < momentumNorm p}
  have hUopen : IsOpen U := isOpen_Ioi.preimage hnormCont
  have hVopen : IsOpen V := (isOpen_Iio.preimage hnormCont).union
    (isOpen_Ioi.preimage hnormCont)
  have hcover : U ∪ V = Set.univ := by
    ext p
    constructor
    · intro _
      simp
    · intro _
      by_cases hp : 0 < momentumNorm p
      · exact Or.inl hp
      · right
        left
        exact lt_of_le_of_lt (le_of_not_gt hp) (by norm_num)
  let l (p : ℝ × ℝ) : ℂ := referenceDensityShellDispersionLinearMap chirality p
  let f (p : ℝ × ℝ) : ℂ := packet8GaussianPartialShellMultiplier D 0 θ chirality p
  let cut (p : ℝ × ℝ) : ℂ := (packet8GaussianPartialShellCutoff D 0 θ p : ℂ)
  have hEq : f = fun p => cut p * (l p)⁻¹ := by
    funext p
    change (packet8GaussianPartialShellCutoff D 0 θ p : ℂ) /
        referenceDensityShellDispersion chirality p =
        (packet8GaussianPartialShellCutoff D 0 θ p : ℂ) *
          (referenceDensityShellDispersionLinearMap chirality p)⁻¹
    rw [referenceDensityShellDispersion_eq_linearMap chirality]
    rfl
  have hDnorm (p : ℝ × ℝ) : ‖l p‖ = momentumNorm p := by
    change ‖referenceDensityShellDispersionLinearMap chirality p‖ = _
    rw [← referenceDensityShellDispersion_eq_linearMap chirality]
    exact referenceDensityShellDispersion_norm chirality p
  have hDne : ∀ p ∈ U, l p ≠ 0 := by
    intro p hp
    apply norm_ne_zero_iff.mp
    rw [hDnorm]
    exact ne_of_gt hp
  have hquotient : ContDiffOn ℝ ∞ (fun p => cut p * (l p)⁻¹) U := by
    have hcutU := hcutSmooth'.contDiffOn.mono (Set.subset_univ U)
    have hlSmooth : ContDiff ℝ ∞ (referenceDensityShellDispersionLinearMap chirality) :=
      (referenceDensityShellDispersionLinearMap chirality).contDiff
    have hlU := hlSmooth.contDiffOn.mono (Set.subset_univ U)
    exact hcutU.mul (hlU.inv hDne)
  have hOnU : ContDiffOn ℝ ∞ f U := by
    rw [hEq]
    exact hquotient
  have hzeroV : ∀ p ∈ V, f p = 0 := by
    intro p hp
    rcases hp with hlow | hhigh
    · have hcut0 : packet8GaussianPartialShellCutoff D 0 θ p = 0 := by
        by_contra hcutne
        have hsupp := packet8GaussianPartialShellCutoff_support D 0 hθ₀ hθ₁ p hcutne
        have hsupp' : 1 < momentumNorm p ∧ momentumNorm p < 4 := by simpa using hsupp
        exact lt_asymm hsupp'.1 hlow
      simp [f, packet8GaussianPartialShellMultiplier, hcut0]
    · have hcut0 : packet8GaussianPartialShellCutoff D 0 θ p = 0 := by
        by_contra hcutne
        have hsupp := packet8GaussianPartialShellCutoff_support D 0 hθ₀ hθ₁ p hcutne
        have hsupp' : 1 < momentumNorm p ∧ momentumNorm p < 4 := by simpa using hsupp
        exact lt_asymm hhigh hsupp'.2
      simp [f, packet8GaussianPartialShellMultiplier, hcut0]
  have hOnV : ContDiffOn ℝ ∞ f V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro p hp
    exact hzeroV p hp
  have hf : ContDiff ℝ ∞ f :=
    contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hUopen hVopen
  have hKlower (p : ℝ × ℝ) (hp : p ∈ K) : 1 ≤ ‖l p‖ := by
    rw [hDnorm]
    exact hp.1
  have hKupper (p : ℝ × ℝ) (hp : p ∈ K) : ‖p‖ ≤ 4 :=
    (momentumProductNorm_le p).trans hp.2
  have hAω : 4 * ‖referenceDensityShellDispersionLinearMap chirality‖ + 1 ≤ A₁ := by
    have hmax : ‖referenceDensityShellDispersionLinearMap chirality‖ ≤
        max ‖referenceDensityShellDispersionLinearMap true‖
          ‖referenceDensityShellDispersionLinearMap false‖ := by
      cases chirality
      · exact le_max_right _ _
      · exact le_max_left _ _
    dsimp [A₁]
    nlinarith [hmax]
  have hjets (p : ℝ × ℝ) (hp : p ∈ K) (i j : ℕ) :
      ‖shellMultiPartial f (i, j) p‖ ≤ A₀ * (2 * S₁) ^ (i + j) *
        (Nat.factorial (i + j) : ℝ) ^ 2 := by
    let Dlin : (ℝ × ℝ) →L[ℝ] ℂ := referenceDensityShellDispersionLinearMap chirality
    have hDjets : ∀ i j, ‖shellMultiPartial Dlin (i, j) p‖ ≤
        A₁ * 1 ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have hlinear := packet8LinearJetsOnRadiusFour
        (referenceDensityShellDispersionLinearMap chirality) p (hKupper p hp) i j
      calc
        _ ≤ (4 * ‖referenceDensityShellDispersionLinearMap chirality‖ + 1) *
            (Nat.factorial (i + j) : ℝ) ^ 2 := hlinear
        _ ≤ A₁ * 1 ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
          calc
            _ ≤ A₁ * (Nat.factorial (i + j) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hAω (sq_nonneg _)
            _ = A₁ * 1 ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by simp
    have hinv := shellMultiPartial_inverse_gevreyTwo hUopen
      (Dlin.contDiff.contDiffOn.mono (Set.subset_univ U))
      (fun x hx => hDne x hx) p (by change p ∈ U; exact lt_of_lt_of_le (by norm_num) hp.1)
      1 A₁ 1 (by norm_num) hA₁ (by norm_num) (hKlower p hp) hDjets
    have hinvJets : ∀ i j, ‖shellMultiPartial (fun x => (Dlin x)⁻¹) (i, j) p‖ ≤
        1 * S₁ ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have hscale : 4 * (1 + A₁) ≤ S₁ := le_max_right _ _
      have hpow : (4 * (1 + A₁)) ^ (i + j) ≤ S₁ ^ (i + j) :=
        pow_le_pow_left₀ (by positivity) hscale _
      have hbase : 4 * 1 * (1 + 1⁻¹ * A₁) = 4 * (1 + A₁) := by norm_num
      calc
        _ ≤ 1⁻¹ * (4 * 1 * (1 + 1⁻¹ * A₁)) ^ (i + j) *
            (Nat.factorial (i + j) : ℝ) ^ 2 := hinv i j
        _ = (4 * (1 + A₁)) ^ (i + j) *
            (Nat.factorial (i + j) : ℝ) ^ 2 := by rw [hbase]; norm_num
        _ ≤ S₁ ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = 1 * S₁ ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by ring
    have hcutScaled : ∀ i j, ‖shellMultiPartial cut (i, j) p‖ ≤
        A₀ * S₁ ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      exact (hcutJets' p i j).trans (by
        gcongr
        exact le_max_left B₀ (4 * (1 + A₁)))
    have hprod := shellMultiPartial_mul_gevreyTwo_bound hUopen
      (hcutSmooth'.contDiffOn.mono (Set.subset_univ U))
      ((Dlin.contDiff.contDiffOn).inv (fun x hx => hDne x hx)) p
      (by change p ∈ U; exact lt_of_lt_of_le (by norm_num) hp.1)
      A₀ 1 S₁ hA₀.le (by norm_num) hS₁.le hcutScaled hinvJets i j
    rw [hEq]
    simpa using hprod
  constructor
  · exact hf
  · intro p i j
    by_cases hp : p ∈ K
    · exact hjets p hp i j
    · have hlocal : f =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := by
        filter_upwards [hKclosed.isOpen_compl.mem_nhds hp] with y hy
        have hcutzero : packet8GaussianPartialShellCutoff D 0 θ y = 0 := by
          by_contra hcutne
          have hsupp := packet8GaussianPartialShellCutoff_support D 0 hθ₀ hθ₁ y hcutne
          have hsupp' : 1 < momentumNorm y ∧ momentumNorm y < 4 := by simpa using hsupp
          exact hy ⟨le_of_lt hsupp'.1, le_of_lt hsupp'.2⟩
        simp [f, packet8GaussianPartialShellMultiplier, hcutzero]
      have hzero : shellMultiPartial f (i, j) p = 0 := by
        simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
          ← infraredDirectionalJet_eq_partialY]
        rw [(infraredDirectionalJet_congr (1, 0) i
          (infraredDirectionalJet_congr (0, 1) j hlocal)).eq_of_nhds]
        simp [infraredDirectionalJet_const]
      rw [hzero, norm_zero]
      positivity

/-- Uniform inverse-Fourier decay of the real-offset shell kernel at unit
spatial scale, for all `θ ∈ [0,1]` and both chiralities. -/
theorem packet8GaussianPartialShellMultiplier_zero_offset_decay
    (D : AdaptedInfraredCutoffData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ chirality : Bool, ∀ x,
      ‖shellInverseFourierInterpolation
        (packet8GaussianPartialShellMultiplier D 0 θ chirality) x‖ ≤
          C * Real.exp (-c * Real.sqrt (momentumNorm x)) := by
  obtain ⟨A, B, hA, hB, hjets⟩ := packet8GaussianPartialShellMultiplier_zero_offset_jets D
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 4) (isCompact_closedBall _ _) A B hA hB
  let C := ((2 * Real.pi) ^ 2)⁻¹ * C₀
  let c := c₀ / Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, hC, hc, ?_⟩
  intro θ hθ₀ hθ₁ chirality x
  let f := packet8GaussianPartialShellMultiplier D 0 θ chirality
  have hf : ContDiff ℝ ∞ f := (hjets θ hθ₀ hθ₁ chirality).1
  have hsupp : Function.support f ⊆ Metric.closedBall (0 : ℝ × ℝ) 4 := by
    intro q hq
    have hcutne : packet8GaussianPartialShellCutoff D 0 θ q ≠ 0 := by
      intro hz
      simp [f, packet8GaussianPartialShellMultiplier, hz] at hq
    have hsupp := packet8GaussianPartialShellCutoff_support D 0 hθ₀ hθ₁ q hcutne
    have hsupp' : 1 < momentumNorm q ∧ momentumNorm q < 4 := by simpa using hsupp
    have hnorm : ‖q‖ ≤ 4 := (momentumProductNorm_le q).trans (le_of_lt hsupp'.2)
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  have hboundX (n : ℕ) (q : ℝ × ℝ) :
      ‖infraredDirectionalJet (1, 0) n f q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using (hjets θ hθ₀ hθ₁ chirality).2 q n 0
  have hboundY (n : ℕ) (q : ℝ × ℝ) :
      ‖infraredDirectionalJet (0, 1) n f q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using (hjets θ hθ₀ hθ₁ chirality).2 q 0 n
  have hF := hdec f hf hsupp hboundX hboundY
  have hinv := infrared_scaledInverse_bound hC₀ hc₀ hF 1 (by norm_num) 0 x
  simpa [C, c, f] using hinv

/-- Signed shell kernels have the dyadic stretched-exponential envelope,
uniformly in the real offset and chirality. -/
theorem packet8GaussianPartialShellKernel_envelope
    (D : AdaptedInfraredCutoffData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (j : ℕ) {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
      ∀ chirality x,
        ‖shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D j θ chirality) x‖ ≤
          C * Real.rpow 2 (j : ℝ) * Real.exp
            (-c * Real.sqrt (Real.rpow 2 (j : ℝ) * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hunit⟩ :=
    packet8GaussianPartialShellMultiplier_zero_offset_decay D
  refine ⟨C, c, hC, hc, ?_⟩
  intro j θ hθ₀ hθ₁ chirality x
  exact packet8GaussianPartialShellKernel_envelope_of_unitOffsetDecay D hC hc
    (fun {θ} hθ₀ hθ₁ chirality x => hunit θ hθ₀ hθ₁ chirality x)
    j hθ₀ hθ₁ chirality x

end TiltedIsing.Impl.RG.Weak51

end

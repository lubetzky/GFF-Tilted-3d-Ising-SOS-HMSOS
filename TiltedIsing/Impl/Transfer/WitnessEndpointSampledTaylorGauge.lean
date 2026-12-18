-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.JetKernelTaylorFourierRemainder
import TiltedIsing.Impl.RG.JetKernelTaylorFiniteSampling
import Mathlib.Tactic

/-! # First Taylor subtraction in the twisted sampled Fourier grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The charged phase of any lattice representative of a displacement.
The black and white factors are the ones in the marked local jet. -/
@[expose] noncomputable def witnessEndpointSampledLiftGauge
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (α : Fin 4) (z : ℤ × ℤ) : ℂ :=
  if α.val % 2 = 0 then (τ (infraredLabelFlavor α) z)⁻¹ else τ (infraredLabelFlavor α) z

/-- The finite torus Fourier mode, multiplied by the lifted gauge,
agrees with the charged plane wave on every lattice representative. -/
theorem witnessEndpoint_sampledPlaneWave_eq_liftGauge
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 4) (χ : AddChar Q[Γ] ℂ) (z : ℤ × ℤ) :
    let q := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor α, χ)
    let p : ℂ := ⟨q.1, q.2⟩
    ∀ (R : ℝ) (hp : ‖p‖ ≤ R),
      (JetLowFunction.planeWave R α p hp).latticeValue z =
        witnessEndpointSampledLiftGauge τ α z * finiteVolumeBBFCharge α χ (z : Q[Γ]) := by
  intro q p R hp
  have hplane := infraredShiftedCharacter_planeWave Γ (τ (infraredLabelFlavor α))
    (hτ _) χ z
  change Complex.exp (Complex.I * (momentumPairing q (z.1, z.2) : ℂ)) =
    (τ (infraredLabelFlavor α) z)⁻¹ * χ (z : Q[Γ]) at hplane
  have hinner : inner ℝ p (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) = momentumPairing q (z.1, z.2) := by
    simp [p, Complex.inner, Complex.mul_re, momentumPairing]
    ring
  rw [JetLowFunction.latticeValue, JetLowFunction.value_eq_integral_phase]
  simp only [JetLowFunction.planeWave, mul_one, integral_dirac, hinner]
  by_cases h : α.val % 2 = 0
  · simpa only [jetLabelSign, witnessEndpointSampledLiftGauge, finiteVolumeBBFCharge,
      h, ite_true, one_mul] using hplane
  · simp only [jetLabelSign, witnessEndpointSampledLiftGauge, finiteVolumeBBFCharge,
      h, ite_false, neg_mul, one_mul, Complex.ofReal_neg, mul_neg, Complex.exp_neg,
      hplane, mul_inv_rev, inv_inv, AddChar.inv_apply']
    exact mul_comm _ _

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. The charged finite-volume field on the 
plateau has an exact first Taylor subtraction at any quotient anchor.
The coefficients carry the lifted twist at the sampled positions and
the directional multiplier is applied to the actual shifted-grid mode. -/
theorem witnessEndpoint_sampledTwistedTaylor_at
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 4) (χ : AddChar Q[Γ] ℂ) (x : Q[Γ]) (z : ℤ × ℤ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let q := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor α, χ)
    let p : ℂ := ⟨q.1, q.2⟩
    let R := JetSamplingKernel.plateau D.shell k
    ‖p‖ ≤ R → R ≤ Real.pi →
    let phase := witnessEndpointSampledLiftGauge τ α
    let charge := finiteVolumeBBFCharge α χ
    phase z * charge (x + (z : Q[Γ])) - charge x =
      jetDirectionalMultiplier α ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ p *
        (∑' y : ℤ × ℤ, jetTaylorSampling D.shell k 1 z y *
          (phase y * charge (x + (y : Q[Γ])))) := by
  intro q p R hp hR phase charge
  let : JetSamplingKernel := jetF54SamplingKernel D
  let φ := JetLowFunction.planeWave R α p hp
  have hphase (y : ℤ × ℤ) : φ.latticeValue y = phase y * charge (y : Q[Γ]) :=
    witnessEndpoint_sampledPlaneWave_eq_liftGauge Γ τ hτ α χ y R hp
  have hz : φ.value 0 = 1 := by
    rw [φ.value_eq_integral_phase]
    simp [φ, JetLowFunction.planeWave]
  have h := φ.sampled_taylor_first D.shell k (jetF54SamplingKernel_valid D k) le_rfl hR z
  change (∑' y : ℤ × ℤ, jetTaylorSampling D.shell k 1 z y *
    (φ.directional ⟨(z.1 : ℝ), (z.2 : ℝ)⟩).value ⟨(y.1 : ℝ), (y.2 : ℝ)⟩) =
    φ.latticeValue z - φ.value 0 at h
  let a := jetDirectionalMultiplier α ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ p
  have hder (y : ℤ × ℤ) :
      (φ.directional ⟨(z.1 : ℝ), (z.2 : ℝ)⟩).value ⟨(y.1 : ℝ), (y.2 : ℝ)⟩ =
        a * (phase y * charge (y : Q[Γ])) := by
    rw [show (φ.directional ⟨(z.1 : ℝ), (z.2 : ℝ)⟩).value ⟨(y.1 : ℝ), (y.2 : ℝ)⟩ =
        a * φ.latticeValue y from
      JetLowFunction.planeWave_directional_value R α p hp _ _, hphase]
  simp only [hder, hphase, hz] at h
  simp only [AddChar.map_add_eq_mul]
  calc
    _ = charge x * (phase z * charge (z : Q[Γ]) - 1) := by ring
    _ = charge x * (∑' y : ℤ × ℤ, jetTaylorSampling D.shell k 1 z y *
        (a * (phase y * charge (y : Q[Γ])))) := by rw [h]
    _ = _ := by
      rw [← tsum_mul_left (a := charge x), ← tsum_mul_left (a := a)]
      apply tsum_congr
      intro y
      ring

/-- The periodic-gauge coefficient of the sampled derivative row.
Every lattice sampling position contributes with the same phase as
its charged plane-wave test. -/
@[expose] noncomputable def witnessEndpointSampledTaylorQuotientRow [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (α : Fin 4) (z : ℤ × ℤ) (x : Q[Γ]) : ℂ :=
  ∑' y : {y : ℤ × ℤ // (y : Q[Γ]) = x},
    jetTaylorSampling D k 1 z y.val * witnessEndpointSampledLiftGauge τ α y.val

/-- Gathering the sampled Taylor coefficients by quotient position
does not increase the weighted absolute mass. -/
theorem witnessEndpoint_sampledTaylorQuotientRow_mass_le [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 4) (z : ℤ × ℤ) (weight : Q[Γ] → ℝ≥0∞) :
    (∑ x, weight x * ‖witnessEndpointSampledTaylorQuotientRow D k Γ τ α z x‖ₑ) ≤
      ∑' y : ℤ × ℤ, weight (y : Q[Γ]) * ‖jetTaylorSampling D k 1 z y‖ₑ := by
  have hphase (y : ℤ × ℤ) : ‖witnessEndpointSampledLiftGauge τ α y‖ = 1 := by
    unfold witnessEndpointSampledLiftGauge
    split_ifs <;> simp [hτ]
  let proj (y : ℤ × ℤ) := (y : Q[Γ])
  rw [← tsum_fintype (L := SummationFilter.unconditional _)
    (f := fun x : Q[Γ] => weight x * ‖witnessEndpointSampledTaylorQuotientRow D k Γ τ α z x‖ₑ)]
  calc
    _ ≤ ∑' x : Q[Γ], weight x * ∑' y : {y // proj y = x},
          ‖jetTaylorSampling D k 1 z y.val‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro x
      apply mul_le_mul_right
      unfold witnessEndpointSampledTaylorQuotientRow
      simpa only [← ofReal_norm, norm_mul, hphase, mul_one] using
        (enorm_tsum_le_tsum_enorm (f := fun y : {y // proj y = x} =>
          jetTaylorSampling D k 1 z y.val * witnessEndpointSampledLiftGauge τ α y.val))
    _ = _ := by
      rw [← ENNReal.tsum_fiberwise (fun y : ℤ × ℤ =>
        weight (proj y) * ‖jetTaylorSampling D k 1 z y‖ₑ) proj]
      apply tsum_congr
      intro x
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      rw [show proj y.val = x from y.property]

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. The first Taylor difference of an actual shifted
mode is the finite quotient derivative row on the plateau. The
folding is valid by absolute summability, including at singular twists. -/
theorem witnessEndpoint_sampledTwistedTaylor_quotient_at
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 4) (χ : AddChar Q[Γ] ℂ) (x : Q[Γ]) (z : ℤ × ℤ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let q := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor α, χ)
    let p : ℂ := ⟨q.1, q.2⟩
    let R := JetSamplingKernel.plateau D.shell k
    ‖p‖ ≤ R → R ≤ Real.pi →
    let charge := finiteVolumeBBFCharge α χ
    witnessEndpointSampledLiftGauge τ α z * charge (x + (z : Q[Γ])) - charge x =
      jetDirectionalMultiplier α ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ p *
        ∑ y, witnessEndpointSampledTaylorQuotientRow D.shell k Γ τ α z y * charge (x + y) := by
  intro q p R hp hR charge
  let : JetSamplingKernel := jetF54SamplingKernel D
  let phase := witnessEndpointSampledLiftGauge τ α
  have hphase (y : ℤ × ℤ) : ‖phase y‖ = 1 := by
    unfold phase witnessEndpointSampledLiftGauge
    split_ifs <;> simp [hτ]
  let proj (y : ℤ × ℤ) := (y : Q[Γ])
  let f (y : ℤ × ℤ) := jetTaylorSampling D.shell k 1 z y * (phase y * charge (x + proj y))
  have hf : Summable (fun y => ‖f y‖) := by
    simp only [f, norm_mul, hphase, AddChar.norm_apply, mul_one]
    exact jetTaylorSampling_summable_norm D.shell k 1 (jetF54SamplingKernel_valid D k) z
  rw [witnessEndpoint_sampledTwistedTaylor_at D k Γ τ hτ α χ x z hp hR]
  congr 1
  change (∑' y, f y) = _
  rw [← tsum_fintype (L := SummationFilter.unconditional _)
    (f := fun y : Q[Γ] => witnessEndpointSampledTaylorQuotientRow D.shell k Γ τ α z y * charge (x + y)),
    ← (hf.of_norm.hasSum.tsum_fiberwise proj).tsum_eq]
  apply tsum_congr
  intro y
  unfold witnessEndpointSampledTaylorQuotientRow
  rw [← tsum_mul_right]
  apply tsum_congr
  intro v
  dsimp only [f]
  rw [show proj v.val = y from v.property]
  ring

end TiltedIsing.Impl.Transfer

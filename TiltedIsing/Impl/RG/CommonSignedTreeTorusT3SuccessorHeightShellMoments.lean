-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Fourier bounds for the anchored order-two shell comparison -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The forward Fourier phase at a continuum or embedded lattice displacement. -/
noncomputable def packet8ForwardPhase (p x : Plane) : ℂ :=
  Complex.exp (Complex.I * ((-inner ℝ p x : ℝ) : ℂ))

private theorem norm_phase (p x : Plane) : ‖packet8ForwardPhase p x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem norm_phase_sub_one_le (p x : Plane) :
    ‖packet8ForwardPhase p x - 1‖ ≤ ‖p‖ * ‖x‖ := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_neg]
  exact norm_inner_le_norm p x

/-- The anchored Fourier multiplier uses the forward phase. The carrier and
its measure determine the normalizations of the spatial sum or integral. -/
noncomputable def packet8AnchoredFourier {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (position : X → Plane) (kernel : X → ℂ) (p : Plane) : ℂ :=
  ∫ x, packet8ForwardPhase p (position x) * kernel x ∂μ

/-- The mass bounds the Fourier multiplier at zero and its bounded difference.
The anchored first moment bounds the difference linearly in momentum. -/
theorem packet8AnchoredFourier_bounds {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (position : X → Plane) (hpos : Measurable position)
    (kernel : X → ℂ) (hK : Integrable kernel μ)
    (hMoment : Integrable (fun x => ‖position x‖ * ‖kernel x‖) μ) (p : Plane) :
    ‖packet8AnchoredFourier μ position kernel 0‖ ≤ ∫ x, ‖kernel x‖ ∂μ ∧
    ‖packet8AnchoredFourier μ position kernel p - packet8AnchoredFourier μ position kernel 0‖ ≤
      2 * ∫ x, ‖kernel x‖ ∂μ ∧
    ‖packet8AnchoredFourier μ position kernel p - packet8AnchoredFourier μ position kernel 0‖ ≤
      ‖p‖ * ∫ x, ‖position x‖ * ‖kernel x‖ ∂μ := by
  have h0 : packet8AnchoredFourier μ position kernel 0 = ∫ x, kernel x ∂μ := by
    simp [packet8AnchoredFourier, packet8ForwardPhase]
  have hp : Integrable (fun x => packet8ForwardPhase p (position x) * kernel x) μ := by
    have hcont : Continuous (packet8ForwardPhase p) := by
      unfold packet8ForwardPhase
      fun_prop
    exact hK.bdd_mul (hcont.measurable.comp hpos).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_phase p (position x)).le)
  have hdiff : packet8AnchoredFourier μ position kernel p - packet8AnchoredFourier μ position kernel 0 =
      ∫ x, (packet8ForwardPhase p (position x) - 1) * kernel x ∂μ := by
    rw [h0, packet8AnchoredFourier, ← integral_sub hp hK]
    simp only [sub_mul, one_mul]
  have hint : Integrable (fun x => (packet8ForwardPhase p (position x) - 1) * kernel x) μ := by
    refine (hp.sub hK).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, sub_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    exact norm_integral_le_integral_norm _
  · rw [hdiff, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm (hK.norm.const_mul 2)
      fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_phase, norm_one]
    norm_num
  · rw [hdiff, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono hint.norm (hMoment.const_mul ‖p‖) fun x => ?_)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_phase_sub_one_le p (position x)) (norm_nonneg _)

/-- The integer displacement in the momentum chart used for the shell comparison. -/
def packet8LatticePosition (x : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)]

/-- Signed difference of anchored kernels on their two position carriers.
Counting measure includes the lattice point at zero. The continuum measure
may include a contact atom at zero in addition to Lebesgue measure. -/
noncomputable def packet8SignedShellMultiplier (L : ℤ × ℤ → ℂ) (μ : Measure Plane)
    (C : Plane → ℂ) (p : Plane) : ℂ :=
  packet8AnchoredFourier Measure.count packet8LatticePosition L p -
    packet8AnchoredFourier μ id C p

/-- The mass and first moment of the two residual kernels after matching the
common local contributions give the two multiplier bounds in eq. (5.73) [`eq:two-density-shell`].
Each spatial bound is taken on its own carrier before subtraction. -/
theorem packet8SignedShellMultiplier_bounds_of_anchoredMoments
    (L : ℤ × ℤ → ℂ) (μ : Measure Plane) (C : Plane → ℂ) {s B : ℝ}
    (hs : 0 < s)
    (hL : Integrable L Measure.count) (hC : Integrable C μ)
    (hML : Integrable (fun x => ‖packet8LatticePosition x‖ * ‖L x‖) Measure.count)
    (hMC : Integrable (fun x => ‖x‖ * ‖C x‖) μ)
    (hMass : (∫ x, ‖L x‖ ∂Measure.count) + (∫ x, ‖C x‖ ∂μ) ≤ B)
    (hMoment : (∫ x, ‖packet8LatticePosition x‖ * ‖L x‖ ∂Measure.count) +
      (∫ x, ‖x‖ * ‖C x‖ ∂μ) ≤ B / s) :
    ‖packet8SignedShellMultiplier L μ C 0‖ ≤ B ∧
    ∀ p : Plane,
      ‖packet8SignedShellMultiplier L μ C p - packet8SignedShellMultiplier L μ C 0‖ ≤
        (2 * B) * min 1 (‖p‖ / s) := by
  have hl := packet8AnchoredFourier_bounds Measure.count packet8LatticePosition
    (measurable_of_countable packet8LatticePosition) L hL hML
  have hc := packet8AnchoredFourier_bounds μ id measurable_id C hC hMC
  have hB : 0 ≤ B :=
    (add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)).trans hMass
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add (hl 0).1 (hc 0).1).trans hMass)
  intro p
  unfold packet8SignedShellMultiplier
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * B), mul_one]
  apply le_min
  · calc
      _ ≤ 2 * (∫ x, ‖L x‖ ∂Measure.count) + 2 * (∫ x, ‖C x‖ ∂μ) :=
        add_le_add (hl p).2.1 (hc p).2.1
      _ ≤ 2 * B := by rw [← mul_add]; gcongr
  · calc
      _ ≤ ‖p‖ * (∫ x, ‖packet8LatticePosition x‖ * ‖L x‖ ∂Measure.count) +
          ‖p‖ * (∫ x, ‖x‖ * ‖C x‖ ∂μ) := add_le_add (hl p).2.2 (hc p).2.2
      _ ≤ ‖p‖ * (B / s) := by rw [← mul_add]; gcongr
      _ = B * (‖p‖ / s) := by ring
      _ ≤ (2 * B) * (‖p‖ / s) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) hs.le)

/-- A continuum contact at the anchor is momentum-independent, so it
contributes to the mass bound at zero and cancels in the first difference. -/
theorem packet8AnchoredFourier_dirac_zero (K : Plane → ℂ) (p : Plane) :
    packet8AnchoredFourier (Measure.dirac 0) id K p = K 0 := by
  simp [packet8AnchoredFourier, packet8ForwardPhase, integral_dirac]

/-- The spatial weight retained along a path connecting the two sources
at shell scale `s` (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]). -/
noncomputable def packet8ConnectingWeight (a s : ℝ) (x : Plane) : ℝ :=
  Real.exp (a * Real.sqrt (s * ‖x‖))

private theorem moments_of_connectingWeight {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (position : X → Plane) (hpos : Measurable position)
    (R : X → ℂ) (hR : AEStronglyMeasurable R μ) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hW : Integrable (fun x => packet8ConnectingWeight a s (position x) * ‖R x‖) μ) :
    let W := ∫ x, packet8ConnectingWeight a s (position x) * ‖R x‖ ∂μ
    Integrable R μ ∧ Integrable (fun x => ‖position x‖ * ‖R x‖) μ ∧
    (∫ x, ‖R x‖ ∂μ) ≤ W ∧ (∫ x, ‖position x‖ * ‖R x‖ ∂μ) ≤ (2 / a ^ 2 / s) * W := by
  intro W
  have hmass x : ‖R x‖ ≤ packet8ConnectingWeight a s (position x) * ‖R x‖ := by
    have hweight : 1 ≤ packet8ConnectingWeight a s (position x) := by
      unfold packet8ConnectingWeight
      exact Real.one_le_exp (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight (norm_nonneg (R x))
  have hmoment x : ‖position x‖ * ‖R x‖ ≤
      (2 / a ^ 2 / s) * (packet8ConnectingWeight a s (position x) * ‖R x‖) := by
    have h := Real.pow_div_factorial_le_exp (a * Real.sqrt (s * ‖position x‖))
      (by positivity) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at h
    change a ^ 2 * (s * ‖position x‖) / 2 ≤ packet8ConnectingWeight a s (position x) at h
    have hle : ‖position x‖ ≤ (2 / a ^ 2 / s) * packet8ConnectingWeight a s (position x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs, div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos ha _)]
      nlinarith only [h]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle (norm_nonneg (R x))
  have hI := hW.mono' hR (Eventually.of_forall hmass)
  have hK := (hW.const_mul (2 / a ^ 2 / s))
  have hiM : Integrable (fun x => ‖position x‖ * ‖R x‖) μ :=
    hK.mono' (hpos.norm.aestronglyMeasurable.mul hR.norm) (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (by positivity)).trans_le (hmoment x))
  exact ⟨hI, hiM, integral_mono hI.norm hW hmass,
    (integral_mono hiM hK hmoment).trans_eq (integral_const_mul _ _)⟩

/-- The common bound on the lattice and continuum residual masses with a
reserved connecting weight gives the two order-two multiplier bounds.
The continuum measure can include the contact atom. -/
theorem packet8SignedShellMultiplier_bounds_of_connectingWeight
    (L : ℤ × ℤ → ℂ) (μ : Measure Plane) (C : Plane → ℂ)
    {a s B : ℝ} (ha : 0 < a) (hs : 0 < s) (hC : AEStronglyMeasurable C μ)
    (hWL : Integrable (fun x => packet8ConnectingWeight a s (packet8LatticePosition x) * ‖L x‖)
      Measure.count)
    (hWC : Integrable (fun x => packet8ConnectingWeight a s x * ‖C x‖) μ)
    (hMass : (∫ x, packet8ConnectingWeight a s (packet8LatticePosition x) * ‖L x‖ ∂Measure.count) +
        (∫ x, packet8ConnectingWeight a s x * ‖C x‖ ∂μ) ≤ B) :
    let K := max 1 (2 / a ^ 2) * B
    ‖packet8SignedShellMultiplier L μ C 0‖ ≤ K ∧
    ∀ p : Plane, ‖packet8SignedShellMultiplier L μ C p - packet8SignedShellMultiplier L μ C 0‖ ≤
      (2 * K) * min 1 (‖p‖ / s) := by
  intro K
  have hWL₀ := integral_nonneg (μ := Measure.count)
    (f := fun x => packet8ConnectingWeight a s (packet8LatticePosition x) * ‖L x‖)
    (fun _ => by unfold packet8ConnectingWeight; positivity)
  have hWC₀ := integral_nonneg (μ := μ)
    (f := fun x => packet8ConnectingWeight a s x * ‖C x‖)
    (fun _ => by unfold packet8ConnectingWeight; positivity)
  have hB : 0 ≤ B := (add_nonneg hWL₀ hWC₀).trans hMass
  obtain ⟨hL, hML, hLmass, hLmoment⟩ := moments_of_connectingWeight Measure.count
    packet8LatticePosition (measurable_of_countable _) L
    (measurable_of_countable L).aestronglyMeasurable ha hs hWL
  obtain ⟨hC, hMC, hCmass, hCmoment⟩ :=
    moments_of_connectingWeight μ id measurable_id C hC ha hs hWC
  refine packet8SignedShellMultiplier_bounds_of_anchoredMoments L μ C hs hL hC hML hMC ?_ ?_
  · exact ((add_le_add hLmass hCmass).trans hMass).trans
      (le_mul_of_one_le_left hB (le_max_left _ _))
  · apply (add_le_add hLmoment hCmoment).trans
    rw [← mul_add]
    apply (mul_le_mul_of_nonneg_left hMass (by positivity)).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) hs.le

end TiltedIsing.Impl.RG

end

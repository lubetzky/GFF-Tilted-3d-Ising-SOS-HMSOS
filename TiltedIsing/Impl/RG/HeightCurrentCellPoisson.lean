-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentProfileTransfer
public import TiltedIsing.Impl.Height.TestFourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-! # The cell factor and its inverse Fourier integral (the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise ContDiff FourierTransform RealInnerProductSpace SchwartzMap
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The positive momentum phase in radians. -/
noncomputable def packet10MomentumPhase (p x : Plane) : ℂ :=
  Complex.exp ((inner ℝ p x : ℂ) * Complex.I)

/-- The physical unit cell in the physical momentum convention. -/
def packet10UnitCell : Set Plane := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- Fourier factor from integration over one spatial cell. -/
noncomputable def packet10CellFactor (p : Plane) : ℂ :=
  ∫ v in packet10UnitCell, packet10MomentumPhase p v

private theorem unitCell_measurable : MeasurableSet packet10UnitCell := by
  have heq : packet10UnitCell = ⋂ i : Fin 2, {x : Plane | x i ∈ Ico (0 : ℝ) 1} := by
    ext x
    simp only [packet10UnitCell, mem_ofPred_eq, mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable

/-- Every momentum phase has unit modulus. -/
theorem packet10MomentumPhase_norm (p x : Plane) : ‖packet10MomentumPhase p x‖ = 1 := by
  simp [packet10MomentumPhase, Complex.norm_exp, Complex.mul_re]

private theorem phase_add (p x y : Plane) : packet10MomentumPhase p (x + y) = packet10MomentumPhase p x * packet10MomentumPhase p y := by
  simp only [packet10MomentumPhase, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_smul (c : ℝ) (p x : Plane) : packet10MomentumPhase (c • p) x = packet10MomentumPhase p (c • x) := by
  simp [packet10MomentumPhase, inner_smul_left, inner_smul_right]

/-- The phase average is smooth, by the finite moments of the unit-cell indicator. -/
theorem packet10CellFactor_contDiff : ContDiff ℝ ∞ packet10CellFactor := by
  let f : Plane → ℂ := packet10UnitCell.indicator (fun _ => 1)
  have hmoment (n : ℕ) : Integrable (fun x : Plane => ‖x‖ ^ n * ‖f x‖) := by
    have heq : (fun x : Plane => ‖x‖ ^ n * ‖f x‖) =
        packet10UnitCell.indicator (fun x : Plane => ‖x‖ ^ n) := by
      funext x
      by_cases hx : x ∈ packet10UnitCell <;> simp [f, hx]
    rw [heq, integrable_indicator_iff unitCell_measurable]
    let K : Set Plane := ⋂ i : Fin 2, {x | x i ∈ Icc (0 : ℝ) 1}
    have hK : IsCompact K := by
      have hr : IsCompact (Set.pi (univ : Set (Fin 2)) (fun _ => Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      convert hr.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) using 1
      ext x
      simp only [K, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_const]
      constructor
      · intro hx
        exact ⟨x.ofLp, hx, WithLp.toLp_ofLp 2 x⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    exact (ContinuousOn.integrableOn_compact hK
      (show ContinuousOn (fun x : Plane => ‖x‖ ^ n) K by fun_prop)).mono_set
      (fun x hx => by
        simp only [K, mem_iInter, mem_ofPred_eq]
        exact fun i => ⟨(hx i).1, (hx i).2.le⟩)
  have hs : ContDiff ℝ ∞ (𝓕 f : Plane → ℂ) :=
    Real.contDiff_fourier (fun n _ => hmoment n)
  have heq : packet10CellFactor = fun p : Plane => 𝓕 f ((-(2 * Real.pi)⁻¹) • p) := by
    funext p
    rw [Real.fourier_eq', packet10CellFactor, ← integral_indicator unitCell_measurable]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ packet10UnitCell
    · simp only [f, Set.indicator_of_mem hx, packet10MomentumPhase, smul_eq_mul, mul_one]
      congr 1
      rw [inner_smul_right, real_inner_comm x p]
      push_cast
      field_simp [Real.pi_ne_zero]
    · simp [f, hx]
  rw [heq]
  exact hs.comp (by fun_prop)

/-- The source Fourier transform of a real Schwartz test, as a Schwartz map. -/
noncomputable def packet10TestSpectrum (F : 𝓢(Plane, ℝ)) : 𝓢(Plane, ℂ) :=
  let U := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane)
    (Units.mk0 ((2 * Real.pi)⁻¹) (by positivity))
  (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM F)).compCLMOfContinuousLinearEquiv ℂ U

theorem packet10TestSpectrum_apply (F : 𝓢(Plane, ℝ)) (p : Plane) :
    packet10TestSpectrum F p = logKernelFourierTransform F p := by
  rw [logKernelFourierTransform_eq_mathlib]
  rw [packet10TestSpectrum, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourier_coe]
  rfl

/-- Fourier spectrum of the continuously translated cell average, in radians. -/
noncomputable def packet10CellSpectrum (k : ℕ+) (F : 𝓢(Plane, ℝ)) (p : Plane) : ℂ :=
  packet10CellFactor p * packet10TestSpectrum F (((k : ℕ) : ℝ) • p)

/-- Inverse Fourier integration in the physical momentum convention. -/
noncomputable def packet10InverseMomentum (g : Plane → ℂ) (x : Plane) : ℂ :=
  (((2 * Real.pi : ℝ) ^ 2)⁻¹ : ℝ) • ∫ p, packet10MomentumPhase p x * g p

/-- The physical inverse transform is Mathlib’s inverse after converting radians to cycles. -/
theorem packet10_inverseMomentum_eq_mathlib (g : Plane → ℂ) (x : Plane) :
    packet10InverseMomentum g x = 𝓕⁻ (fun p : Plane => g ((2 * Real.pi) • p)) x := by
  rw [packet10InverseMomentum, Real.fourierInv_eq']
  have h (p : Plane) : Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I) =
      packet10MomentumPhase ((2 * Real.pi) • p) x := by simp [packet10MomentumPhase, inner_smul_left]
  simp_rw [h, smul_eq_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun p => packet10MomentumPhase p x * g p)
    (2 * Real.pi) (hR := by positivity)]
  simp [finrank_euclideanSpace]

/-- Inverting the source Fourier transform recovers the original real test. -/
theorem packet10InverseMomentum_testSpectrum (F : 𝓢(Plane, ℝ)) (x : Plane) :
    packet10InverseMomentum (packet10TestSpectrum F) x = (F x : ℂ) := by
  rw [packet10_inverseMomentum_eq_mathlib]
  have heq : (fun p : Plane => packet10TestSpectrum F ((2 * Real.pi) • p)) =
      ⇑(𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM F) : 𝓢(Plane, ℂ)) := by
    funext p
    rw [packet10TestSpectrum_apply, logKernelFourierTransform_eq_mathlib,
      SchwartzMap.fourier_coe, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rfl
  rw [heq, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rfl

/-- The inverse spectral cell average, before restricting the spatial coordinate to the lattice. -/
theorem packet10InverseMomentum_cellSpectrum (k : ℕ+) (F : 𝓢(Plane, ℝ)) (x : Plane) :
    packet10InverseMomentum (packet10CellSpectrum k F) x =
      ((((k : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) •
        ∫ v in packet10UnitCell, (F ((((k : ℕ) : ℝ)⁻¹) • (x + v)) : ℂ) := by
  let a : ℝ := ((k : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast k.pos
  let s := packet10UnitCell
  let μ := (volume : Measure Plane).restrict s
  let g : Plane → ℂ := fun p => packet10TestSpectrum F (a • p)
  have hg : Integrable g := by
    let U := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane) (Units.mk0 a ha.ne')
    exact ((packet10TestSpectrum F).compCLMOfContinuousLinearEquiv ℂ U).integrable
  have hs : volume s < ⊤ := by
    let K : Set Plane := ⋂ i : Fin 2, {x | x i ∈ Icc (0 : ℝ) 1}
    have hK : IsCompact K := by
      have hr : IsCompact (Set.pi (univ : Set (Fin 2)) (fun _ => Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      convert hr.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) using 1
      ext y
      simp only [K, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_const]
      exact ⟨fun hy => ⟨y.ofLp, hy, WithLp.toLp_ofLp 2 y⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩
    refine (measure_mono (show s ⊆ K from ?_)).trans_lt hK.measure_lt_top
    intro y hy
    simp only [K, mem_iInter, mem_ofPred_eq]
    exact fun i => ⟨(hy i).1, (hy i).2.le⟩
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hs⟩
  let H : Plane × Plane → ℂ := fun pv => packet10MomentumPhase pv.1 (x + pv.2) * g pv.1
  have hH : Integrable H ((volume : Measure Plane).prod μ) := by
    apply (hg.norm.comp_fst μ).mono
    · have hc : Continuous H := by dsimp [H, packet10MomentumPhase, g]; fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with pv
      simp [H, packet10MomentumPhase_norm]
  have hinner (v : Plane) :
      packet10InverseMomentum g (x + v) =
        (a ^ 2)⁻¹ • (F (a⁻¹ • (x + v)) : ℂ) := by
    let h : Plane → ℂ := fun p => packet10MomentumPhase p (a⁻¹ • (x + v)) * packet10TestSpectrum F p
    have hh (p : Plane) : h (a • p) = packet10MomentumPhase p (x + v) * g p := by
      dsimp [h, g]
      rw [phase_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    unfold packet10InverseMomentum
    simp_rw [← hh]
    rw [Measure.integral_comp_smul_of_nonneg volume h a (hR := ha.le), finrank_euclideanSpace,
      Fintype.card_fin, smul_comm]
    exact congrArg ((a ^ 2)⁻¹ • ·) (packet10InverseMomentum_testSpectrum F _)
  change (((2 * Real.pi : ℝ) ^ 2)⁻¹ : ℝ) •
      (∫ p : Plane, packet10MomentumPhase p x * ((∫ v, packet10MomentumPhase p v ∂μ) * g p)) =
    (a ^ 2)⁻¹ • ∫ v, (F (a⁻¹ • (x + v)) : ℂ) ∂μ
  have heq (p : Plane) : packet10MomentumPhase p x * ((∫ v, packet10MomentumPhase p v ∂μ) * g p) =
      ∫ v, H (p, v) ∂μ := by
    simp only [H, phase_add, ← integral_mul_const, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    ring
  simp_rw [heq]
  rw [integral_integral_swap hH, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  exact hinner v

private theorem phase_add_left (p q x : Plane) : packet10MomentumPhase (p + q) x = packet10MomentumPhase p x * packet10MomentumPhase q x := by
  simp only [packet10MomentumPhase, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The continuum inverse cell spectrum, sampled at the lattice site, is the actual cell weight. -/
theorem packet10InverseMomentum_cellWeight (k : ℕ+) (F : 𝓢(Plane, ℝ))
    (z : Fin 2 → ℤ) :
    packet10InverseMomentum (packet10CellSpectrum k F) (referenceLatticePoint z) =
      (heightTestWeight k F (finTwoArrowEquiv ℤ z) : ℂ) := by
  let a : ℝ := ((k : ℕ) : ℝ)
  let x : Plane := referenceLatticePoint z
  have ha : 0 < a := by dsimp [a]; exact_mod_cast k.pos
  have hr : 0 < a⁻¹ := inv_pos.mpr ha
  let T : Plane → Plane := fun v => v + x
  have hcell :
      a⁻¹ • (T '' packet10UnitCell) = heightTestCell k (finTwoArrowEquiv ℤ z) := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', inv_inv]
    have hT : a • y ∈ T '' packet10UnitCell ↔ a • y - x ∈ packet10UnitCell := by
      constructor
      · rintro ⟨v, hv, heq⟩
        convert hv using 1
        rw [← heq]
        exact add_sub_cancel_right v x
      · intro hv
        exact ⟨a • y - x, hv, sub_add_cancel _ _⟩
    rw [hT]
    simp only [packet10UnitCell, heightTestCell, mem_preimage, mem_pi, mem_univ, forall_const,
      mem_ofPred_eq]
    apply forall_congr'
    intro i
    have hz : (if i.val = 0 then (finTwoArrowEquiv ℤ z).1
      else (finTwoArrowEquiv ℤ z).2) = z i := by fin_cases i <;> rfl
    rw [hz]
    simp only [heightTestCoordinateCell, mem_Ico, zsmul_eq_mul, Int.cast_add, Int.cast_one,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change (0 ≤ a * y i - (z i : ℝ) ∧ a * y i - (z i : ℝ) < 1) ↔ _
    constructor
    · intro ⟨hl, hu⟩
      constructor
      · rw [← div_eq_mul_inv]
        exact (div_le_iff₀ ha).mpr (by linarith)
      · rw [← div_eq_mul_inv]
        exact (lt_div_iff₀ ha).mpr (by linarith)
    · intro ⟨hl, hu⟩
      have h₁ := (div_le_iff₀ ha).mp (by simpa only [div_eq_mul_inv] using hl)
      have h₂ := (lt_div_iff₀ ha).mp (by simpa only [div_eq_mul_inv] using hu)
      constructor <;> linarith
  rw [packet10InverseMomentum_cellSpectrum, heightTestWeight, ← integral_complex_ofReal]
  change (a ^ 2)⁻¹ • (∫ v in packet10UnitCell, (F (a⁻¹ • (x + v)) : ℂ)) = _
  simp only [add_comm x]
  change (a ^ 2)⁻¹ • (∫ v in packet10UnitCell, (F (a⁻¹ • (v + x)) : ℂ)) = _
  rw [← (measurePreserving_add_right volume x).setIntegral_image_emb
    (Homeomorph.addRight x).measurableEmbedding
      (fun v : Plane => (F (a⁻¹ • v) : ℂ)) packet10UnitCell]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun v : Plane => (F v : ℂ)) _ hr,
    finrank_euclideanSpace, Fintype.card_fin, hcell, inv_pow, inv_inv, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]

/-- Step (i). The minus-phase forward lattice transform of real Schwartz cell weights is the
physical cell factor times the scaled continuum Fourier transform on the momentum square. -/
theorem packet10_cellPoissonAt {R : ℝ} (k : ℕ+) (F : 𝓢(Plane, ℝ)) (p : Plane)
    (hp : ∀ i, |p i| ≤ Real.pi) (hk : R < Real.pi * ((k : ℕ) : ℝ))
    (hs : Function.support (packet10TestSpectrum F) ⊆ Metric.closedBall 0 R) :
    heightTestFourier k F (-p) =
      packet10CellFactor p * logKernelFourierTransform F (((k : ℕ) : ℝ) • p) := by
  let a : ℝ := ((k : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast k.pos
  let b : Plane := (2 * Real.pi)⁻¹ • p
  let h : Plane → ℂ := fun q => packet10CellFactor (a⁻¹ • q) * packet10TestSpectrum F q
  have hsupp : Function.support h ⊆ Metric.closedBall 0 R :=
    (Function.support_mul_subset_right _ _).trans hs
  have hc : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) hsupp
  have hd : ContDiff ℝ ∞ h :=
    (packet10CellFactor_contDiff.comp (by fun_prop)).mul (packet10TestSpectrum F).smooth'
  let f := hc.toSchwartzMap hd
  let g := packet10ScaledAnnularProfile k p f
  have hg (y : Plane) : g y = packet10CellSpectrum k F ((2 * Real.pi) • (y + b)) := by
    change h ((2 * Real.pi * a) • (y - -b)) = _
    rw [sub_neg_eq_add]
    change packet10CellFactor (a⁻¹ • ((2 * Real.pi * a) • (y + b))) *
      packet10TestSpectrum F ((2 * Real.pi * a) • (y + b)) =
      packet10CellFactor ((2 * Real.pi) • (y + b)) *
      packet10TestSpectrum F (a • ((2 * Real.pi) • (y + b)))
    simp only [smul_smul]
    rw [show a⁻¹ * (2 * Real.pi * a) = 2 * Real.pi by field_simp, mul_comm a]
  have hsample (z : Fin 2 → ℤ) :
      𝓕 g (-referenceLatticePoint z) =
        (heightTestWeight k F (finTwoArrowEquiv ℤ z) : ℂ) *
          heightTestPhase (-p) (finTwoArrowEquiv ℤ z) := by
    let x := referenceLatticePoint z
    have hphase : heightTestPhase (-p) (finTwoArrowEquiv ℤ z) = packet10MomentumPhase (-p) x := by
      simp [heightTestPhase, heightTestAngle, packet10MomentumPhase, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, x, referenceLatticePoint, finTwoArrowEquiv, mul_comm, add_comm]
    have hb : (2 * Real.pi) • b = p := by
      dsimp only [b]
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have hspec (y : Plane) : packet10MomentumPhase ((2 * Real.pi) • (y - b)) x =
        packet10MomentumPhase (-p) x * packet10MomentumPhase ((2 * Real.pi) • y) x := by
      rw [smul_sub, hb, sub_eq_add_neg, add_comm, phase_add_left]
    change 𝓕 g (-x) = _
    rw [← packet10InverseMomentum_cellWeight k F z, hphase, packet10_inverseMomentum_eq_mathlib,
      SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg]
    change 𝓕⁻ (⇑g) x = 𝓕⁻ (fun y : Plane => packet10CellSpectrum k F ((2 * Real.pi) • y)) x *
      packet10MomentumPhase (-p) x
    simp only [Real.fourierInv_eq', smul_eq_mul]
    have hexp (y : Plane) :
        Complex.exp (↑(2 * Real.pi * inner ℝ y x) * Complex.I) =
          packet10MomentumPhase ((2 * Real.pi) • y) x := by simp [packet10MomentumPhase, inner_smul_left]
    simp only [hexp, hg]
    rw [← integral_add_right_eq_self
      (fun y : Plane => packet10MomentumPhase ((2 * Real.pi) • y) x *
        packet10CellSpectrum k F ((2 * Real.pi) • (y + b))) (-b), ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    rw [← sub_eq_add_neg, sub_add_cancel, hspec]
    ring
  have hn (z : Fin 2 → ℤ) : referenceLatticePoint (-z) = -referenceLatticePoint z := by
    ext i
    simp [referenceLatticePoint]
  have ht := (packet10_scaledAnnularPoissonAt k p hp hk f hsupp).2
  change (∑' z : Fin 2 → ℤ, 𝓕 g (referenceLatticePoint z)) = f (a • p) at ht
  have ht' := ((Equiv.neg (Fin 2 → ℤ)).tsum_eq (fun z => 𝓕 g (referenceLatticePoint z))).trans ht
  simp only [Equiv.neg_apply, hn, hsample] at ht'
  rw [heightTestFourier, ← (finTwoArrowEquiv ℤ).tsum_eq]
  refine ht'.trans ?_
  change h (a • p) = _
  simp only [h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, packet10TestSpectrum_apply]
  rfl

/-- A single threshold works on the whole momentum square. -/
theorem packet10_cellPoisson_eventually {R : ℝ} (hR : 0 ≤ R) (F : 𝓢(Plane, ℝ))
    (hs : Function.support (packet10TestSpectrum F) ⊆ Metric.closedBall 0 R) :
    ∃ k₀ : ℕ+, ∀ k : ℕ+, k₀ ≤ k → ∀ p : Plane, (∀ i, |p i| ≤ Real.pi) →
      heightTestFourier k F (-p) =
        packet10CellFactor p * logKernelFourierTransform F (((k : ℕ) : ℝ) • p) := by
  obtain ⟨k₀, hk₀⟩ := packet10_annularNoAlias_eventually hR
  exact ⟨k₀, fun k hk p hp => packet10_cellPoissonAt k F p hp (hk₀ k hk) hs⟩

end TiltedIsing.Impl.RG.Weak51

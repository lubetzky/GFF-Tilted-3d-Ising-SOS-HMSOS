-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic

/-! # `lem:reference-terminal-tail`: the periodization on the ADAPTED torus

The statement (`ReferenceTerminalTailDefs.lean`, `packet9Periodize`,
`packet9TorusSquare`, `packet9PeriodizedL1`) periodizes a profile over the square lattice `L ℤ²` in
the profile coordinate `x`. The source periodizes "on the adapted torus" (§5.7.1 [`sec:sharp-source-flow`]; "square
antiperiodic reference tori in `x'`", §5.7.1 [`sec:sharp-source-flow`]), and the finite-torus kernels `K_{m,L,N}` use `Ĵ` at
`k_d - k_a ∈ M (2π/L) ℤ²` (`gmt20NativeProfileInsertion`), which are the Fourier coefficients of the
periodization over `Λ_L = (Mᵀ)⁻¹ L ℤ²` and NOT over `L ℤ²` unless `M ∈ GL₂(ℤ)`.

This file defines, for `P : GMT20Parameters` (the native model: `P = packet7C3Parameters D`), the
lattice vectors `s_n = (Mᵀ)⁻¹ (n₁ L, n₂ L)`, the fundamental domain `(Mᵀ)⁻¹ [0, L)²`, the periodization
`J_L(x) = ∑_n J(x + s_n)` and its `L¹` and supremum norms, and proves (compiled)

* `packet9AdaptedFundamentalDomain`: the domain is a fundamental domain of `Λ_L`;
* `packet9AdaptedPeriodize_integral`: unfolding, `∫_{F} J_L e = ∫ J e` for `Λ_L`-periodic `e`;
* `packet9AdaptedPeriodize_fourierCoeff` and `packet9AdaptedPeriodize_insertionData`: the Fourier
  coefficients of `J_L` at `k_d - k_a` are `Ĵ(k_d - k_a)`, the data `Jhat w (k_d - k_a)` entering
  `gmt20NativeProfileInsertion` (with `packet9BareProfileFourier`, bare data);
* `packet9AdaptedPeriodize_shift`: `J_L` is `Λ_L`-periodic.

The torus half of clause 3 of `lem:reference-terminal-tail`, the only user of these norms, is dropped
in `ReferenceTerminalTailRepaired.lean`, so no clause of the statement
there uses them.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

section
variable (P : GMT20Parameters)

/-- The point `(Mᵀ)⁻¹ u` of the plane (`GMT20Parameters.chartInvTranspose`): the image of the
square-lattice point `u` under the adapted chart, whose position coordinate is the profile coordinate
`x` of `packet9BareProfileFourier`. -/
noncomputable def packet9AdaptedVec (u : ℝ × ℝ) : ReferenceSamplingPlane :=
  WithLp.toLp 2 ![(P.chartInvTranspose u).1, (P.chartInvTranspose u).2]

/-- The lattice vector `(Mᵀ)⁻¹ (n₁ L, n₂ L)` of the adapted torus `Λ_L = (Mᵀ)⁻¹ L ℤ²` (§5.7.1 [`sec:sharp-source-flow`]: "periodize each profile on the adapted torus"; GMT20Parameters, `chartInvTranspose`: "the torus
of GMT20 is `Λ = (Mᵀ)⁻¹ 𝕋_L`"). For the native model `P = packet7C3Parameters D`. -/
noncomputable def packet9AdaptedShift (L : ℝ) (n : ℤ × ℤ) : ReferenceSamplingPlane :=
  packet9AdaptedVec P ((n.1 : ℝ) * L, (n.2 : ℝ) * L)

/-- The fundamental domain `(Mᵀ)⁻¹ [0, L)²` of `Λ_L`: the points `x` with `Mᵀ x ∈ [0, L)²`. Its
area is `L²` since `det M = 1` (§5.7.1 [`sec:sharp-source-flow`]; not proved here: nothing below uses it). -/
noncomputable def packet9AdaptedTorus (L : ℝ) : Set ReferenceSamplingPlane :=
  {x | 0 ≤ (P.chartTranspose (x 0, x 1)).1 ∧ (P.chartTranspose (x 0, x 1)).1 < L ∧
    0 ≤ (P.chartTranspose (x 0, x 1)).2 ∧ (P.chartTranspose (x 0, x 1)).2 < L}

noncomputable def packet9AdaptedLin (L : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ReferenceSamplingPlane where
  toFun u := packet9AdaptedVec P (L * u 0, L * u 1)
  map_add' u v := by
    ext i; fin_cases i <;>
    simp [packet9AdaptedVec, GMT20Parameters.chartInvTranspose] <;> ring
  map_smul' c u := by
    ext i; fin_cases i <;>
    simp [packet9AdaptedVec, GMT20Parameters.chartInvTranspose] <;> ring

/-- The linear map `x ↦ L⁻¹ Mᵀ x` (auxiliary: the inverse of `packet9AdaptedLin`). -/
noncomputable def packet9AdaptedLinInv (L : ℝ) : ReferenceSamplingPlane →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![L⁻¹ * (P.chartTranspose (x 0, x 1)).1, L⁻¹ * (P.chartTranspose (x 0, x 1)).2]
  map_add' x y := by
    ext i; fin_cases i <;>
    simp [GMT20Parameters.chartTranspose] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;>
    simp [GMT20Parameters.chartTranspose] <;> ring

/-- The linear equivalence `u ↦ (Mᵀ)⁻¹ (L u₁, L u₂)` of `ℝ²` with the plane, for `L ≠ 0`. -/
noncomputable def packet9AdaptedEquiv {L : ℝ} (hL : L ≠ 0) : (Fin 2 → ℝ) ≃ₗ[ℝ] ReferenceSamplingPlane :=
  LinearEquiv.ofLinearMap (packet9AdaptedLin P L) (packet9AdaptedLinInv P L)
    (by
      apply LinearMap.ext; intro x
      ext i
      have h := P.chartInvTranspose_chartTranspose (x 0, x 1)
      fin_cases i <;> simp [packet9AdaptedLin, packet9AdaptedLinInv, packet9AdaptedVec] <;>
        rw [mul_inv_cancel_left₀ hL, mul_inv_cancel_left₀ hL, Prod.mk.eta, h])
    (by
      apply LinearMap.ext; intro u
      ext i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, packet9AdaptedLin, packet9AdaptedLinInv, packet9AdaptedVec,
        LinearMap.coe_mk, AddHom.coe_mk]
      fin_cases i <;> simp [P.chartTranspose_chartInvTranspose, inv_mul_cancel_left₀ hL])

theorem packet9AdaptedEquiv_apply {L : ℝ} (hL : L ≠ 0) (u : Fin 2 → ℝ) :
    packet9AdaptedEquiv P hL u = packet9AdaptedVec P (L * u 0, L * u 1) := rfl

theorem packet9AdaptedEquiv_symm_apply {L : ℝ} (hL : L ≠ 0) (x : ReferenceSamplingPlane) (i : Fin 2) :
    (packet9AdaptedEquiv P hL).symm x i = ![L⁻¹ * (P.chartTranspose (x 0, x 1)).1,
      L⁻¹ * (P.chartTranspose (x 0, x 1)).2] i := rfl

/-- The basis `(Mᵀ)⁻¹ (L, 0), (Mᵀ)⁻¹ (0, L)` of the plane spanning `Λ_L`. -/
noncomputable def packet9AdaptedBasis {L : ℝ} (hL : L ≠ 0) : Module.Basis (Fin 2) ℝ ReferenceSamplingPlane :=
  (Pi.basisFun ℝ (Fin 2)).map (packet9AdaptedEquiv P hL)

theorem packet9AdaptedBasis_repr {L : ℝ} (hL : L ≠ 0) (x : ReferenceSamplingPlane) (i : Fin 2) :
    (packet9AdaptedBasis P hL).repr x i = (packet9AdaptedEquiv P hL).symm x i := by
  simp [packet9AdaptedBasis]

theorem packet9AdaptedBasis_apply {L : ℝ} (hL : L ≠ 0) (i : Fin 2) :
    packet9AdaptedBasis P hL i = packet9AdaptedEquiv P hL (Pi.single i 1) := by
  simp [packet9AdaptedBasis]

/-- The concrete torus `packet9AdaptedTorus` is Mathlib's `ZSpan.fundamentalDomain` of the basis. -/
theorem packet9AdaptedTorus_eq_fundamentalDomain {L : ℝ} (hL : 0 < L) :
    packet9AdaptedTorus P L = ZSpan.fundamentalDomain (packet9AdaptedBasis P hL.ne') := by
  ext x
  simp only [packet9AdaptedTorus, Set.mem_ofPred_eq, ZSpan.mem_fundamentalDomain, Fin.forall_fin_two,
    packet9AdaptedBasis_repr, packet9AdaptedEquiv_symm_apply, Set.mem_Ico]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have key : ∀ c : ℝ, (0 ≤ L⁻¹ * c ∧ L⁻¹ * c < 1) ↔ (0 ≤ c ∧ c < L) := by
    intro c
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hL)).mp h1
      · have := (inv_mul_lt_iff₀ hL).mp (by simpa using h2); linarith
    · rintro ⟨h1, h2⟩
      exact ⟨mul_nonneg (inv_pos.mpr hL).le h1, by rw [inv_mul_lt_iff₀ hL]; linarith⟩
  rw [key, key]; tauto

/-- The lattice vector `s_n` is the image of the coordinate vector `n` under `packet9AdaptedEquiv`. -/
theorem packet9AdaptedShift_eq {L : ℝ} (hL : L ≠ 0) (n : ℤ × ℤ) :
    packet9AdaptedShift P L n = packet9AdaptedEquiv P hL ![(n.1 : ℝ), (n.2 : ℝ)] := by
  simp only [packet9AdaptedShift, packet9AdaptedEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm L, mul_comm L]

/-- The lattice `Λ_L` as the `ℤ`-span of the basis. -/
noncomputable def packet9AdaptedLattice {L : ℝ} (hL : L ≠ 0) : AddSubgroup ReferenceSamplingPlane :=
  (Submodule.span ℤ (Set.range (packet9AdaptedBasis P hL))).toAddSubgroup

/-- Every `s_n` lies in `Λ_L`. -/
theorem packet9AdaptedShift_mem {L : ℝ} (hL : L ≠ 0) (n : ℤ × ℤ) :
    packet9AdaptedShift P L n ∈ packet9AdaptedLattice P hL := by
  have h : packet9AdaptedShift P L n = n.1 • packet9AdaptedBasis P hL 0 + n.2 • packet9AdaptedBasis P hL 1 := by
    rw [packet9AdaptedShift_eq P hL, packet9AdaptedBasis_apply, packet9AdaptedBasis_apply, ← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    ext i; fin_cases i <;> simp
  rw [h]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The map `n ↦ s_n` is injective. -/
theorem packet9AdaptedShift_injective {L : ℝ} (hL : L ≠ 0) : Function.Injective (packet9AdaptedShift P L) := by
  intro n n' h
  rw [packet9AdaptedShift_eq P hL, packet9AdaptedShift_eq P hL] at h
  have h' := (packet9AdaptedEquiv P hL).injective h
  have e0 := congrFun h' 0
  have e1 := congrFun h' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_inj] at e0 e1
  exact Prod.ext e0 e1

/-- The map `n ↦ s_n` is onto `Λ_L`. -/
theorem packet9AdaptedShift_surjective {L : ℝ} (hL : L ≠ 0) (g : packet9AdaptedLattice P hL) :
    ∃ n : ℤ × ℤ, packet9AdaptedShift P L n = g := by
  obtain ⟨g, hg⟩ := g
  have hg' : g ∈ Submodule.span ℤ (Set.range (packet9AdaptedBasis P hL)) := hg
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hg'
  refine ⟨(c 0, c 1), ?_⟩
  show packet9AdaptedShift P L (c 0, c 1) = g
  rw [← hc, Fin.sum_univ_two, packet9AdaptedShift_eq P hL, packet9AdaptedBasis_apply, packet9AdaptedBasis_apply,
    ← map_zsmul, ← map_zsmul, ← map_add]
  congr 1
  ext i; fin_cases i <;> simp

/-- The indexing `ℤ² ≃ Λ_L`, `n ↦ s_n`. -/
noncomputable def packet9AdaptedShiftEquiv {L : ℝ} (hL : L ≠ 0) : ℤ × ℤ ≃ packet9AdaptedLattice P hL :=
  Equiv.ofBijective (fun n => ⟨packet9AdaptedShift P L n, packet9AdaptedShift_mem P hL n⟩)
    ⟨fun n n' h => packet9AdaptedShift_injective P hL (congrArg Subtype.val h),
      fun g => by
        obtain ⟨n, hn⟩ := packet9AdaptedShift_surjective P hL g
        exact ⟨n, Subtype.ext hn⟩⟩

theorem packet9AdaptedShiftEquiv_apply {L : ℝ} (hL : L ≠ 0) (n : ℤ × ℤ) :
    ((packet9AdaptedShiftEquiv P hL n : packet9AdaptedLattice P hL) : ReferenceSamplingPlane) =
      packet9AdaptedShift P L n := rfl

/-- `packet9AdaptedTorus` is a fundamental domain of `Λ_L` for Lebesgue measure. -/
theorem packet9AdaptedFundamentalDomain {L : ℝ} (hL : 0 < L) :
    IsAddFundamentalDomain (packet9AdaptedLattice P hL.ne') (packet9AdaptedTorus P L) volume := by
  rw [packet9AdaptedTorus_eq_fundamentalDomain P hL]
  exact ZSpan.isAddFundamentalDomain' (packet9AdaptedBasis P hL.ne') volume

/-- **D1.** The periodization `J_L(x) = ∑_{n ∈ ℤ²} J(x + (Mᵀ)⁻¹ (n₁ L, n₂ L))` of a profile on the
adapted torus `Λ_L`, in place of the square-lattice periodization
`packet9Periodize`, which is the periodization on `L ℤ²` and differs from this one unless
`M ∈ GL₂(ℤ)`. -/
noncomputable def packet9AdaptedPeriodize (L : ℝ) (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (x : ReferenceSamplingPlane) : ℂ :=
  ∑' n : ℤ × ℤ, f (x + packet9AdaptedShift P L n)

/-- **Unfolding.** For a `Λ_L`-periodic bounded continuous function `e`, the integral over the
fundamental domain of `J_L · e` is the integral of `J · e` over the plane (Schwartz `J`). -/
theorem packet9AdaptedPeriodize_integral {L : ℝ} (hL : 0 < L) (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (e : ReferenceSamplingPlane → ℂ) (he : Continuous e) (hb : ∀ x, ‖e x‖ ≤ 1)
    (hper : ∀ n : ℤ × ℤ, ∀ x, e (packet9AdaptedShift P L n + x) = e x) :
    ∫ x in packet9AdaptedTorus P L, packet9AdaptedPeriodize P L f x * e x = ∫ x, f x * e x := by
  have hF := packet9AdaptedFundamentalDomain P hL
  have : Countable (packet9AdaptedLattice P hL.ne') :=
    (packet9AdaptedShiftEquiv P hL.ne').countable_iff.mp inferInstance
  have hint : Integrable (fun x => f x * e x) volume :=
    f.integrable.mul_bdd he.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  rw [hF.integral_eq_tsum'' _ hint, ← (packet9AdaptedShiftEquiv P hL.ne').tsum_eq]
  have h1 : ∀ n : ℤ × ℤ, ∫ x in packet9AdaptedTorus P L,
      f ((packet9AdaptedShiftEquiv P hL.ne' n : packet9AdaptedLattice P hL.ne') +ᵥ x) *
        e ((packet9AdaptedShiftEquiv P hL.ne' n : packet9AdaptedLattice P hL.ne') +ᵥ x) =
      ∫ x in packet9AdaptedTorus P L, f (x + packet9AdaptedShift P L n) * e x := by
    intro n
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [AddSubgroup.vadd_def, vadd_eq_add, packet9AdaptedShiftEquiv_apply]
    rw [hper, add_comm (packet9AdaptedShift P L n) x]
  simp_rw [h1]
  simp only [packet9AdaptedPeriodize, ← tsum_mul_right]
  refine integral_tsum (fun n => ?_) ?_
  · exact ((f.continuous.comp (continuous_id.add continuous_const)).mul he).aestronglyMeasurable
  · have hle : ∑' n : ℤ × ℤ, ∫⁻ x in packet9AdaptedTorus P L, ‖f (x + packet9AdaptedShift P L n) * e x‖ₑ ≤
        ∑' n : ℤ × ℤ, ∫⁻ x in packet9AdaptedTorus P L, ‖f (x + packet9AdaptedShift P L n)‖ₑ :=
      ENNReal.tsum_le_tsum fun n => lintegral_mono fun x => by
        rw [enorm_mul]
        calc ‖f (x + packet9AdaptedShift P L n)‖ₑ * ‖e x‖ₑ
            ≤ ‖f (x + packet9AdaptedShift P L n)‖ₑ * 1 := by
              gcongr
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_one.mpr (hb x)
          _ = _ := mul_one _
    have heq : ∑' n : ℤ × ℤ, ∫⁻ x in packet9AdaptedTorus P L, ‖f (x + packet9AdaptedShift P L n)‖ₑ =
        ∫⁻ x, ‖f x‖ₑ := by
      rw [hF.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ), ← (packet9AdaptedShiftEquiv P hL.ne').tsum_eq]
      refine tsum_congr fun n => ?_
      refine lintegral_congr fun x => ?_
      simp only [AddSubgroup.vadd_def, vadd_eq_add, packet9AdaptedShiftEquiv_apply]
      rw [add_comm (packet9AdaptedShift P L n) x]
    refine ne_of_lt (hle.trans_lt ?_)
    rw [heq]
    exact f.integrable.2

/-- The momentum difference of two antiperiodic modes is `M (2π/L)(d - a)`, a point of
`M (2π/L) ℤ²`. -/
theorem packet9_modeMomentum_sub (L : ℝ) (a d : ℤ × ℤ) :
    P.modeMomentum L d - P.modeMomentum L a =
      P.chart (2 * Real.pi / L * ((d.1 - a.1 : ℤ) : ℝ), 2 * Real.pi / L * ((d.2 - a.2 : ℤ) : ℝ)) := by
  ext <;> simp [GMT20Parameters.modeMomentum, GMT20Parameters.chart, GMT20Parameters.adaptedMode] <;> ring

/-- The phase `k·s_n` of a mode difference `k = k_d - k_a` at a lattice vector `s_n` of `Λ_L` is in
`2π ℤ` (duality of `M` and `(Mᵀ)⁻¹`, `dot_chart_chartInvTranspose`). -/
theorem packet9_dot_modeMomentum_sub_adaptedShift (L : ℝ) (hL : L ≠ 0) (a d n : ℤ × ℤ) :
    GMT20Parameters.dot (P.modeMomentum L d - P.modeMomentum L a)
        ((packet9AdaptedShift P L n) 0, (packet9AdaptedShift P L n) 1) =
      2 * Real.pi * (((d.1 - a.1) * n.1 + (d.2 - a.2) * n.2 : ℤ) : ℝ) := by
  rw [packet9_modeMomentum_sub P]
  have : ((packet9AdaptedShift P L n) 0, (packet9AdaptedShift P L n) 1) =
      P.chartInvTranspose ((n.1 : ℝ) * L, (n.2 : ℝ) * L) := rfl
  rw [this, P.dot_chart_chartInvTranspose]
  simp only [GMT20Parameters.dot]
  push_cast
  field_simp

/-- Mathlib's Fourier transform at `(2π)⁻¹ k` is `Ĵ(k) = ∫ J(x) e^{-i k·x} dx` (the convention of
`packet9BareProfileFourier`). -/
theorem packet9_fourier_eq_integral_exp (f : 𝓢(ReferenceSamplingPlane, ℂ)) (k : ℝ × ℝ) :
    𝓕 (f : ReferenceSamplingPlane → ℂ)
        ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane)) =
      ∫ x, f x * Complex.exp (-(Complex.I * ((GMT20Parameters.dot k (x 0, x 1) : ℝ) : ℂ))) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply]
  rw [mul_comm (f x)]
  congr 2
  simp [PiLp.inner_apply, Fin.sum_univ_two, GMT20Parameters.dot]
  field_simp
  ring

/-- **The Fourier-coefficient lemma.** For the modes `a, d` of the torus of period
`L`, the Fourier coefficient on the adapted torus `Λ_L` of the periodization `J_L` at the momentum
difference `k_d - k_a ∈ M (2π/L) ℤ²` is `Ĵ(k_d - k_a)`, the datum `Jhat w (k_d - k_a)` entering
`gmt20NativeProfileInsertion`. PROVEN (compiled). -/
theorem packet9AdaptedPeriodize_fourierCoeff {L : ℝ} (hL : 0 < L) (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (a d : ℤ × ℤ) :
    ∫ x in packet9AdaptedTorus P L, packet9AdaptedPeriodize P L f x *
        Complex.exp (-(Complex.I * ((GMT20Parameters.dot
          (P.modeMomentum L d - P.modeMomentum L a) (x 0, x 1) : ℝ) : ℂ))) =
      𝓕 (f : ReferenceSamplingPlane → ℂ) ((2 * Real.pi)⁻¹ •
        (WithLp.toLp 2 ![(P.modeMomentum L d - P.modeMomentum L a).1,
          (P.modeMomentum L d - P.modeMomentum L a).2] : ReferenceSamplingPlane)) := by
  rw [packet9_fourier_eq_integral_exp]
  refine packet9AdaptedPeriodize_integral P hL f _ ?_ ?_ ?_
  · unfold GMT20Parameters.dot
    fun_prop
  · intro x
    rw [Complex.norm_exp]
    simp
  · intro n x
    have h1 := packet9_dot_modeMomentum_sub_adaptedShift P L hL.ne' a d n
    have h2 : GMT20Parameters.dot (P.modeMomentum L d - P.modeMomentum L a)
        ((packet9AdaptedShift P L n + x) 0, (packet9AdaptedShift P L n + x) 1) =
        GMT20Parameters.dot (P.modeMomentum L d - P.modeMomentum L a)
          ((packet9AdaptedShift P L n) 0, (packet9AdaptedShift P L n) 1) +
        GMT20Parameters.dot (P.modeMomentum L d - P.modeMomentum L a) (x 0, x 1) := by
      simp only [GMT20Parameters.dot, PiLp.add_apply]
      ring
    rw [h2, h1]
    push_cast
    rw [mul_add, neg_add, Complex.exp_add]
    have h3 : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (((d.1 : ℂ) - a.1) * n.1 + ((d.2 : ℂ) - a.2) * n.2)))) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-((d.1 - a.1) * n.1 + (d.2 - a.2) * n.2 : ℤ))
      rw [← this]
      congr 1
      push_cast
      ring
    rw [h3, one_mul]

/-- `J_L` is `Λ_L`-periodic: the periodization is invariant under every lattice vector `s_m`. -/
theorem packet9AdaptedPeriodize_shift (L : ℝ) (f : 𝓢(ReferenceSamplingPlane, ℂ)) (m : ℤ × ℤ)
    (x : ReferenceSamplingPlane) :
    packet9AdaptedPeriodize P L f (x + packet9AdaptedShift P L m) =
      packet9AdaptedPeriodize P L f x := by
  unfold packet9AdaptedPeriodize
  have hs : ∀ n : ℤ × ℤ, packet9AdaptedShift P L (m + n) =
      packet9AdaptedShift P L m + packet9AdaptedShift P L n := by
    intro n
    ext i; fin_cases i <;>
    simp [packet9AdaptedShift, packet9AdaptedVec, GMT20Parameters.chartInvTranspose] <;> ring
  have := (Equiv.addLeft m).tsum_eq (fun n : ℤ × ℤ => f (x + packet9AdaptedShift P L n))
  rw [← this]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addLeft, hs, add_assoc]

/-- `‖J_L‖₁`: the `L¹` norm of the periodization on the fundamental domain of the adapted torus
(Lemma 5.51 [`lem:reference-terminal-tail`]; the integral over a fundamental domain of `Λ_L`, whose area is `L²`
since `det M = 1`). -/
noncomputable def packet9AdaptedPeriodizedL1 (L : ℝ) (f : 𝓢(ReferenceSamplingPlane, ℂ)) : ℝ :=
  ∫ x in packet9AdaptedTorus P L, ‖packet9AdaptedPeriodize P L f x‖

/-- `‖J_L‖_∞`: the supremum of the periodization (finite for a Schwartz profile). -/
noncomputable def packet9AdaptedPeriodizedSup (L : ℝ) (f : 𝓢(ReferenceSamplingPlane, ℂ)) : ℝ :=
  ⨆ x, ‖packet9AdaptedPeriodize P L f x‖

end

/-- **The datum of `gmt20NativeProfileInsertion` is the Fourier coefficient on the adapted torus.**
For the native model of `D`, the profile `J i ω` (with `ω = decide (w = 1)`, the chirality
dictionary of `packet9BareProfileFourier`) periodized over the adapted torus has Fourier coefficient
`∫_{(Mᵀ)⁻¹ [0,L)²} J_L(x) e^{-i k·x} dx = Ĵ(k)` at `k = k_d - k_a`, the momentum difference of the
modes `a, d`; the right-hand side is `Jhat w (k_d - k_a)` for the bare data
`packet9BareProfileFourier J (fun _ => 1)`, as in `gmt20NativeProfileInsertion`. PROVEN. -/
theorem packet9AdaptedPeriodize_insertionData (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 0 < L) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (i : Fin m) (w : ℤˣ)
    (a d : ℤ × ℤ) :
    ∫ x in packet9AdaptedTorus (packet7C3Parameters D) L,
        packet9AdaptedPeriodize (packet7C3Parameters D) L (J i (decide (w = 1))) x *
          Complex.exp (-(Complex.I * ((GMT20Parameters.dot
            ((packet7C3Parameters D).modeMomentum L d - (packet7C3Parameters D).modeMomentum L a)
            (x 0, x 1) : ℝ) : ℂ))) =
      packet9BareProfileFourier J (fun _ => 1) i w
        ((packet7C3Parameters D).modeMomentum L d - (packet7C3Parameters D).modeMomentum L a) := by
  rw [packet9AdaptedPeriodize_fourierCoeff _ hL]
  simp [packet9BareProfileFourier]

end TiltedIsing.Impl.RG.Weak51

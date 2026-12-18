-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridTests
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Kinetic secants and ordered quartics on the physical shifted grid -/

public section

namespace TiltedIsing.Impl.RG

open Filter Asymptotics
open scoped Topology

/-- The actual principal flavor momentum approximates an interior
relative test point within one reciprocal cell on any bounded-shape
torus. The estimate is uniform over unit twists (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem exists_finiteVolumeBBFGridMomentum_dist_le
    (T : RGTorusShape) [Fintype ((ℤ × ℤ) ⧸ rgPeriodLattice T.basis)]
    {C : ℝ} (hC : 0 < C) (hshape : rgTorusShapeNorm T ≤ C)
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ z, ‖θ z‖ = 1)
    (w : Fin 2) (x : ℝ × ℝ) :
    let mesh := 2 * Real.pi * C / (T.scale : ℝ)
    ‖x‖ + mesh < Real.pi →
    ∃ χ : AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice T.basis) ℂ,
      dist (finiteVolumeBBFGridMomentum (rgPeriodLattice T.basis)
        (finiteVolumeBBFFlavorTwist p θ) (w, χ)) x ≤ mesh := by
  intro mesh hx
  obtain ⟨χ, m, hm⟩ := exists_mem_coefficientRgReciprocalCell_periodic T.basis θ hθ (p w) x
  let q := infraredCharacterMomentum (infraredShiftedCharacter (rgPeriodLattice T.basis) θ χ) +
    coefficientRgBrillouinShift m - p w
  have hq : dist x q ≤ mesh := (coefficientRgReciprocalCell_bounded_shape T hC hshape q).2.1 x hm
  have hi : ‖q‖ < Real.pi := by
    have he := calc
      ‖q‖ = ‖(q - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - x‖ + ‖x‖ := norm_add_le _ _
      _ = dist x q + ‖x‖ := by rw [dist_comm, dist_eq_norm]
    linarith
  refine ⟨χ, ?_⟩
  rw [finiteVolumeBBFGridMomentum_eq_physical_lift_of_norm_lt
    (rgPeriodLattice T.basis) p θ hθ w χ m hi, dist_comm]
  exact hq

/-- One choice of actual shifted plus modes gives a kinetic secant in
the first coordinate direction. The two momenta are at most of order
their chosen spacing, while the mesh error is of smaller order. A
minus mode can be selected on the very same sequence for the ordered
quartic, pairing the same momentum on the black and white legs of
each flavor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgSampledGridSecant_of_cofinal
    (T : ℕ → RGTorusShape)
    [∀ N, Fintype ((ℤ × ℤ) ⧸ rgPeriodLattice (T N).basis)]
    {C : ℝ} (hC : 0 < C) (hshape : ∀ N, rgTorusShapeNorm (T N) ≤ C)
    (hscale : Tendsto (fun N => ((T N).scale : ℝ)) atTop atTop)
    (θ : ℕ → AddChar (ℤ × ℤ) ℂ) (hθ : ∀ N z, ‖θ N z‖ = 1)
    (p : Fin 2 → ℝ × ℝ) :
    let size (N : ℕ) : ℝ := (T N).scale
    let u (N : ℕ) := (Real.sqrt (size N))⁻¹
    ∃ c₀ c₁ c₄ : ∀ N, AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice (T N).basis) ℂ,
      let q N (w : Fin 2) χ := finiteVolumeBBFGridMomentum (rgPeriodLattice (T N).basis)
        (finiteVolumeBBFFlavorTwist p (θ N)) (w, χ)
      let q₀ N := q N 0 (c₀ N)
      let q₁ N := q N 0 (c₁ N)
      let q₄ N := q N 1 (c₄ N)
      (∀ N, 0 < u N) ∧ Tendsto q₀ atTop (𝓝 0) ∧ Tendsto q₁ atTop (𝓝 0) ∧
      Tendsto q₄ atTop (𝓝 0) ∧ q₀ =O[atTop] u ∧ q₁ =O[atTop] u ∧
      Tendsto (fun N => (u N)⁻¹ • (q₁ N - q₀ N)) atTop (𝓝 (jetMomentumBasis 0)) := by
  classical
  intro size u
  let e := jetMomentumBasis 0
  let a := 2 * Real.pi * C
  let mesh (N : ℕ) := a / size N
  let q N (w : Fin 2) χ := finiteVolumeBBFGridMomentum (rgPeriodLattice (T N).basis)
    (finiteVolumeBBFFlavorTwist p (θ N)) (w, χ)
  have ha : 0 ≤ a := by positivity
  have hs (N : ℕ) : 0 < size N := by dsimp [size]; exact_mod_cast (T N).scale.pos
  have hu (N : ℕ) : 0 < u N := inv_pos.mpr (Real.sqrt_pos.2 (hs N))
  have hlim : Tendsto u atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hscale).inv_tendsto_atTop
  have hm : Tendsto mesh atTop (𝓝 0) := by
    have hsize : Tendsto size atTop atTop := hscale
    simpa only [mesh, div_eq_mul_inv, mul_zero, Pi.inv_apply] using hsize.inv_tendsto_atTop.const_mul a
  have he : ‖e‖ = 1 := by simp [e, jetMomentumBasis, Prod.norm_def]
  have hdir₀ : Tendsto (fun N => u N • e) atTop (𝓝 0) := by
    simpa only [zero_smul] using hlim.smul_const e
  have hcharts (x : ℕ → ℝ × ℝ) (hx : Tendsto x atTop (𝓝 0)) :
      ∀ᶠ N in atTop, ‖x N‖ + mesh N < Real.pi := by
    exact ((by simpa only [norm_zero, add_zero] using hx.norm.add hm :
      Tendsto (fun N => ‖x N‖ + mesh N) atTop (𝓝 0))).eventually_lt
      tendsto_const_nhds Real.pi_pos
  have hchoose (w : Fin 2) (x : ℕ → ℝ × ℝ) (hx : Tendsto x atTop (𝓝 0)) :
      ∃ c : ∀ N, AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice (T N).basis) ℂ,
        ∀ᶠ N in atTop, ‖q N w (c N) - x N‖ ≤ mesh N := by
    have H (N : ℕ) : ∃ χ, (‖x N‖ + mesh N < Real.pi →
        dist (q N w χ) (x N) ≤ mesh N) := by
      by_cases h : ‖x N‖ + mesh N < Real.pi
      · obtain ⟨χ, hχ⟩ := exists_finiteVolumeBBFGridMomentum_dist_le
          (T N) hC (hshape N) p (θ N) (hθ N) w (x N) h
        exact ⟨χ, fun _ => hχ⟩
      · exact ⟨1, fun hi => (h hi).elim⟩
    choose c hc using H
    exact ⟨c, (hcharts x hx).mono fun N hN => by simpa only [dist_eq_norm] using hc N hN⟩
  obtain ⟨c₀, h₀⟩ := hchoose 0 (fun _ => 0) tendsto_const_nhds
  obtain ⟨c₁, h₁⟩ := hchoose 0 (fun N => u N • e) hdir₀
  obtain ⟨c₄, h₄⟩ := hchoose 1 (fun _ => 0) tendsto_const_nhds
  let q₀ N := q N 0 (c₀ N)
  let q₁ N := q N 0 (c₁ N)
  let q₄ N := q N 1 (c₄ N)
  have hlimq (f x : ℕ → ℝ × ℝ) (hx : Tendsto x atTop (𝓝 0))
      (hbound : ∀ᶠ N in atTop, ‖f N - x N‖ ≤ mesh N) : Tendsto f atTop (𝓝 0) := by
    have hsmall := squeeze_zero' (Eventually.of_forall fun N => norm_nonneg (f N - x N)) hbound hm
    have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hsmall
    simpa only [sub_add_cancel, zero_add] using hz.add hx
  have hre (N : ℕ) : (u N)⁻¹ * mesh N = a * u N := by
    have hsq := Real.sq_sqrt (hs N).le
    have hz := (Real.sqrt_pos.2 (hs N)).ne'
    dsimp only [u, mesh]
    rw [inv_inv]
    calc
      _ = Real.sqrt (size N) * (a / (Real.sqrt (size N)) ^ 2) := by rw [hsq]
      _ = _ := by field_simp
  have hbig (f x : ℕ → ℝ × ℝ)
      (hb : ∀ᶠ N in atTop, ‖f N - x N‖ ≤ mesh N)
      (hx : ∀ N, ‖x N‖ ≤ u N) : f =O[atTop] u := by
    apply IsBigO.of_bound (a + 1)
    have hle : ∀ᶠ N in atTop, u N ≤ 1 :=
      (hlim.eventually_lt tendsto_const_nhds zero_lt_one).mono fun _ h => h.le
    filter_upwards [hb, hle] with N hN huN
    have hmesh : mesh N ≤ a * u N := by
      have hmesh' : mesh N = a * (u N * u N) := by
        have h := congrArg (fun x : ℝ => u N * x) (hre N)
        rw [← mul_assoc, mul_inv_cancel₀ (hu N).ne', one_mul] at h
        simpa only [mul_left_comm] using h
      rw [hmesh']
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hu N).le huN) ha
    rw [Real.norm_of_nonneg (hu N).le, add_mul, one_mul]
    calc
      ‖f N‖ = ‖(f N - x N) + x N‖ := by rw [sub_add_cancel]
      _ ≤ ‖f N - x N‖ + ‖x N‖ := norm_add_le _ _
      _ ≤ a * u N + u N := add_le_add (hN.trans hmesh) (hx N)
  refine ⟨c₀, c₁, c₄, hu, hlimq q₀ _ tendsto_const_nhds h₀, hlimq q₁ _ hdir₀ h₁,
    hlimq q₄ _ tendsto_const_nhds h₄, hbig q₀ _ h₀ (fun N => by simpa using (hu N).le),
    hbig q₁ _ h₁ (fun N => by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hu N).le]), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using hlim.const_mul (2 * a))
  filter_upwards [h₀, h₁] with N hN₀ hN₁
  change ‖(u N)⁻¹ • (q₁ N - q₀ N) - e‖ ≤ _
  have hid : (u N)⁻¹ • (u N • e) = e := by simp [smul_smul, (hu N).ne']
  rw [← hid, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hu N)).le]
  have hdiff : ‖q₁ N - q₀ N - u N • e‖ ≤ 2 * mesh N := calc
    _ = ‖(q₁ N - u N • e) - q₀ N‖ := by congr 1; abel
    _ ≤ ‖q₁ N - u N • e‖ + ‖q₀ N‖ := norm_sub_le _ _
    _ ≤ mesh N + mesh N := add_le_add hN₁ (by simpa only [sub_zero] using hN₀)
    _ = _ := (two_mul _).symm
  exact (mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr (hu N)).le).trans_eq (by
    rw [mul_left_comm, hre]; ring)

end TiltedIsing.Impl.RG

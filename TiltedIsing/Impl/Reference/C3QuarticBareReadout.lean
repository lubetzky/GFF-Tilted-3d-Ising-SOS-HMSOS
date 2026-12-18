-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import all TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Zero-transfer quartic readout of the retained bare C.3 vertex -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock

private theorem restrictModes_phiMode (b c L : ℝ) (hcb : irModes c L ⊆ irModes b L)
    (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    gmt20NativeRestrictModes b c L (phiMode b L p n w) = phiMode c L p n w := by
  rw [← packet7C3UVRetainedGenerator_map]
  unfold phiMode
  by_cases hb : n ∈ irModes b L
  · rw [dite_eq_left hb]
    change ExteriorAlgebra.map (packet7C3UVRetainedGenerator b c L)
        (ExteriorAlgebra.ι ℂ (Pi.single (phiIdx (irEquiv b L (⟨n, hb⟩, w)) p) 1)) = _
    rw [ExteriorAlgebra.map_apply_ι]
    unfold packet7C3UVRetainedGenerator
    rw [nativeUVRestrictGen_phi]
    by_cases hc : n ∈ irModes c L
    · rw [dite_eq_left hc, dite_eq_left hc]
      rfl
    · rw [dite_eq_right hc, dite_eq_right hc, map_zero]
  · rw [dite_eq_right hb, dite_eq_right (fun hc => hb (hcb hc)), map_zero]

/-- The selected bare C.3 vertex reads exactly the physical coupling in
the zero-transfer quartic coordinate after restriction to the retained
radius. The unit Gaussian contributes its Fourier value at zero. -/
theorem packet7C3_retainedBareQuartic_eq
    (G : TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (hcb : irModes (packet7InitialRadius G) L ⊆ irModes (gmt20NativeUVRadius N) L)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius G) L)
    (hχ : packet7C3UVProfile.cutoff (packet7C3Parameters G) L N (0, 0) ≠ 0) :
    let c := packet7InitialRadius G
    let b := gmt20NativeUVRadius N
    quarticKernel c L (gmt20NativeRestrictModes b c L
      (gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N)) = g := by
  classical
  intro c b
  have h0c : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L := h0
  have hbc : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L := hcb
  let A := irEquiv c L (⟨(0, 0), h0⟩, 1)
  let B := irEquiv c L (⟨(0, 0), h0⟩, -1)
  let T : Finset (Fin (4 * irDim c L)) :=
    {phiIdx A false, phiIdx A true, phiIdx B false, phiIdx B true}
  have hAB : A ≠ B := by
    intro h
    have he : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c L).injective h)
    exact (by decide : (1 : ℤˣ) ≠ -1) he
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :=
    if packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n = 0 then 0 else phiMode c L p n w
  let term (i j k : ℤ × ℤ) :=
    packet7Gaussian.fourier (adaptedMode L i - adaptedMode L j) •
      (F true i 1 * F false j 1 * F true k (-1) * F false (i-j+k) (-1))
  have hkill (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) (hn : n ≠ (0, 0)) :
      ∃ lam : Fin (4 * irDim c L) → ℂ, torus lam (F p n w) = 0 ∧
        ∏ l ∈ T, lam l ≠ 0 := by
    by_cases hm : n ∈ irModes c L
    · let e := phiIdx (irEquiv c L (⟨n, hm⟩, w)) p
      have he : e ∉ T := by
        intro he
        simp only [e, T, A, B, Finset.mem_insert, Finset.mem_singleton, phiIdx_inj,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Subtype.mk.injEq] at he
        rcases he with h | h | h | h <;> exact hn h.1.1
      refine ⟨killAt e, ?_, prod_killAt_ne_zero he⟩
      by_cases h : packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n = 0
      · simp only [F, ite_eq_left h, map_zero]
      · simpa only [F, ite_eq_right h, phiMode, dite_eq_left hm, phi, e] using torus_killAt_gen e
    · refine ⟨fun _ => 1, ?_, by simp⟩
      simp [F, phiMode, hm]
  have hk₁ (i j k : ℤ × ℤ) (hi : i ≠ (0, 0)) : (basis _).repr (term i j k) T = 0 := by
    obtain ⟨lam, h, hT⟩ := hkill true i 1 hi
    exact repr_eq_zero_of_torus lam (by simp [term, map_mul, h]) hT
  have hk₂ (j k : ℤ × ℤ) (hj : j ≠ (0, 0)) : (basis _).repr (term (0, 0) j k) T = 0 := by
    obtain ⟨lam, h, hT⟩ := hkill false j 1 hj
    exact repr_eq_zero_of_torus lam (by simp [term, map_mul, h]) hT
  have hk₃ (k : ℤ × ℤ) (hk : k ≠ (0, 0)) : (basis _).repr (term (0, 0) (0, 0) k) T = 0 := by
    obtain ⟨lam, h, hT⟩ := hkill true k (-1) hk
    exact repr_eq_zero_of_torus lam (by simp [term, map_mul, h]) hT
  have hv : packet7Gaussian.fourier 0 = 1 := by
    simp [GMT20NativePotential.fourier, dot, integral_complex_ofReal,
      packet7Gaussian.integral_eq_one]
  have hterm : (basis _).repr (term (0, 0) (0, 0) (0, 0)) T = 1 := by
    simp only [term, sub_self, zero_add, hv, one_smul, F, ite_eq_right hχ, phiMode, dite_eq_left h0c]
    change (basis _).repr (phi true A * phi false A * phi true B * phi false B) T = 1
    rw [phi_quad_eq_basis hAB, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
        (if packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n = 0 then 0
          else phiMode (gmt20NativeUVRadius N) L p n w) = F p n w := by
    by_cases h : packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n = 0
    · simp only [F, ite_eq_left h, map_zero]
    · simpa only [F, ite_eq_right h] using restrictModes_phiMode _ _ _ hbc p n w
  have hsum : (basis _).repr
      (∑ i ∈ irModes b L, ∑ j ∈ irModes b L, ∑ k ∈ irModes b L, term i j k) T = 1 := by
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single (0, 0) (fun i _ hi => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => hk₁ i j k hi) (fun h => absurd (hcb h0) h)]
    rw [Finset.sum_eq_single (0, 0) (fun j _ hj => Finset.sum_eq_zero fun k _ => hk₂ j k hj)
      (fun h => absurd (hcb h0) h)]
    rw [Finset.sum_eq_single (0, 0) (fun k _ hk => hk₃ k hk) (fun h => absurd (hcb h0) h)]
    exact hterm
  have hVertex : gmt20NativeRestrictModes b c L
      (gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N) =
      (g / (L : ℂ)^6) • ∑ i ∈ irModes b L, ∑ j ∈ irModes b L, ∑ k ∈ irModes b L, term i j k := by
    simp only [b, gmt20NativeUVVertex, map_smul, map_sum, map_mul, hfield, term]
  rw [quarticKernel, dite_eq_left h0c, hVertex, map_smul]
  change (L : ℂ)^6 * (((g / (L : ℂ)^6) • (basis _).repr
    (∑ i ∈ irModes b L, ∑ j ∈ irModes b L, ∑ k ∈ irModes b L, term i j k)) T) = g
  rw [Finsupp.smul_apply, smul_eq_mul, hsum, mul_one, mul_comm,
    div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hL.ne'))]

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCarrierSource
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import all TiltedIsing.Impl.Reference.C3WardCarrierDensity
import Mathlib.Tactic

/-! # The C.3 quartic in the original Ward length units

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. A periodic transfer is the difference
between the two antiperiodic labels of the ordered native density.
Its opposite appears at the other chirality.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem ward_sum_transfer {I A : Type*} [AddCommGroup I] [DecidableEq I]
    [AddCommMonoid A] (S : Finset I) (Q : I → I → I → I → I → A) :
    let K := (S.product S).image (fun i => i.2 - i.1)
    (∑ p ∈ K, ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if d-a = p ∧ l-k = -p then Q p a d k l else 0) =
      ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if l = a-d+k then Q (d-a) a d k l else 0 := by
  intro K
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hp : d-a ∈ K := Finset.mem_image.mpr ⟨(a,d), Finset.mem_product.mpr ⟨ha,hd⟩, rfl⟩
  rw [Finset.sum_eq_single_of_mem (d-a) hp]
  · simp only [eq_self, true_and, neg_sub, sub_eq_iff_eq_add]
  · intro p _ h
    rw [ite_eq_right fun h' => h h'.1.symm]

private theorem wardNative_densityMode_masked (G : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (ω : ℤˣ) (p : ℤ × ℤ) :
    let b := gmt20NativeUVRadius N
    let χ := packet7C3UVProfile.cutoff (packet7C3Parameters G) L N
    let ψ (s : Bool) (n : ℤ × ℤ) := if χ n = 0 then 0 else phiMode b L s n ω
    packet7C3WardDensityMode G L N ω p =
      ((L : ℂ)^4)⁻¹ • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L,
        if d-a = p then ψ true a * ψ false d else 0 := by
  intro b χ ψ
  apply congrArg (((L : ℂ)^4)⁻¹ • ·)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  change (if d-a = p ∧ χ a ≠ 0 ∧ χ d ≠ 0 then
    phiMode b L true a ω * phiMode b L false d ω else 0) = _
  by_cases ha : χ a = 0 <;> by_cases hd : χ d = 0 <;>
    by_cases ht : d-a = p <;> simp [ψ, ha, hd, ht]

/-- At finite cutoff the native quartic is the product of the two native
density modes at opposite transfer labels. The coefficient is the
original period area times the bare coupling and the Gaussian transform. -/
theorem packet7C3WardNativeVertex_eq_densityModeSum
    (G : AdaptedInfraredCutoffData) (v : GMT20NativePotential)
    (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ) :
    gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile v g L N =
      ∑ p ∈ packet7C3WardTransferSet L N,
        (g * (L : ℂ)^2 * gmt20NativeUVTransfer v L p) •
          (packet7C3WardDensityMode G L N 1 p * packet7C3WardDensityMode G L N (-1) (-p)) := by
  classical
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let S := irModes b L
  let χ := packet7C3UVProfile.cutoff P L N
  let ψ (w : ℤˣ) (s : Bool) (n : ℤ × ℤ) := if χ n = 0 then 0 else phiMode b L s n w
  let U (p a d k l : ℤ × ℤ) := gmt20NativeUVTransfer v L p •
    ((ψ 1 true a * ψ 1 false d) * (ψ (-1) true k * ψ (-1) false l))
  have hQ (p : ℤ × ℤ) :
      (g * (L : ℂ)^2 * gmt20NativeUVTransfer v L p) •
          (packet7C3WardDensityMode G L N 1 p * packet7C3WardDensityMode G L N (-1) (-p)) =
        (g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if d-a = p ∧ l-k = -p then U p a d k l else 0 := by
    rw [wardNative_densityMode_masked G L N 1 p, wardNative_densityMode_masked G L N (-1) (-p)]
    change _ • ((((L : ℂ)^4)⁻¹ • ∑ a ∈ S, ∑ d ∈ S, if d-a = p then
      ψ 1 true a * ψ 1 false d else 0) * (((L : ℂ)^4)⁻¹ • ∑ k ∈ S, ∑ l ∈ S,
      if l-k = -p then ψ (-1) true k * ψ (-1) false l else 0)) = _
    simp only [smul_mul_smul_comm, smul_smul]
    have hn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hc : (g * (L : ℂ)^2 * gmt20NativeUVTransfer v L p) *
        (((L : ℂ)^4)⁻¹ * ((L : ℂ)^4)⁻¹) =
        (g / (L : ℂ)^6) * gmt20NativeUVTransfer v L p := by
      field_simp
    rw [hc, mul_smul]
    apply congrArg ((g / (L : ℂ)^6) • ·)
    rw [Finset.sum_mul]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h₁ : d-a = p <;> by_cases h₂ : l-k = -p <;> simp [h₁,h₂,U]
  have hV :
      gmt20NativeUVVertex P packet7C3UVProfile v g L N =
        (g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, U (d-a) a d k (a-d+k) := by
    unfold gmt20NativeUVVertex
    simp only [U, P, ψ, S, b, χ, nativeUVTransfer_diff, mul_assoc]
  rw [hV]
  simp_rw [hQ]
  rw [← Finset.smul_sum]
  change _ = (g / (L : ℂ)^6) •
    ∑ p ∈ (S.product S).image (fun i => i.2 - i.1), ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if d-a = p ∧ l-k = -p then U p a d k l else 0
  rw [ward_sum_transfer S U]
  apply congrArg ((g / (L : ℂ)^6) • ·)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun k _ => ?_
  let l := a-d+k
  by_cases hl : l ∈ S
  · rw [Finset.sum_eq_single_of_mem l hl]
    · simp only [l, eq_self, ite_true]
    · intro x _ hx
      rw [ite_eq_right hx]
  · have hzero : ψ (-1) false l = 0 := by
      unfold ψ
      by_cases h : χ l = 0 <;> simp [h, phiMode, show l ∉ irModes b L from hl]
    have h1 : U (d-a) a d k l = 0 := by simp only [U, hzero, mul_zero, smul_zero]
    have h2 : (∑ x ∈ S, if x = l then U (d-a) a d k x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxl : x ≠ l := fun h => hl (h ▸ hx)
      rw [ite_eq_right hxl]
    exact h1.trans h2.symm

private theorem wardCarrier_density_eq_zero_of_not_mem
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) (p : ℤ × ℤ)
    (hp : p ∉ referenceLatticeCarrierDifferenceSet D) :
    referenceLatticeCarrierDensityFourier D ω p = 0 := by
  classical
  rw [wardCarrier_density_eq_modeSum]
  have hs : (∑ a : ReferenceLatticeCarrierMode D, ∑ d : ReferenceLatticeCarrierMode D,
        if d.val-a.val = p then pair (referenceLatticeCarrierFieldModeEquiv D (ω,d))
          (referenceLatticeCarrierFieldModeEquiv D (ω,a)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => ?_
    apply ite_eq_right
    intro h
    apply hp
    exact Finset.mem_image.mpr ⟨(d,a),Finset.mem_univ _,h⟩
  rw [hs, smul_zero]

/-- The actual masked native quartic, on the same active carrier as the
two tested densities, is the original-length Ward interaction at (g/Δ). -/
theorem packet7C3WardCarrierFieldMap_nativeVertex
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let b := gmt20NativeUVRadius N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim b L))
    F (gmt20NativeUVVertex P packet7C3UVProfile v g L N) =
      referenceLatticeCarrierInteraction D (g / (P.discriminant : ℂ)) (gmt20NativeUVTransfer v L) := by
  classical
  intro P D b F
  let T := packet7C3WardTransferSet L N
  let V (p : ℤ × ℤ) := referenceLatticeCarrierDensityFourier D true p *
    referenceLatticeCarrierDensityFourier D false (-p)
  let A (p : ℤ × ℤ) := (g / (P.discriminant : ℂ)) * D.volume * gmt20NativeUVTransfer v L p
  have hD : D.volume = (L : ℂ)^2 := by
    change (referenceLatticeVolume (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : ℂ) = _
    rw [referenceLatticeVolume_smul_one_eq, Complex.ofReal_pow]
  have hT : referenceLatticeCarrierDifferenceSet D ⊆ T := by
    intro p hp
    obtain ⟨⟨d,a⟩,_,h⟩ := Finset.mem_image.mp hp
    have hmem (n : ReferenceLatticeCarrierMode D) : n.val ∈ irModes b L :=
      ((packet7C3WardActiveMode_mem_irModes G hχ L hL N n.val).mp n.property).1
    exact Finset.mem_image.mpr ⟨(a.val,d.val), Finset.mem_product.mpr ⟨hmem a,hmem d⟩,h⟩
  have hv : F (gmt20NativeUVVertex P packet7C3UVProfile v g L N) =
      ∑ p ∈ T, A p • V p := by
    rw [packet7C3WardNativeVertex_eq_densityModeSum G v g L hL N, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := packet7C3WardCarrierFieldMap_densityMode G hχ L hL hB N 1 p
    have hm := packet7C3WardCarrierFieldMap_densityMode G hχ L hL hB N (-1) (-p)
    change F (packet7C3WardDensityMode G L N 1 p) = _ at hp
    change F (packet7C3WardDensityMode G L N (-1) (-p)) = _ at hm
    rw [map_smul, map_mul, hp, hm]
    have hneg : decide ((-1 : ℤˣ) = 1) = false := by decide
    simp only [A,V,hD, smul_mul_smul_comm, smul_smul, neg_mul_neg, hneg, decide_true]
    congr 1
    have hΔ : ((packet7C3Parameters G).sqrtDisc : ℂ)⁻¹ *
        ((packet7C3Parameters G).sqrtDisc : ℂ)⁻¹ = (P.discriminant : ℂ)⁻¹ := by
      rw [← pow_two, inv_pow, ← Complex.ofReal_pow]
      exact congrArg (fun a : ℝ => (a : ℂ)⁻¹) (packet7C3Parameters G).sqrtDisc_sq
    rw [hΔ, div_eq_mul_inv]
    ring
  rw [hv]
  symm
  refine Finset.sum_subset hT fun p _ hp => ?_
  simp only [wardCarrier_density_eq_zero_of_not_mem D true p hp, zero_mul, smul_zero]

end TiltedIsing.Impl.Reference

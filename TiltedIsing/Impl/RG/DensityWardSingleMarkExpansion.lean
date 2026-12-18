-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardShellTransferSum
public import TiltedIsing.Impl.RG.DensityWardUVTransferSum
import all TiltedIsing.Impl.RG.DensityWardUVMarkHolomorphy
import all TiltedIsing.Impl.RG.DensityWardUVTransferSum
import TiltedIsing.Impl.RG.DensityWardComplexUVMarkLimits

public section

open Filter Finset Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private noncomputable def wardLogInsertionLinear {m : ℕ} (W : Alg m) : Alg m →ₗ[ℂ] Alg m :=
  let s := scalarPart W
  let inverse := s⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), (1 - s⁻¹ • W) ^ k
  (LinearMap.id - (Algebra.linearMap ℂ (Alg m)).comp scalarPart).comp
    (LinearMap.mulLeft ℂ inverse)

private noncomputable def wardUVSingleMarkLinear (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (w : ℤˣ) :
    ((ℤ × ℤ) → ℂ) →ₗ[ℂ] Alg (irDim (packet7InitialRadius D) L) :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let b := gmt20NativeUVRadius N
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let density := ((L : ℂ)^2 / packet7C3WardInitialDensity D g w) •
    ∑ q ∈ packet7C3WardTransferSet L N,
      (LinearMap.proj q).smulRight (packet7C3WardDensityMode D L N w q)
  (wardLogInsertionLinear (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N)).comp
    ((gmt20NativeRestrictModes b c L).toLinearMap.comp
      ((partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)).comp
        ((LinearMap.mulLeft ℂ U).comp (substitute.toLinearMap.comp density))))

private theorem wardUVSingleMarkLinear_left (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (w₁ w₂ : ℤˣ) (a b : (ℤ × ℤ) → ℂ) :
    (packet7C3WardUVWeight D g L N w₁ w₂ a b).normalizedMarks.1 =
      wardUVSingleMarkLinear D g L N w₁ a := by
  simp only [wardUVSingleMarkLinear, wardLogInsertionLinear, packet7C3WardUVWeight,
    Packet7C3MarkedWeight.normalizedMarks, gmt20NativeLogInsertion, packet7C3WardTestedDensity,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    AlgHom.toLinearMap_apply, Algebra.linearMap_apply]

private theorem wardUVSingleMarkLinear_right (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (w₁ w₂ : ℤˣ) (a b : (ℤ × ℤ) → ℂ) :
    (packet7C3WardUVWeight D g L N w₁ w₂ a b).normalizedMarks.2.1 =
      wardUVSingleMarkLinear D g L N w₂ b := by
  simp only [wardUVSingleMarkLinear, wardLogInsertionLinear, packet7C3WardUVWeight,
    Packet7C3MarkedWeight.normalizedMarks, gmt20NativeLogInsertion, packet7C3WardTestedDensity,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    AlgHom.toLinearMap_apply, Algebra.linearMap_apply]

private theorem wardUVMarkLimit_sum_single {m : ℕ}
    (F : ℤ → ((ℤ × ℤ) → ℂ) →ₗ[ℂ] Alg m)
    (S : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ) (ha : ∀ p ∉ S, a p = 0)
    (hLimit : ∀ p ∈ S, ∀ u, ∃ z, Tendsto
      (fun N => (basis m).coord u (F N (Pi.single p 1))) atTop (𝓝 z)) :
    packet7C3UVMarkLimit (fun N => F N a) =
      ∑ p ∈ S, a p • packet7C3UVMarkLimit (fun N => F N (Pi.single p 1)) := by
  classical
  have hDecomp : a = ∑ p ∈ S, a p • Pi.single p 1 := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply]
    by_cases hq : q ∈ S
    · rw [Finset.sum_eq_single_of_mem q hq]
      · simp
      · intro p _ hp
        simp [Pi.single_eq_of_ne (Ne.symm hp)]
    · rw [ha q hq, Finset.sum_eq_zero]
      intro p hp
      rw [Pi.single_eq_of_ne (fun he : q = p => hq (he.symm ▸ hp)), smul_zero]
  apply (basis m).repr.injective
  ext u
  change (basis m).coord u _ = (basis m).coord u _
  simp only [map_sum, map_smul, smul_eq_mul, coord_wardUVMarkLimit]
  let f (p : ℤ × ℤ) (N : ℤ) := (basis m).coord u (F N (Pi.single p 1))
  have hEach p (hp : p ∈ S) : Tendsto (f p) atTop (𝓝 (limUnder atTop (f p))) := by
    obtain ⟨z, hz⟩ := hLimit p hp u
    have hz' : Tendsto (f p) atTop (𝓝 z) := hz
    rw [hz'.limUnder_eq]
    exact hz'
  have hSum := tendsto_finsetSum S fun p hp => (hEach p hp).const_mul (a p)
  have h := hSum.congr (fun N => show (∑ p ∈ S, a p * f p N) = (basis m).coord u (F N a) by
    conv_rhs => rw [hDecomp]
    simp [f])
  exact h.limUnder_eq

private noncomputable def wardAbsorbedSingleMarkLinear (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] Alg (irDim (packet7InitialRadius D) L) :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
  let z := P.scalarRatio (limitLocalValues c V)
  let C := P.shellCovariance c L j z
  let U := expTrunc (substitute (gmt20NativeShellInput P c L z (V L)))
  (wardLogInsertionLinear (partialWick C U)).comp
    ((partialWick C).comp ((LinearMap.mulLeft ℂ U).comp
      (substitute.toLinearMap.comp (rescaleEven (1 + z)⁻¹))))

private noncomputable def wardAbsorbedSingleMarkFlow (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) : ℕ → Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ]
        Alg (irDim (packet7InitialRadius D) L)
  | 0 => LinearMap.id
  | j+1 => (wardAbsorbedSingleMarkLinear D g L j).comp (wardAbsorbedSingleMarkFlow D g L j)

private theorem wardAbsorbedMarks_single_step (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ) (a b : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a b
    (A (j+1)).1 = wardAbsorbedSingleMarkLinear D g L j (A j).1 ∧
    (A (j+1)).2.1 = wardAbsorbedSingleMarkLinear D g L j (A j).2.1 := by
  intro A
  simp only [A, packet7C3WardAbsorbedMarks, packet7C3WardAbsorbedWeight,
    Packet7C3MarkedWeight.normalizedMarks, wardAbsorbedSingleMarkLinear, wardLogInsertionLinear,
    packet7C3IntegrateMarks, gmt20NativeLogInsertion, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mulLeft_apply, Algebra.linearMap_apply,
    AlgHom.toLinearMap_apply, and_self]

private theorem wardAbsorbedMarks_single_eq_iterate (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ) (a b : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let R := wardAbsorbedSingleMarkFlow D g L
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a b j
    A.1 = R j (packet7C3UVMarkLimit (fun N => wardUVSingleMarkLinear D g L N w₁ a)) ∧
    A.2.1 = R j (packet7C3UVMarkLimit (fun N => wardUVSingleMarkLinear D g L N w₂ b)) := by
  induction j with
  | zero =>
    simp only [packet7C3WardAbsorbedMarks, wardAbsorbedSingleMarkFlow, LinearMap.id_apply,
      wardUVSingleMarkLinear_left, wardUVSingleMarkLinear_right, and_self]
  | succ j ih =>
    dsimp only at ih ⊢
    have hs := wardAbsorbedMarks_single_step D g L w₁ w₂ a b j
    dsimp only at hs
    rw [hs.1, hs.2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- On the compact chosen disc the full signed double transfer expansion
holds at every finite shell for the original tested Ward profiles. -/
theorem wardTestedShellScalar_eq_sum_singleTransfers_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ δ > (0 : ℝ), ∀ D : AdaptedInfraredCutoffData,
      packet7InitialRadius D / 2 ∈ K → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ᶠ L : ℝ in atTop, ∀ (g : ℂ), g ∈ Metric.ball 0 δ → ∀ (w₁ w₂ : ℤˣ)
        (a b : (ℤ × ℤ) → ℂ) (S : Finset (ℤ × ℤ)),
      (∀ p ∉ S, a p = 0) → (∀ p ∉ S, b p = 0) →
      ∀ j, packet7C3WardTestedShellScalar D g L w₁ w₂ a b j =
        ∑ p ∈ S, ∑ q ∈ S, a p * b q *
          packet7C3WardTestedShellScalar D g L w₁ w₂ (Pi.single p 1) (Pi.single q 1) j := by
  obtain ⟨δ, hδ, hUV⟩ := wardUVWeight_normalizedMarks_coord_tendsto_on_compact_complex K hK hpos d₀ hd₀
  obtain ⟨e, he, hJoint⟩ := wardAbsorbedMarks_zero_mixed_eq_sum_singleTransfers_on_compact K hK hpos d₀ hd₀
  refine ⟨min δ e, lt_min hδ he, ?_⟩
  intro D hWidth hDisc
  filter_upwards [hUV D hWidth hDisc, hJoint D hWidth hDisc, eventually_gt_atTop (0 : ℝ)] with L hUVL hJointL hL
  intro g hg w₁ w₂ a b S ha hb
  have hg₁ := Metric.ball_subset_ball (min_le_left δ e) hg
  have hg₂ := Metric.ball_subset_ball (min_le_right δ e) hg
  let M (w : ℤˣ) (a : (ℤ × ℤ) → ℂ) :=
    packet7C3UVMarkLimit (fun N => wardUVSingleMarkLinear D g L N w a)
  have hM (w : ℤˣ) (v : (ℤ × ℤ) → ℂ) (hv : ∀ p ∉ S, v p = 0) :
      M w v = ∑ p ∈ S, v p • M w (Pi.single p 1) := by
    apply wardUVMarkLimit_sum_single _ S v hv
    intro p _ u
    obtain ⟨J, hJ, hEq⟩ := wardPeriodizedFourier_singleProfile D hL p
    have hProfiles (i : Fin 2) : HasCompactSupport ((![J,J] : Fin 2 → (ℝ × ℝ) → ℂ) i) := by
      fin_cases i <;> exact hJ
    have h := (hUVL ![w,w] ![J,J] hProfiles g hg₁).2.1 u
    simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hEq,
      wardUVSingleMarkLinear_left] using h
  let R := wardAbsorbedSingleMarkFlow D g L
  have hSingle (a' b' : (ℤ × ℤ) → ℂ) (j : ℕ) :=
    wardAbsorbedMarks_single_eq_iterate D g L w₁ w₂ a' b' j
  apply wardTestedShellScalar_eq_sum_singleTransfers_of_singleMarks D g L w₁ w₂ S a b
    (fun j p => R j (M w₁ (Pi.single p 1))) (fun j q => R j (M w₂ (Pi.single q 1)))
  · intro j p _ q _
    exact hSingle _ _ j
  · intro j
    rw [(hSingle a b j).1]
    change R j (M w₁ a) = _
    rw [hM w₁ a ha, map_sum]
    simp only [map_smul]
  · intro j
    rw [(hSingle a b j).2]
    change R j (M w₂ b) = _
    rw [hM w₂ b hb, map_sum]
    simp only [map_smul]
  · exact hJointL g hg₂ w₁ w₂ a b S ha hb

end TiltedIsing.Impl.Reference.Packet7R1

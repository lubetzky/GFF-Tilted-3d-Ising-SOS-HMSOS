-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardAbsorbed
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowExteriorConservation
import all TiltedIsing.Impl.RG.DensityWardUVMarkHolomorphy
import TiltedIsing.Impl.RG.DensityWardComplexUVMarkLimits
import Mathlib.Tactic

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem sum_swap_smul {J E : Type*} [AddCommMonoid E] [Module ℂ E]
    (S : Finset J) (a b : J → ℂ) (f : J → J → E) :
    (∑ q ∈ S, b q • ∑ p ∈ S, a p • f p q) =
      ∑ p ∈ S, ∑ q ∈ S, (a p * b q) • f p q := by
  simp_rw [Finset.smul_sum, smul_smul]
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, (b q * a p) • f p q := Finset.sum_comm
    _ = _ := by simp only [mul_comm (b _) (a _)]

/-- Before removing the UV cutoff, the signed mixed logarithm is the
ordered double sum over the two transfer labels on the same cutoff. -/
theorem wardUVWeight_mixedLog_eq_sum_singleTransfers
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (S : Finset (ℤ × ℤ))
    (h₁ : ∀ p ∉ S, a₁ p = 0) (h₂ : ∀ q ∉ S, a₂ q = 0) :
    let W := packet7C3WardUVWeight D g L N w₁ w₂
    (W a₁ a₂).mixedLog =
      ∑ p ∈ S, ∑ q ∈ S, (a₁ p * a₂ q) • (W (Pi.single p 1) (Pi.single q 1)).mixedLog := by
  classical
  intro W
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let F : Alg (irDim b L) →ₗ[ℂ] Alg (irDim c L) :=
    (gmt20NativeRestrictModes b c L).toLinearMap.comp
      ((partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)).comp
        (LinearMap.mulLeft ℂ U))
  let ρ (w : ℤˣ) : ((ℤ × ℤ) → ℂ) →ₗ[ℂ] Alg (irDim b L) :=
    substitute.toLinearMap.comp (((L : ℂ)^2 / packet7C3WardInitialDensity D g w) •
      ∑ q ∈ packet7C3WardTransferSet L N,
        (LinearMap.proj q).smulRight (packet7C3WardDensityMode D L N w q))
  let ordinary := (W a₁ a₂).ordinary
  let s := scalarPart ordinary
  let I := s⁻¹ • ∑ k ∈ Finset.range (4 * irDim c L + 1), (1 - s⁻¹ • ordinary) ^ k
  have hρ (w : ℤˣ) (a : (ℤ × ℤ) → ℂ) :
      ρ w a = substitute (packet7C3WardTestedDensity D g L N w a) := by
    simp [ρ, packet7C3WardTestedDensity]
  have hMixed (a v : (ℤ × ℤ) → ℂ) :
      (W a v).mixedLog = I * F (ρ w₁ a * ρ w₂ v) - (I * F (ρ w₁ a)) * (I * F (ρ w₂ v)) := by
    rw [hρ, hρ]
    simp only [W, packet7C3WardUVWeight, Packet7C3MarkedWeight.mixedLog, F, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, mul_assoc, I, s, ordinary, b, c, P, U]
  have hDensity (w : ℤˣ) (a : (ℤ × ℤ) → ℂ) (ha : ∀ p ∉ S, a p = 0) :
      ρ w a = ∑ p ∈ S, a p • ρ w (Pi.single p 1) := by
    have hPoint : a = ∑ p ∈ S, a p • Pi.single p 1 := by
      funext q
      simp only [Finset.sum_apply, Pi.smul_apply]
      by_cases hq : q ∈ S
      · rw [Finset.sum_eq_single_of_mem q hq]
        · simp
        · intro p _ hp
          simp [Pi.single_eq_of_ne (Ne.symm hp)]
      · rw [ha q hq, Finset.sum_eq_zero]
        intro p hp
        have hqp : q ≠ p := fun h => hq (h.symm ▸ hp)
        rw [Pi.single_eq_of_ne hqp, smul_zero]
    exact (congrArg (ρ w) hPoint).trans (by simp)
  simp only [hMixed, hDensity w₁ a₁ h₁, hDensity w₂ a₂ h₂]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  rw [sum_swap_smul, sum_swap_smul]

/-- The normalized joint UV seed retains its double transfer expansion
after the cutoff limit, using genuine limits of the supported coefficients. -/
theorem wardAbsorbedMarks_zero_mixed_eq_sum_singleTransfers
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (S : Finset (ℤ × ℤ))
    (h₁ : ∀ p ∉ S, a₁ p = 0) (h₂ : ∀ q ∉ S, a₂ q = 0) :
    let W N := packet7C3WardUVWeight D g L N w₁ w₂
    let coord := (basis (irDim (packet7InitialRadius D) L)).coord
    (∀ p ∈ S, ∀ q ∈ S, ∀ u, ∃ z, Tendsto
      (fun N => coord u (W N (Pi.single p 1) (Pi.single q 1)).normalizedMarks.2.2)
      atTop (𝓝 z)) →
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂
    (A a₁ a₂ 0).2.2 =
      ∑ p ∈ S, ∑ q ∈ S, (a₁ p * a₂ q) • (A (Pi.single p 1) (Pi.single q 1) 0).2.2 := by
  intro W coord hCoord A
  let E := Alg (irDim (packet7InitialRadius D) L)
  let clear : E →ₗ[ℂ] E := LinearMap.id - (Algebra.linearMap ℂ E).comp scalarPart
  have hCutoff (N : ℤ) :
      (W N a₁ a₂).normalizedMarks.2.2 =
        ∑ p ∈ S, ∑ q ∈ S, (a₁ p * a₂ q) •
          (W N (Pi.single p 1) (Pi.single q 1)).normalizedMarks.2.2 := by
    have h := congrArg clear (wardUVWeight_mixedLog_eq_sum_singleTransfers D g L N w₁ w₂ a₁ a₂ S h₁ h₂)
    simpa only [map_sum, map_smul, clear, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Algebra.linearMap_apply, Packet7C3MarkedWeight.normalizedMarks, W] using h
  apply (basis (irDim (packet7InitialRadius D) L)).repr.injective
  ext u
  change coord u (A a₁ a₂ 0).2.2 =
    coord u (∑ p ∈ S, ∑ q ∈ S, (a₁ p * a₂ q) • (A (Pi.single p 1) (Pi.single q 1) 0).2.2)
  simp only [A, packet7C3WardAbsorbedMarks, map_sum, map_smul, smul_eq_mul, coord,
    coord_wardUVMarkLimit]
  let f (N : ℤ) (p q : ℤ × ℤ) := coord u (W N (Pi.single p 1) (Pi.single q 1)).normalizedMarks.2.2
  let v (p q : ℤ × ℤ) := limUnder atTop (fun N => f N p q)
  have hTerm (p : ℤ × ℤ) (hp : p ∈ S) (q : ℤ × ℤ) (hq : q ∈ S) :
      Tendsto (fun N => (a₁ p * a₂ q) * f N p q) atTop (𝓝 ((a₁ p * a₂ q) * v p q)) := by
    obtain ⟨z, hz⟩ := hCoord p hp q hq u
    have hz' : Tendsto (fun N => f N p q) atTop (𝓝 z) := hz
    rw [show v p q = z from hz'.limUnder_eq]
    exact hz'.const_mul (a₁ p * a₂ q)
  have hInner (p : ℤ × ℤ) (hp : p ∈ S) :
      Tendsto (fun N => ∑ q ∈ S, (a₁ p * a₂ q) * f N p q)
        atTop (𝓝 (∑ q ∈ S, (a₁ p * a₂ q) * v p q)) :=
    tendsto_finsetSum S (hTerm p hp)
  apply Tendsto.limUnder_eq
  refine (tendsto_finsetSum S hInner).congr fun N => ?_
  change (∑ p ∈ S, ∑ q ∈ S, (a₁ p * a₂ q) * f N p q) =
    coord u (W N a₁ a₂).normalizedMarks.2.2
  rw [hCutoff N]
  simp only [map_sum, map_smul, smul_eq_mul, f]

private theorem wardPeriodizedFourier_singleProfile
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (p : ℤ × ℤ) :
    ∃ J : (ℝ × ℝ) → ℂ, HasCompactSupport J ∧
      packet7C3WardPeriodizedFourier D L J = Pi.single p 1 := by
  let P := packet7C3Parameters D
  let e (q : ℤ × ℤ) := P.chart (packet7C3WardPeriodicMode L q)
  let J : (ℝ × ℝ) → ℂ := Pi.single (e p) ((L : ℂ)^2)
  refine ⟨J, ?_, ?_⟩
  · have hSupport : Function.support J ⊆ {e p} := by
      intro z hz
      by_contra hz'
      apply hz
      dsimp only [J]
      rw [Pi.single_eq_of_ne (show z ≠ e p from hz')]
    exact (show IsCompact ({e p} : Set (ℝ × ℝ)) from isCompact_singleton).of_isClosed_subset
      isClosed_closure (closure_minimal hSupport isClosed_singleton)
  · have he : Function.Injective e := by
      intro q q' h
      have hMode : packet7C3WardPeriodicMode L q = packet7C3WardPeriodicMode L q' :=
        P.chartCLE.injective (by simpa only [GMT20Parameters.chartCLE_apply] using h)
      have hδ : 2 * Real.pi / L ≠ 0 := ne_of_gt (by positivity)
      have h₁ : (q.1 : ℝ) = (q'.1 : ℝ) := mul_left_cancel₀ hδ (congrArg Prod.fst hMode)
      have h₂ : (q.2 : ℝ) = (q'.2 : ℝ) := mul_left_cancel₀ hδ (congrArg Prod.snd hMode)
      exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    funext q
    change ((L : ℂ)^2)⁻¹ * J (e q) = (Pi.single p (1 : ℂ) : (ℤ × ℤ) → ℂ) q
    by_cases hqp : q = p
    · subst q
      simp [J, Complex.ofReal_ne_zero.mpr hL.ne']
    · have hJq : J (e q) = 0 := by
        dsimp only [J]
        rw [Pi.single_eq_of_ne (he.ne hqp)]
      rw [hJq, Pi.single_eq_of_ne hqp, mul_zero]

/-- On the compact complex disc the supported singleton transfers have
genuine normalized UV limits, so the expansion holds on the actual
joint zero-depth Ward seed for all finitely supported profile pairs. -/
theorem wardAbsorbedMarks_zero_mixed_eq_sum_singleTransfers_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ δ > (0 : ℝ), ∀ D : AdaptedInfraredCutoffData,
      packet7InitialRadius D / 2 ∈ K → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ᶠ L : ℝ in atTop, ∀ (g : ℂ), g ∈ ball 0 δ → ∀ (w₁ w₂ : ℤˣ)
        (a₁ a₂ : (ℤ × ℤ) → ℂ) (S : Finset (ℤ × ℤ)),
      (∀ p ∉ S, a₁ p = 0) → (∀ q ∉ S, a₂ q = 0) →
      let A := packet7C3WardAbsorbedMarks D g L w₁ w₂
      (A a₁ a₂ 0).2.2 =
        ∑ p ∈ S, ∑ q ∈ S, (a₁ p * a₂ q) • (A (Pi.single p 1) (Pi.single q 1) 0).2.2 := by
  obtain ⟨δ, hδ, hMark⟩ :=
    wardUVWeight_normalizedMarks_coord_tendsto_on_compact_complex K hK hpos d₀ hd₀
  refine ⟨δ, hδ, ?_⟩
  intro D hWidth hDisc
  filter_upwards [hMark D hWidth hDisc, eventually_gt_atTop (0 : ℝ)] with L hMarkL hL
  intro g hg w₁ w₂ a₁ a₂ S h₁ h₂ A
  apply wardAbsorbedMarks_zero_mixed_eq_sum_singleTransfers D g L w₁ w₂ a₁ a₂ S h₁ h₂
  intro p _ q _
  obtain ⟨J₁, hc₁, hJ₁⟩ := wardPeriodizedFourier_singleProfile D hL p
  obtain ⟨J₂, hc₂, hJ₂⟩ := wardPeriodizedFourier_singleProfile D hL q
  have hJ : ∀ i : Fin 2, HasCompactSupport (![J₁, J₂] i) := by
    intro i
    fin_cases i
    · exact hc₁
    · exact hc₂
  simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hJ₁, hJ₂]
    using (hMarkL ![w₁, w₂] ![J₁, J₂] hJ g hg).1

/-- Translation covariance makes the two-label shell sum diagonal in
opposite transfers, with the original weights of both test profiles. -/
theorem wardTestedShellScalar_eq_oppositeTransferSum_of_character_read
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (w₁ w₂ : ℤˣ) (j : ℕ) (a₁ a₂ : (ℤ × ℤ) → ℂ)
    (S : Finset (ℤ × ℤ)) (h₂ : ∀ q ∉ S, a₂ q = 0) :
    let c := packet7InitialRadius D
    let T := c / 2 * L
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂
    let Z (p q : ℤ × ℤ) :=
      (packet7C3WardAbsorbedWeight D g L j (A (Pi.single p 1) (Pi.single q 1) j)).mixedLog
    (∀ p ∈ S, ∀ q ∈ S, ∀ x, nativeOrdinaryTranslate c L T x (Z p q) =
      (finiteWindowTransferCharacter T x p * finiteWindowTransferCharacter T x q) • Z p q) →
    packet7C3WardTestedShellScalar D g L w₁ w₂ a₁ a₂ j =
      (∑ p ∈ S, ∑ q ∈ S, a₁ p * a₂ q * scalarPart (Z p q)) →
    packet7C3WardTestedShellScalar D g L w₁ w₂ a₁ a₂ j =
      ∑ p ∈ S, a₁ p * a₂ (-p) *
        packet7C3WardTestedShellScalar D g L w₁ w₂ (Pi.single p 1) (Pi.single (-p) 1) j := by
  classical
  intro c T A Z hChar hRead
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  rw [hRead]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single (-p)]
  · rfl
  · intro q hq hqp
    have hZ : scalarPart (Z p q) = 0 := by
      by_contra hz
      apply hqp
      have hpq : p + q = 0 := scalar_character_separates T hT p q fun x => by
        have h := congrArg scalarPart (hChar p hp q hq x)
        rw [scalar_translate, map_smul, smul_eq_mul] at h
        exact mul_right_cancel₀ hz (by simpa only [one_mul] using h.symm)
      calc
        q = -p + (p + q) := by abel
        _ = -p := by rw [hpq, add_zero]
    rw [hZ, mul_zero]
  · intro hq
    rw [h₂ (-p) hq, mul_zero, zero_mul]

end TiltedIsing.Impl.Reference.Packet7R1

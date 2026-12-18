-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodFullWardTestTransport
import TiltedIsing.Impl.Reference.C3WardCarrierExponential
import Mathlib.Tactic

/-! # Finite native vacuum readout on the honeycomb Ward carrier -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Height
open Filter

/-- The unsourced finite native partition, read on the square honeycomb
reference datum using the fixed unit-width Ward coupling. -/
def Packet9NativeFixedPeriodFiniteVacuumReadoutEq
    (G : AdaptedInfraredCutoffData) (P₀ : GMT20Parameters)
    (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (z : ℂ) (v : (ℤ × ℤ) → ℂ) : Prop :=
  gmt20FinitePartition P₀ packet7C3UVProfile packet7Gaussian z L N =
    referenceLatticeTorusPartition G.shell.referenceLatticeProfile (L • 1) hB N
      (z / (P₀.discriminant : ℂ)) v ∅

/-- At every finite cutoff, the native unsourced partition is the partition
of the reference lattice datum on the square honeycomb period, at the
canonical coupling and with the unit-width Ward potential. -/
theorem packet9_nativeFinitePartition_eq_referenceWardPartition
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P₀ : GMT20Parameters) (hP₀ : P₀ = packet7C3Parameters G)
    (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (z : ℂ) :
    Packet9NativeFixedPeriodFiniteVacuumReadoutEq G P₀ P L hL hB N z
      (fun p => (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier
        (referenceLatticePeriodicMomentum (L • 1) p)) := by
  classical
  subst P₀
  change gmt20FinitePartition (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian z L N =
    referenceLatticeTorusPartition G.shell.referenceLatticeProfile (L • 1) hB N
      (z / ((packet7C3Parameters G).discriminant : ℂ))
      (fun p => (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier
        (referenceLatticePeriodicMomentum (L • 1) p)) ∅
  let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
  let v p := (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier
    (referenceLatticePeriodicMomentum (L • 1) p)
  let P₀ := packet7C3Parameters G
  let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
    (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
  let V := gmt20NativeUVVertex P₀ packet7C3UVProfile packet7Gaussian z L N
  have hpotential : v = gmt20NativeUVTransfer packet7Gaussian L := by
    funext p
    change (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier
      (referenceLatticePeriodicMomentum (L • 1) p) = _
    rw [packet7C3WardGaussian_eq_native P 1 zero_lt_one L hL p]
    rfl
  have hread := packet7C3WardCarrierGaussian_read_exp G hχ packet7Gaussian z L hL hB N
    (1 : Alg (irDim (gmt20NativeUVRadius N) L))
  change gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
      (F (expTrunc V * 1)) =
      referenceLatticeCarrierWardInsertion D (z / ((packet7C3Parameters G).discriminant : ℂ))
      (gmt20NativeUVTransfer packet7Gaussian L) (F 1) at hread
  have hmap := packet9_signedFinitePartition_eq_mappedExp_of_profile
    G hχ L hL hB N z (m := 1) (J := fun _ _ _ => 0) (t := fun _ => 0)
  have hfinite : gmt20FinitePartition P₀ packet7C3UVProfile packet7Gaussian z L N =
      gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
        (F (expTrunc V)) := by
    have ht : (fun _ : Fin 1 => (0 : ℂ)) = (0 : Fin 1 → ℂ) := by
      funext i
      simp
    rw [ht] at hmap
    have hmap' : scalarPart (partialWick
        (gmt20NativeFullCovariance P₀ packet7C3UVProfile L N)
        (expTrunc (substitute (V + gmt20SignedUVSourceTerm P₀ packet7C3UVProfile L N
          (m := 1) (fun (_ : Fin 1) (_ : ℤˣ) (_ : ℝ × ℝ) => (0 : ℂ)) 0)))) =
        gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
          (F (expTrunc (V + gmt20SignedUVSourceTerm P₀ packet7C3UVProfile L N
            (m := 1) (fun (_ : Fin 1) (_ : ℤˣ) (_ : ℝ × ℝ) => (0 : ℂ)) 0))) := by
      simpa only [gmt20SignedFinitePartition] using hmap
    rw [gmt20SignedUVSourceTerm_zero, add_zero] at hmap'
    change gmt20FinitePartition P₀ packet7C3UVProfile packet7Gaussian z L N = _ at hmap'
    simpa only [V] using hmap'
  have hread' : gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
      (F (expTrunc V)) =
      referenceLatticeCarrierWardInsertion D (z / ((packet7C3Parameters G).discriminant : ℂ))
        (gmt20NativeUVTransfer packet7Gaussian L) 1 := by
    simpa only [mul_one, map_one] using hread
  rw [hfinite, hread', referenceLatticeCarrierWardInsertion_one]
  unfold referenceLatticeTorusPartition
  change referenceLatticeCarrierPartition D
      (z / ((packet7C3Parameters G).discriminant : ℂ))
        (gmt20NativeUVTransfer packet7Gaussian L) ∅ =
    referenceLatticeCarrierPartition D
      (z / ((packet7C3Parameters G).discriminant : ℂ)) v ∅
  rw [hpotential]

/-- A single small-coupling radius gives eventual nonvanishing of the
native finite vacuum at every period `L ≥ 1`. The period dependent positive
lower bound and cutoff are allowed to depend on `L`. -/
theorem packet9_nativeFinitePartition_eventually_ne_zero_of_unitCarrierVacuum
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    ∃ ε > (0 : ℝ), ∀ u : ℝ,
      ‖(u : ℂ) / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ ε →
      ∀ L : ℝ, 1 ≤ L →
        ∀ hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0,
          ∃ d > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
            packet9FinitePartition G u L (n : ℤ) ≠ 0 := by
  let Q := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
  have hQ := referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {1}
  have hK : IsCompact K := isCompact_singleton
  have hvol : ∀ S ∈ K, referenceLatticeVolume S = 1 := by
    intro S hS
    rw [Set.mem_singleton_iff.mp hS]
    simp [referenceLatticeVolume]
  obtain ⟨ε, hε, hbound⟩ := referenceLatticeWardVacuum_unitCarrier_eventually_norm_ge_of_gaussianWidth
    Q hQ zero_lt_one le_rfl G.shell.referenceLatticeProfile K hK hvol
  refine ⟨ε, hε, ?_⟩
  intro u hu L hL hB
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hV : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
  have hroot : Real.sqrt (L ^ 2) = L := Real.sqrt_sq (le_of_lt hLpos)
  have hB' : ((Real.sqrt (L ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) := by
    simpa only [hroot] using hB
  obtain ⟨d, hd, hN⟩ := hbound 1 (by simp [K]) (L ^ 2) hV hB'
  refine ⟨d, hd, ?_⟩
  let gRef : ℂ := (u : ℂ) / ((packet7C3Parameters G).discriminant : ℂ)
  have hN' : ∀ᶠ n : ℕ in atTop, packet9FinitePartition G u L (n : ℤ) ≠ 0 := by
    filter_upwards [hN] with n hn
    have hnBound := hn gRef hu
    have hread := packet9_nativeFinitePartition_eq_referenceWardPartition
      G hχ (packet7C3Parameters G) rfl P L hLpos hB n (u : ℂ)
    have hnorm : d ≤ ‖packet9FinitePartition G u L (n : ℤ)‖ := by
      change d ≤ ‖gmt20FinitePartition (packet7C3Parameters G) packet7C3UVProfile
        packet7Gaussian (u : ℂ) L (n : ℤ)‖
      rw [hread]
      simpa only [gRef, hroot] using hnBound
    intro hz
    have hzero : ‖packet9FinitePartition G u L (n : ℤ)‖ = 0 := by rw [hz]; simp
    rw [hzero] at hnorm
    exact (not_le_of_gt hd) hnorm
  exact hN'

/-- The finite cumulant equality part of the full-Ward readout, with its
period threshold chosen before the annular profile. -/
def Packet9NativeFixedPeriodFullWardCumulantReadoutOn
    (D : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ k₁ : ℕ+,
      ∀ k : ℕ+, k₁ ≤ k →
        ∀ a : Fin m → EdgeSourceProfiles,
          (ha : Packet10UniformAnnularEdgeProfiles ε R S a) →
            ∀ L : ℝ, (hL : 1 ≤ L) →
              ∀ᶠ n : ℕ in atTop,
                packet9FiniteCumulant D u
                    (fun i ω => packet9TransportedSourceR c (a i) k ω) L n =
                  referenceLatticeHigherAnnularCutoff
                    (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one) χ
                    (L • 1) (by
                      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
                      exact mul_ne_zero
                        (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hL)))
                        one_ne_zero)
                    (fun i ω => packet9FullWardReferenceTest D u c (a i) k ω)
                    (fun i ω => packet9FullWardReferenceTest_fourier_hasCompactSupport
                      ha D u c k i ω)
                    n ((u : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))

/-- The finite cumulant identity supplies the full-Ward readout once the
matched coupling lies in the unit-carrier vacuum disc. The vacuum cutoff is
intersected with the cumulant cutoff, preserving the threshold before the
profile list and both chiralities. -/
theorem packet9_nativeFixedPeriodFullWardReadoutOn_of_cumulantEq_and_smallCoupling
    (D : AdaptedInfraredCutoffData)
    (hχ : ∀ q, D.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hsmall : ‖(u : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤
      Classical.choose (packet9_nativeFinitePartition_eventually_ne_zero_of_unitCarrierVacuum
        D hχ P))
    (hEq : Packet9NativeFixedPeriodFullWardCumulantReadoutOn D P χ u c) :
    Packet9NativeFixedPeriodFullWardReadoutOn D P χ u c := by
  have hvac := Classical.choose_spec
    (packet9_nativeFinitePartition_eventually_ne_zero_of_unitCarrierVacuum D hχ P)
  rcases hvac with ⟨_, hVac⟩
  have hVacAt (L : ℝ) (hL : 1 ≤ L)
      (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) :
      ∀ᶠ n : ℕ in atTop, packet9FinitePartition D u L (n : ℤ) ≠ 0 := by
    obtain ⟨_, _, hN⟩ := hVac u hsmall L hL hB
    exact hN
  simp only [Packet9NativeFixedPeriodFullWardReadoutOn,
    Packet9NativeFixedPeriodFullWardCumulantReadoutOn] at hEq ⊢
  intro m hm ε R S
  obtain ⟨k₁, hEqAt⟩ := hEq m hm ε R S
  refine ⟨k₁, ?_⟩
  intro k hk a ha L hL
  have hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    exact mul_ne_zero
      (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hL))) one_ne_zero
  filter_upwards [hVacAt L hL hB, hEqAt k hk a ha L hL] with n hn he
  exact ⟨hn, he⟩

end TiltedIsing.Impl.RG.Weak51

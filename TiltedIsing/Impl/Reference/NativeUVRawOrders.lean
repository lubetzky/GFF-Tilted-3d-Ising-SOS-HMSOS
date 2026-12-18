-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import all TiltedIsing.Impl.Reference.C3WardRestoredReadout
import all TiltedIsing.Impl.Reference.C3WardTestedLimit
import TiltedIsing.Impl.Reference.C3WardFreeCalibration
import TiltedIsing.Impl.Reference.C3WardFiniteMoments
import TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # UV cutoff removal for uncalibrated tested density orders -/

public section

open Filter MeasureTheory Set
open scoped Topology TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters
/-- Transport the tested cumulant with the density fixed at its free normalization. -/
theorem nativeUVRawTestedCumulant_eq_transported
    {r q : ℕ} (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin q → ℤˣ) (S : Fin q → Finset (ℤ × ℤ)) (a : Fin q → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let J := ((phiGen.comp (gmt20NativeUVExternalGen m)).comp
      (packet7C3SignedFieldProjection e d)).comp (packet7C3FourierMask keep)
    let U : Fin (r+q) → Alg m :=
      Fin.addCases (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
        (fun i => packet7C3WardTestedDensity G 0 L N (ω i) (a i))
    let V : Fin (r+q) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) :=
      Fin.addCases (fun _ => referenceDensityTorusInteraction T hT (M+1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))
        (fun i => ∫ z : ReferenceUVSquareTorus T, packet7C3WardSpatialProfile T (S i) (a i) z •
          referenceUV_densityOnTorus T hT (M+1) (decide (ω i = 1)) z)
    let A (_i : Fin q) := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
    let D := -nativeUVC3TopBandCovariance T hT top 0 M
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
    E₀ (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))) =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
        E₀ (gaussianCovarianceJointCumulant D (fun i => referenceUV_externalSubstitution J (V i))) := by
  classical
  intro s P N T hT b c m E e d keep J U V A D C E₀
  let B := gmt20NativeUVBareColourMap m
  let R := ExteriorAlgebra.map (packet7C3FourierMask keep)
  let F := ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e d)
  let Q := (phiGen.comp (gmt20NativeUVExternalGen m)).comp (packet7C3SignedFieldProjection e d)
  let X i := B (U i)
  have hU (i : Fin (r+q)) : ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i) = U i := by
    refine Fin.addCases (motive := fun j =>
      ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X j) = U j) ?_ ?_ i
    · intro j
      simpa only [U, X, Fin.addCases_left] using packet7C3_restore_uvVertex G g L N
    · intro j
      simpa only [U, X, B, Fin.addCases_right] using
        packet7C3_restore_testedDensity G 0 L N (ω j) (a j)
  let p : Fin (r+q) → ℂ := Fin.addCases (fun _ => g / (P.discriminant : ℂ)) A
  have hV (i : Fin (r+q)) : F (X i) = R (p i • V i) := by
    refine Fin.addCases (motive := fun j => F (X j) = R (p j • V j)) ?_ ?_ i
    · intro j
      have h := packet7C3_bareVertex_eq_maskedTorusInteraction G L hL k hs hk top M htop g
      dsimp only at h
      rw [referenceDensityTorusInteraction_eq_smul] at h
      simpa only [U, V, X, p, Fin.addCases_left] using h
    · intro j
      have h := packet7C3WardTestedDensity_eq_transportedSpatial G L hL k hs hk top M htop
        0 (ω j) (S j) (a j) (ha j)
      simp only [packet7C3WardInitialDensity_zero, mul_one] at h
      change F (B (packet7C3WardTestedDensity G 0 L N (ω j) (a j))) =
        A j • R (∫ z : ReferenceUVSquareTorus T, packet7C3WardSpatialProfile T (S j) (a j) z •
          referenceUV_densityOnTorus T hT (M+1) (decide (ω j = 1)) z) at h
      simpa only [U, V, X, p, Fin.addCases_right, map_smul] using h
  have h := packet7C3_uvJointCumulant_eq_canonicalProjection G L hL k hs hk top M htop X
  change E₀ (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i))))) =
    E₀ (gaussianCovarianceJointCumulant D
      (fun i => referenceUV_externalSubstitution Q (F (X i)))) at h
  simp_rw [hU, hV] at h
  rw [h, packet7C3_topCumulant_map_fourierMask T hT top M hM Q (fun i => p i • V i)]
  simp only [map_smul]
  rw [← firstSourceCumulantMultilinear_gaussian D, MultilinearMap.map_smul_univ,
    firstSourceCumulantMultilinear_gaussian, map_smul, Fin.prod_univ_add]
  simp only [p, Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  change ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
    E₀ (gaussianCovarianceJointCumulant D (fun i => referenceUV_externalSubstitution J (V i))) = _
  rfl

/-- The signed UV cumulant order with the bare coupling on the interaction vertices. -/
@[expose] noncomputable def nativeUVRawOrder {q : ℕ}
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ) (r : ℕ)
    (ω : Fin q → ℤˣ) (a : Fin q → (ℤ × ℤ) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) : ℂ :=
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let U : Fin (r+q) → Alg (irDim b L) :=
    Fin.addCases (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
      (fun i => packet7C3WardTestedDensity G 0 L N (ω i) (a i))
  let E := (gmt20NativeRestrictModes b c L).comp phiEmbed
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  (r.factorial : ℂ)⁻¹ * (basis _).coord u
    (E (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))))

/-- Read the uncalibrated cumulant by the restored C.3 position pairings. -/
theorem nativeUVRawOrder_eq_restoredPairings
    {r q : ℕ} [Nonempty (Fin (r+q))]
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin q → ℤˣ) (S : Fin q → Finset (ℤ × ℤ)) (a : Fin q → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (j : Fin u.card ⊕ Fin q) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let v := nativeUVTorusPotential T s hT hs
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let J (i : Fin q) := packet7C3WardSpatialProfile T (S i) (a i)
    let A (_i : Fin q) := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
    Continuous v → (∀ z, v (-z) = v z) →
    nativeUVRawOrder G g L ((M : ℤ)+k+1) r ω a u =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (q.factorial : ℂ) *
        ∑ β, ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius G) L T d u β J y
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
              (fun i => decide (ω i = 1)) β j] := by
  intro s P T hT v d J A hv hev
  let N : ℤ := (M : ℤ)+k+1
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let m := irDim b L
  let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
  let e := ((irEquiv b L).symm.toEmbedding.trans
    (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
  let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
  let Q := ((phiGen.comp (gmt20NativeUVExternalGen m)).comp
    (packet7C3SignedFieldProjection e d)).comp (packet7C3FourierMask keep)
  let R := (packet7C3UVRetainedGenerator b c L).comp (phiEmbedGen.comp Q)
  have hR : ExteriorAlgebra.map R =
      ((gmt20NativeRestrictModes b c L).comp phiEmbed).comp (ExteriorAlgebra.map Q) := by
    simp only [R, ← ExteriorAlgebra.map_comp_map, packet7C3UVRetainedGenerator_map, phiEmbed,
      AlgHom.comp_assoc]
  have hc : c = 2*s := by dsimp only [c, s]; ring
  have hkeep (p) (hp : p ∈ irModes c L) : nativeUVC3TopCutoff T top M p ≠ 0 := by
    rw [hc] at hp
    rw [packet7C3Retained_topCutoff_eq_one s L hs hL top M hM p hp]
    exact one_ne_zero
  have hb : irModes c L ⊆ irModes b L := fun p hp =>
    packet7C3ActiveTopMode_mem_native G L hL N top M htop p (hkeep p hp)
  have hprobe (β : Bool × Bool) (x : ℝ × ℝ) :
      R (referenceUV_positionFieldVector T hT (M+1) β.1 β.2 x) =
        packet7C3RetainedPositionProbe c L T d β x :=
    packet7C3MaskedPositionProbe_eq_retained G L hL k hs hk top M β x hb hkeep
  have hJ (i : Fin q) : Continuous (J i) :=
    packet7C3WardSpatialProfile_continuous T (S i) (a i)
  have htest (β : Fin u.card → Bool × Bool) :=
    packet7C3WardRetainedTest_measurable_bounded c L T d u β J hJ
  have hlen : 2 * (2 * irDim c L) = 4 * irDim (packet7InitialRadius G) L := by
    dsimp only [c]
    omega
  have hread := wardRestoredReadout_index (r := r) hlen
    T hT top M v hv hev (fun i => decide (ω i = 1)) J hJ u j R
  dsimp only at hread
  simp only [hprobe, hR, AlgHom.comp_apply] at hread
  have hread' := hread (fun β => (htest β).1) (fun β => (htest β).2)
  simp only [nativeUVC3TestedCumulant_map_retained, LinearMap.comp_id] at hread'
  have htransport := nativeUVRawTestedCumulant_eq_transported (r := r)
    G g L hL k hs hk top M hM htop ω S a ha
  dsimp only at htransport
  have hread'' := hread'.symm
  change (∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
          (fun i => decide (ω i = 1)) β j]) = _ at hread''
  unfold nativeUVRawOrder
  dsimp only
  rw [htransport, map_smul, smul_eq_mul, hread'']
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  have hfactors : (q.factorial : ℂ) * ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ =
      (r.factorial : ℂ)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [mul_assoc _ (q.factorial : ℂ), ← mul_assoc (q.factorial : ℂ), hfactors]
  exact mul_left_comm _ _ _

/-- Choose one spatial test and upper dilation for all cutoffs in the order series. -/
theorem nativeUVRawOrder_periodized_eq_restoredPairings
    {q : ℕ} (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (Jhat : Fin q → (ℝ × ℝ) → ℂ) (hJhat : ∀ i, HasCompactSupport (Jhat i)) :
    let s := packet7InitialRadius G / 2
    let T := s*L
    ∃ (hs : 0 < s) (k : ℤ) (top : NativeUVC3TopDilation) (S : Fin q → Finset (ℤ × ℤ)),
      ∀ [Fact (0 < T)], 1 ≤ T →
    ∀ (g : ℂ) (ω : Fin q → ℤˣ) (r : ℕ) [Nonempty (Fin (r+q))]
      (M : ℕ) (_ : 1 ≤ M)
      (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (j : Fin u.card ⊕ Fin q),
      let P := packet7C3Parameters G
      let hT := mul_pos hs hL
      let v := nativeUVTorusPotential T s hT hs
      let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
      let a (i : Fin q) := packet7C3WardPeriodizedFourier G L (Jhat i)
      let J (i : Fin q) := packet7C3WardSpatialProfile T (S i) (a i)
      let A (_i : Fin q) := (s : ℂ) * (L : ℂ)^2 /
        ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
      nativeUVRawOrder G g L ((M : ℤ)+k+1) r ω a u =
        ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (q.factorial : ℂ) *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius G) L T d u β J y
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
                (fun i => decide (ω i = 1)) β j] := by
  intro s T
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
  choose S hS using fun i => packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport
    G L hL (Jhat i) (hJhat i)
  refine ⟨hs, k, top, S, ?_⟩
  intro _ hside g ω r _ M hM u j
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have h := H T (mul_pos hs hL) hside
  exact nativeUVRawOrder_eq_restoredPairings G g L hL k hs hk top M hM (htop L hL M)
    ω S (fun i => packet7C3WardPeriodizedFourier G L (Jhat i)) hS u j h.continuous h.even

/-- Uniform summability and orderwise limits for the uncalibrated positive-field series. -/
theorem nativeUVRawOrder_shiftedPositiveSeries_cutoff_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        let s := packet7InitialRadius G / 2
        let P := packet7C3Parameters G
        ∀ (L : ℝ) (_hL : 0 < L), 1 ≤ s*L →
          ∀ {q : ℕ} (shift : ℕ) (_ : 0 < shift+q)
            (ω : Fin q → ℤˣ) (Jhat : Fin q → (ℝ × ℝ) → ℂ)
            (_hJhat : ∀ i, HasCompactSupport (Jhat i))
            (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (_ : 2 ≤ u.card)
            (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
          let a (i : Fin q) := packet7C3WardPeriodizedFourier G L (Jhat i)
          let C N r := nativeUVRawOrder G g L N (r+shift) ω a u
          ∃ B : ℕ → ℝ, Summable B ∧ (∀ᶠ N : ℤ in atTop, ∀ r, ‖C N r‖ ≤ B r) ∧
            ∃ b : ℕ → ℂ, ∀ r, Tendsto (fun N : ℤ => C N r) atTop (𝓝 (b r)) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨γ, hγ, H⟩ := nativeUVC3TopFullPairing_geometric_of_positive_vertices_on_compact K hK hpos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s P L hL hside q shift hshift ω Jhat hJhat u hu g hg a C
  let T := s*L
  obtain ⟨hs', k, top, S, hC⟩ := nativeUVRawOrder_periodized_eq_restoredPairings G L hL Jhat hJhat
  let hT : 0 < T := mul_pos hs' hL
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  let w : K := ⟨s, hWidth⟩
  let v := nativeUVTorusPotential T s hT hs'
  let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let J i := packet7C3WardSpatialProfile T (S i) (a i)
  let A (_i : Fin q) := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
  let z := g / (P.discriminant : ℂ)
  let F := (∏ i, A i) * (q.factorial : ℂ)
  let j : Fin u.card ⊕ Fin q := .inl ⟨0, by omega⟩
  let X (M r : ℕ) (β : Fin u.card → Bool × Bool) :=
    ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius G) L T d u β J y
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
          (fun i => decide (ω i = 1)) β j]
  have hJ (i : Fin q) : Continuous (J i) :=
    packet7C3WardSpatialProfile_continuous T (S i) (a i)
  have hX (β : Fin u.card → Bool × Bool) :
      ∃ D ≥ 0, ∃ b : ℕ → ℂ, ∀ M r,
        ‖X M (r+shift) β‖ * γ^(r+shift) ≤ D ∧
          ‖X M (r+shift) β - b (r+shift)‖ * γ^(r+shift) ≤ D * (3/4 : ℝ)^M := by
    obtain ⟨hm, D, hD⟩ :=
      packet7C3WardRetainedTest_measurable_bounded (packet7InitialRadius G) L T d u β J hJ
    obtain ⟨E, hE, b, hb⟩ := H w T hT hside hu (fun i => decide (ω i = 1)) β j _ hm D hD
    exact ⟨E, hE, b, fun M r => hb top M (r+shift) (by omega)⟩
  choose D hD b hb using hX
  let B r := (‖F‖ * ∑ β, D β) * (‖z‖ / γ)^(r+shift)
  have hB : Summable B :=
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hγ.le)
      ((div_lt_one hγ).mpr hg)).comp_injective (fun a b h => Nat.add_right_cancel h)).mul_left _
  have hread (M r : ℕ) (hM : 1 ≤ M) :
      C ((M : ℤ)+k+1) r = (z^(r+shift) * F) * ∑ β, X M (r+shift) β := by
    have labelsNonempty : Nonempty (Fin (r+shift+q)) := ⟨⟨0, by omega⟩⟩
    have h := hC hside g ω (r+shift) M hM u j
    change C ((M : ℤ)+k+1) r =
      ((z^(r+shift) * ∏ i, A i) * (q.factorial : ℂ)) * ∑ β, X M (r+shift) β at h
    rw [mul_assoc (z^(r+shift))] at h
    exact h
  have hweighted (N : ℤ) (hN : k+2 ≤ N) (r : ℕ) :
      ‖C N r‖ ≤ B r ∧
        ‖C N r - (z^(r+shift) * F) * ∑ β, b β (r+shift)‖ ≤ B r * (3/4 : ℝ)^(N-k-1).toNat := by
    let M := (N-k-1).toNat
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hindex : (M : ℤ)+k+1 = N := by dsimp [M]; omega
    have hn : ‖z^(r+shift) * F‖ = (‖F‖ * (‖z‖/γ)^(r+shift)) * γ^(r+shift) := by
      rw [norm_mul, norm_pow, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hγ.ne'), mul_comm]
    have hsum (Y : (Fin u.card → Bool × Bool) → ℂ) (K : ℝ)
        (hY : ∀ β, ‖Y β‖ * γ^(r+shift) ≤ D β * K) :
        ‖(z^(r+shift) * F) * ∑ β, Y β‖ ≤ B r * K := by
      rw [norm_mul, hn, mul_assoc, mul_comm (γ^(r+shift))]
      calc
        _ ≤ (‖F‖ * (‖z‖/γ)^(r+shift)) * ((∑ β, ‖Y β‖) * γ^(r+shift)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) (by positivity)
        _ ≤ (‖F‖ * (‖z‖/γ)^(r+shift)) * ∑ β, D β * K := by
          rw [Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hY β) (by positivity)
        _ = B r * K := by rw [← Finset.sum_mul]; unfold B; ring
    rw [← hindex, hread M r hM]
    rw [show ((M : ℤ) + k + 1 - k - 1).toNat = M by omega]
    refine ⟨?_, ?_⟩
    · simpa only [mul_one] using hsum (X M (r+shift)) 1 (fun β => by simpa only [mul_one] using (hb β M r).1)
    · rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact hsum (fun β => X M (r+shift) β - b β (r+shift)) ((3/4 : ℝ)^M) (fun β => (hb β M r).2)
  refine ⟨B, hB, (eventually_ge_atTop (k+2)).mono fun N hN r => (hweighted N hN r).1,
    fun r => (z^(r+shift) * F) * ∑ β, b β (r+shift), fun r => ?_⟩
  have hM : Tendsto (fun N : ℤ => (N-k-1).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop ((m : ℤ)+k+1)] with N hN
    omega
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hG := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ))
    (by norm_num)).comp hM).const_mul (B r)
  simp only [mul_zero] at hG
  exact squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
    ((eventually_ge_atTop (k+2)).mono fun N hN => (hweighted N hN r).2) hG

end TiltedIsing.Impl.Reference

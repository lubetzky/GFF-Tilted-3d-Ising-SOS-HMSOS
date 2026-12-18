-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardTestedCumulant
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCumulant
public import TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import Mathlib.Tactic

/-! # Restored Fourier tests for the native C.3 Ward UV readouts -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The full Haar test on a retained native word and independently
labelled insertions. Its generators and source profiles are fixed
at the original retained radius, independently of the UV cutoff. -/
@[expose] noncomputable def packet7C3WardRetainedTest
    (c L T : ℝ) (d : ℂ) {q : ℕ} (u : Finset (Fin (4*irDim c L)))
    (β : Fin u.card → Bool × Bool) (J : Fin q → ReferenceUVSquareTorus T → ℂ)
    (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) : ℂ :=
  (∏ i, J i (referenceUV_toSquareTorus T (y (.inr i)))) *
    (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
      (fun i => packet7C3RetainedPositionProbe c L T d (β i) (y (.inl i))))

/-- The tests applied to the restored UV measures are measurable and
bounded by constants independent of the cutoff and coupling order. -/
theorem packet7C3WardRetainedTest_measurable_bounded
    (c L T : ℝ) [Fact (0 < T)] (d : ℂ) {q : ℕ} (u : Finset (Fin (4*irDim c L)))
    (β : Fin u.card → Bool × Bool) (J : Fin q → ReferenceUVSquareTorus T → ℂ)
    (hJ : ∀ i, Continuous (J i)) :
    Measurable (packet7C3WardRetainedTest c L T d u β J) ∧
      ∃ B : ℝ, ∀ y, ‖packet7C3WardRetainedTest c L T d u β J y‖ ≤ B := by
  obtain ⟨hmeas, B, hB⟩ := packet7C3RetainedPositionProbe_test_measurable_bounded c L T d (q := q) u β
  have hbound (i : Fin q) : ∃ C : ℝ, ∀ x, ‖J i x‖ ≤ C := by
    have hcompact := (isCompact_univ : IsCompact (Set.univ : Set (ReferenceUVSquareTorus T)))
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (hJ i).continuousOn
    exact ⟨C, fun x => hC x (Set.mem_univ _)⟩
  choose C hC using hbound
  refine ⟨(Finset.measurable_prod _ fun i _ =>
    (hJ i).measurable.comp ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _))).mul
      hmeas, ⟨(∏ i, C i) * B, ?_⟩⟩
  intro y
  unfold packet7C3WardRetainedTest
  rw [norm_mul, norm_prod]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hC i _))
    (hB y) (norm_nonneg _) (Finset.prod_nonneg fun i _ => (norm_nonneg (J i 0)).trans (hC i 0))

/-- The signed order-`r` cumulant coordinate with the coupling
Taylor factor. Its test insertions are the ones used in the UV weight. -/
@[expose] noncomputable def packet7C3WardUVOrder {q : ℕ}
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ) (r : ℕ)
    (ω : Fin q → ℤˣ) (a : Fin q → (ℤ × ℤ) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) : ℂ :=
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let U : Fin (r+q) → Alg (irDim b L) :=
    Fin.addCases (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
      (fun i => packet7C3WardTestedDensity G g L N (ω i) (a i))
  let E := (gmt20NativeRestrictModes b c L).comp phiEmbed
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  (r.factorial : ℂ)⁻¹ * (basis _).coord u
    (E (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))))

private theorem wardRestoredReadout_index
    {r q d l : ℕ} (hlen : 2*d = l) [Nonempty (Fin (r+q))]
    (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (top : NativeUVC3TopDilation) (M : ℕ)
    (v : ReferenceUVSquareTorus T → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (J : Fin q → ReferenceUVSquareTorus T → ℂ)
    (hJ : ∀ i, Continuous (J i))
    (u : Finset (Fin l)) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) →ₗ[ℂ]
      (Fin l → ℂ)) :
    let V : Fin (r+q) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) :=
      Fin.addCases (fun _ => referenceDensityTorusInteraction T hT (M+1) 1
        (referenceUV_potentialFourier T v))
        (fun i => ∫ z : ReferenceUVSquareTorus T, J i z •
          referenceUV_densityOnTorus T hT (M+1) (χ i) z)
    let Q := fun (β : Bool × Bool) x => P (referenceUV_positionFieldVector T hT (M+1) β.1 β.2 x)
    let test := fun (β : Fin u.card → Bool × Bool) (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) =>
      (∏ i, J i (referenceUV_toSquareTorus T (y (.inr i)))) *
        (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
          (ExteriorAlgebra.ιMulti ℂ u.card (fun i => Q (β i) (y (.inl i))))
    (∀ β, Measurable (test β)) → (∀ β, ∃ B : ℝ, ∀ y, ‖test β y‖ ≤ B) →
    (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) *
      (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
        (ExteriorAlgebra.map P (gaussianCovarianceJointCumulant (-nativeUVC3TopBandCovariance T hT top 0 M)
          (fun i => referenceUV_externalSubstitution LinearMap.id (V i)))) =
      ∑ β, ∫ᵛ y, test β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M χ β j] := by
  subst l
  intro V Q test htest hbound
  rw [nativeUVC3TestedCumulant_map_retained, LinearMap.comp_id]
  exact nativeUVC3TopTestedCumulant_coord_eq_restoredPairings T hT top M v hv hev χ J hJ u j P htest hbound

/-- On each retained word the actual finite native Ward cumulant reads
the restored C.3 coefficient at the same dilation and width. Each
independent source has its own profile and chirality. The source
factorial removes precisely the polarization of the restored measure. -/
theorem packet7C3WardUVOrder_eq_restoredPairings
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
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
    Continuous v → (∀ z, v (-z) = v z) →
    packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r ω a u =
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
  have htransport := packet7C3WardTestedCumulant_eq_transported (r := r)
    G g L hL k hs hk top M hM htop ω S a ha
  dsimp only at htransport
  have hread'' := hread'.symm
  change (∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
          (fun i => decide (ω i = 1)) β j]) = _ at hread''
  unfold packet7C3WardUVOrder
  dsimp only
  rw [htransport, map_smul, smul_eq_mul, hread'']
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  have hfactors : (q.factorial : ℂ) * ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ =
      (r.factorial : ℂ)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [mul_assoc _ (q.factorial : ℂ), ← mul_assoc (q.factorial : ℂ), hfactors]
  exact mul_left_comm _ _ _

end TiltedIsing.Impl.Reference

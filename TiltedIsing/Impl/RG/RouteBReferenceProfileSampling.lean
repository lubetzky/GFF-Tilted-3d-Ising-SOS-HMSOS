-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAnchorSampling
public import TiltedIsing.Impl.RG.StatementCards
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSpectrum
import TiltedIsing.Impl.RG.ReferenceDensitySchwartzTestClass
import TiltedIsing.Impl.RG.HeightMomentumConvention
import TiltedIsing.Impl.RG.SelectedPatchMatrix

/-! # Sampling the colour-resolved source product at its common anchor -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap BigOperators
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- At a selected lattice point, the reflected profile of one colour
is the actual lattice source of that colour in the edge coordinates. -/
theorem packet9RouteB_colourProfile_sample
    {m : ℕ} (a : Fin m → EdgeSourceProfiles) (k : ℕ+) (i : Fin m) (c : Fin 3) (x : ℤ × ℤ) :
    packet9TransportedSourceR (fun r _ => if r = c then 1 else 0) (a i) k true
      (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x))) =
      packet9LatticeProfiles a k i (x, c) := by
  classical
  have hReflect :
      packet8ModeMomentum
        (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x))) =
      referenceLatticePoint ((finTwoArrowEquiv ℤ).symm x) := by
    obtain ⟨h₀, h₁⟩ := packet8ModeMomentum_coord
      (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x)))
    ext j
    fin_cases j
    · exact h₀
    · change packet8ModeMomentum
        (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x))) 1 =
          referenceLatticePoint ((finTwoArrowEquiv ℤ).symm x) 1
      rw [h₁]
      simp [referenceLatticePoint, selectedPatchFourierCoord, finTwoArrowEquiv]
  change packet9TransportedSource (fun r _ => if r = c then 1 else 0) (a i) k true
    (packet8ModeMomentum
      (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x)))) = _
  rw [hReflect, packet9TransportedSource_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    packet9LatticeProfiles, smoothSource_latticeProfile, packet9ComplexProfile]
  simp [Complex.real_smul]

private theorem inverseProfile_fourier_band {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ}
    {a : Fin m → EdgeSourceProfiles} (ha : Packet10UniformAnnularEdgeProfiles ε R S a)
    (k : ℕ+) (c : Fin 3 → Bool → ℂ) (i : Fin m) (p : ReferenceSamplingPlane)
    (hp : -p ∈ tsupport (𝓕 (⇑(packet9TransportedSourceR c (a i) k true) :
      ReferenceSamplingPlane → ℂ))) :
    (2 * Real.pi * ((k : ℕ) : ℝ)) * ‖p‖ ≤ R := by
  rw [packet9TransportedSourceR_fourier_eq] at hp
  have hA : packet8ModeMomentum (-p) ∈ tsupport
      (𝓕 (⇑(packet9TransportedSource c (a i) k true) : ReferenceSamplingPlane → ℂ)) :=
    (Set.ext_iff.mp (tsupport_comp_eq_preimage _ packet8ModeMomentum.toHomeomorph) (-p)).mp hp
  have h := (packet9_transportedSource_fourier_tsupport_subset c (a i) k true
    (ha.2.2.2.1 i k) hA).2
  rwa [LinearIsometryEquiv.norm_map, norm_neg] at h

/-- On the inverse-Fourier support of each ordered colour test, the
physical angular momentum lies in the corresponding sampling band. -/
theorem packet9RouteB_colourProfile_angularMomentum_le
    {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (c : Fin 3) (i : Fin m) (p : ReferenceSamplingPlane)
    (hp : (𝓕⁻ (packet9TransportedSourceR (fun r _ => if r = c then 1 else 0) (a i) k true) :
      𝓢(ReferenceSamplingPlane, ℂ)) p ≠ 0) :
    ‖referenceWickAngularMomentum p‖ ≤ R / ((k : ℕ) : ℝ) := by
  have h := inverseProfile_fourier_band ha k (fun r _ => if r = c then 1 else 0) i p
    (subset_closure (by
      simpa only [Function.mem_support, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq_fourier_neg] using hp))
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hNorm (q : ReferenceSamplingPlane) : ‖referencePairCoordinates q‖ ≤ ‖q‖ := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨PiLp.norm_apply_le q 0, PiLp.norm_apply_le q 1⟩
  refine (hNorm _).trans ?_
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), le_div_iff₀ hk]
  simpa only [mul_right_comm] using h

/-- For the actual colour profiles, the product of their shifted
samples sums over the common anchor to the continuous translation test.
Total source bandwidth below one reciprocal period suffices. -/
theorem packet9RouteB_colourProfile_anchor_hasSum
    {n : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
    (c : Fin (n+1) → Fin 3) (d : Fin (n+1) → ReferenceSamplingPlane) :
    let J (i : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = c i then 1 else 0) (a i) k true
    HasSum (fun z : Fin 2 → ℤ => ∏ i, J i (referenceLatticePoint z + d i))
      (∫ x : ReferenceSamplingPlane, ∏ i, J i (x + d i)) := by
  classical
  intro J
  let P := ReferenceSamplingPlane
  let V (i : Fin (n+1)) := (J i).compSubConstCLM ℂ (-d i)
  let F (i : Fin (n+1)) : 𝓢(P, ℂ) := 𝓕⁻ (V i)
  let b := R / (2 * Real.pi * ((k : ℕ) : ℝ))
  have hb : ((n+1 : ℕ) : ℝ) * b < 1 := by
    have hπ : 0 < 2 * Real.pi := by positivity
    have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    rw [show b = (R / ((k : ℕ) : ℝ)) / (2 * Real.pi) by
      dsimp [b]
      field_simp]
    rwa [← mul_div_assoc, div_lt_one hπ]
  have hF (i : Fin (n+1)) : Function.support (F i) ⊆ Metric.closedBall 0 b := by
    intro p hp
    have hp' : (𝓕 (⇑(V i) : P → ℂ)) (-p) ≠ 0 := by
      simpa only [Function.mem_support, F, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq_fourier_neg] using hp
    have hNorm := inverseProfile_fourier_band ha k (fun r _ => if r = c i then 1 else 0) i p
      (referenceDensitySchwartzTranslate_fourier_support_subset (J i) (-d i)
        (subset_closure hp'))
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity : 0 < 2 * Real.pi * ((k : ℕ) : ℝ))]
    exact (mul_comm _ _).le.trans hNorm
  have hf (i : Fin (n+1)) (x : P) : 𝓕 (F i) x = J i (x + d i) := by
    change (𝓕 (F i) : 𝓢(P, ℂ)) x = _
    simp [F, V, sub_neg_eq_add]
  have hAmp (x : P) :
      referenceVertexAmplitude (F 0) (List.ofFn (F ∘ Fin.succ)) x =
        ∏ i, J i (x + d i) := by
    simp only [referenceVertexAmplitude, List.map_ofFn, List.prod_ofFn, Function.comp_apply, hf,
      Fin.prod_univ_succ]
  have hsum := packet9RouteB_sourceAnchor_hasSum (F 0) (List.ofFn (F ∘ Fin.succ)) b
    (by simpa only [List.length_ofFn] using hb) (hF 0) (by
      intro g hg
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      exact hF i.succ)
  simpa only [hAmp] using hsum

/-- At each fixed relative placement of the ordered edges, the
discrete anchor sum has the same value as the translation integral of
the colour profiles in the native plane coordinates. -/
theorem packet9RouteB_latticeProfile_anchor_hasSum
    {n : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
    (c : Fin (n+1) → Fin 3) (d : Fin (n+1) → ℤ × ℤ) :
    let J (i : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = c i then 1 else 0) (a i) k true
    let place (x : ℤ × ℤ) :=
      referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x))
    HasSum (fun z : ℤ × ℤ => ∏ i, packet9LatticeProfiles a k i (z + d i, c i))
      (∫ z : ReferenceSamplingPlane, ∏ i, J i (z + place (d i))) := by
  intro J place
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := selectedPatchFourierCoord
      invFun := selectedPatchFourierCoord
      left_inv := fun z => by simp [selectedPatchFourierCoord]
      right_inv := fun z => by simp [selectedPatchFourierCoord] }
  let E := e.trans (finTwoArrowEquiv ℤ).symm
  have h := (E.hasSum_iff).mpr
    (packet9RouteB_colourProfile_anchor_hasSum ha k hSmall c (place ∘ d))
  refine h.congr_fun fun z => ?_
  apply Finset.prod_congr rfl
  intro i _
  rw [← packet9RouteB_colourProfile_sample a k i (c i) (z + d i)]
  change J i (place (z + d i)) = J i (place z + place (d i))
  congr 1
  ext l
  fin_cases l <;> simp [place, referenceLatticePoint, selectedPatchFourierCoord, finTwoArrowEquiv, add_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

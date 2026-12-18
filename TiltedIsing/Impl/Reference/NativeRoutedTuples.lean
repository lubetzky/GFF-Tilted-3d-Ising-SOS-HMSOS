-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRoutedShell
public import TiltedIsing.Impl.Reference.PlaneRoutedSpectrum
public import TiltedIsing.Impl.Reference.PlaneLeafBound
public import TiltedIsing.Impl.Reference.LabelTupleInterchange
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteCarrier
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

/-! # The routed integral of a connected matching with leaves expanded in a label family

Step (b4-leaf, R2), piece 3.  The integrand of `packet7C3NativeWickRoutedIntegral` is written out
(`packet7C3NativeWickRoutedIntegral_eq_of_connected`), the weight of the lines is shown to be
integrable (`integrable_nativeRoutedWeight`), and on its support every vertex word lies in the
adapted region and is exactly conserved (`nativeWordMomenta_region`).  Consequently, if the leaf of
every vertex is, on that region, the sum of a family of continuous terms that is summable in norm
against a bound independent of the momenta, then the routed integral is the sum over the tuples of
the terms of the routed integrals (`packet7C3NativeWickRoutedIntegral_hasSum_tuples`).  The
support hypothesis `hsupp` on the native shell multiplier is the native counterpart of
`criticalComplexReferenceShell_adaptedNorm_lt`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

universe u

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

section Pieces

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r q n : ℕ}
  (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1))) (σ : Equiv.Perm (Fin q))
  (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)

/-- The connected incidence of a matching, rooted at the owner of the first retained occurrence. -/
@[expose] noncomputable def nativeRoutedIncidence : DiracConnectedIncidence (Fin r) q :=
  diracWickConnectedIncidence (A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1))))
    A.blackVertex A.whiteVertex σ hc

/-- The loop momenta of a connected matching. -/
abbrev NativeLoopSpace : Type :=
  {e : Fin q // e ∉ Set.range (nativeRoutedIncidence A σ hc).parentLine} → ReferenceSamplingPlane

variable (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)

/-- The adapted momenta of the lines as functions of the loop momenta. -/
@[expose] noncomputable def nativeLineMomenta (k : NativeLoopSpace A σ hc) : Fin q → ℝ × ℝ :=
  referenceWickAngularMomentum ∘ (nativeRoutedIncidence A σ hc).routeMomenta
    (A.wickCenterCharges σ D.shell.p w α u) k

/-- The momenta of the occurrences, in the three-block order. -/
@[expose] noncomputable def nativeWordMomenta (k : NativeLoopSpace A σ hc) :
    Fin (q + q + (n + 1)) → ℝ × ℝ :=
  Fin.append (Fin.append (nativeLineMomenta D A σ hc w α u k ∘ σ.symm)
    (nativeLineMomenta D A σ hc w α u k)) u

/-- The labels of the occurrences, in the three-block order. -/
@[expose] def nativeWordLabels : Fin (q + q + (n + 1)) → Fin 4 :=
  Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α

/-- The native shell multiplier of a line of flavour `f` at the routed spectrum `p`. -/
@[expose] noncomputable def nativeLineMult (f : Fin 2) (p : ReferenceSamplingPlane) : ℂ :=
  (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
    (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
    ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum p))

/-- The product of the shell multipliers of all lines of a connected matching. -/
@[expose] noncomputable def nativeRoutedWeight (k : NativeLoopSpace A σ hc) : ℂ :=
  ∏ e, nativeLineMult D z j (w e)
    ((nativeRoutedIncidence A σ hc).routeMomenta (A.wickCenterCharges σ D.shell.p w α u) k e)

variable (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
  (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
  (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)

/-- The routed integral of a connected matching, with the integrand written out. -/
theorem packet7C3NativeWickRoutedIntegral_eq_of_connected :
    packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F mask =
      jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
        ∫ k : NativeLoopSpace A σ hc,
          if (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 then
            nativeRoutedWeight D z j A σ hc w α u k *
              ∏ v, if mask v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) then
                F v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
                  (nativeWordMomenta D A σ hc w α u k ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
                else 0
          else 0) := by
  unfold packet7C3NativeWickRoutedIntegral
  simp only [dite_eq_left hc]
  rfl

end Pieces

section LineMult

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)

theorem nativeLineMult_eq (f : Fin 2) :
    nativeLineMult D z j f = fun p =>
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        (planeSpectrumEquiv (packet7C3Parameters D) p) := by
  funext p
  rw [nativeLineMult, planeSpectrumEquiv_apply]

theorem continuous_nativeLineMult (hz : ‖z j‖ < 1) (f : Fin 2) :
    Continuous (nativeLineMult D z j f) := by
  rw [nativeLineMult_eq]
  exact ((packet7C3Parameters D).contDiff_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j hz _).continuous.comp (planeSpectrumEquiv _).continuous

theorem hasCompactSupport_nativeLineMult (f : Fin 2) :
    HasCompactSupport (nativeLineMult D z j f) := by
  rw [nativeLineMult_eq]
  exact ((packet7C3Parameters D).hasCompactSupport_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j (z j) _).comp_homeomorph
    (planeSpectrumEquiv (packet7C3Parameters D)).toHomeomorph

end LineMult

section Interchange

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r q n : ℕ}
  (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1))) (σ : Equiv.Perm (Fin q))
  (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
  (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)

theorem continuous_nativeLineMomenta (e : Fin q) :
    Continuous (fun k : NativeLoopSpace A σ hc => nativeLineMomenta D A σ hc w α u k e) := by
  unfold nativeLineMomenta
  have h1 : Continuous (referenceWickAngularMomentum) := by
    unfold referenceWickAngularMomentum
    exact referencePairCoordinates.continuous.comp (by fun_prop)
  exact h1.comp (continuous_routeMomenta _ _ e)

theorem continuous_nativeWordMomenta_apply (i : Fin (q + q + (n + 1))) :
    Continuous (fun k : NativeLoopSpace A σ hc => nativeWordMomenta D A σ hc w α u k i) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun e => ?_) (fun e => ?_) i
    · simp only [nativeWordMomenta, Fin.append_left, Function.comp_apply]
      exact continuous_nativeLineMomenta D A σ hc w α u _
    · simp only [nativeWordMomenta, Fin.append_left, Fin.append_right]
      exact continuous_nativeLineMomenta D A σ hc w α u _
  · simp only [nativeWordMomenta, Fin.append_right]
    exact continuous_const

theorem integrable_nativeRoutedWeight (hz : ‖z j‖ < 1) :
    Integrable (nativeRoutedWeight D z j A σ hc w α u) := by
  have h := integrable_routed_prod (nativeRoutedIncidence A σ hc)
    (A.wickCenterCharges σ D.shell.p w α u) (fun e => nativeLineMult D z j (w e))
    (fun e => continuous_nativeLineMult D z j hz (w e))
    (fun e => (continuous_nativeLineMult D z j hz (w e)).bounded_above_of_compact_support
      (hasCompactSupport_nativeLineMult D z j (w e)))
    (fun e => (continuous_nativeLineMult D z j hz (w e)).integrable_of_hasCompactSupport
      (hasCompactSupport_nativeLineMult D z j (w e)))
  exact h

/-- On the support of the routed weight, every vertex word lies in the adapted region and has
exactly conserved momentum. -/
theorem nativeWordMomenta_region
    (hzero : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0)
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hsupp : ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (k : NativeLoopSpace A σ hc) (hk : nativeRoutedWeight D z j A σ hc w α u k ≠ 0) (v : Fin r) :
    (∀ i, momentumNorm (D.A ((nativeWordMomenta D A σ hc w α u k ∘
        fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) i)) < 2 * infraredScale D.shell j) ∧
    (∑ i, infraredPhysicalMomenta D.shell.p
      (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
      (nativeWordMomenta D A σ hc w α u k ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) i) = 0 := by
  have hline : ∀ e, momentumNorm (D.A (nativeLineMomenta D A σ hc w α u k e)) <
      2 * infraredScale D.shell j := by
    intro e
    have h : nativeLineMult D z j (w e) ((nativeRoutedIncidence A σ hc).routeMomenta
        (A.wickCenterCharges σ D.shell.p w α u) k e) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hk) e (Finset.mem_univ e)
    exact hsupp (w e) _ h
  have hword : ∀ l, momentumNorm (D.A (nativeWordMomenta D A σ hc w α u k l)) <
      2 * infraredScale D.shell j := by
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun e => ?_) (fun e => ?_) l
      · simpa only [nativeWordMomenta, Fin.append_left, Function.comp_apply] using hline (σ.symm e)
      · simpa only [nativeWordMomenta, Fin.append_left, Fin.append_right] using hline e
    · simpa only [nativeWordMomenta, Fin.append_right] using hu l
  refine ⟨fun i => hword _, ?_⟩
  have hcar := A.wickWord_carrier_of_routeMomenta (A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1))))
    σ hc D.shell.p w α u d hd hzero
    (fun l => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hu l)).le)
    k (fun e => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hline e)).le)
  exact (hcar v).2

/-- Expansion of the leaves of a routed integral in a countable family of terms: if, on the
adapted region and at conserved momenta, the leaf of every vertex is the sum of a family of terms
that is summable in norm against a bound independent of the momenta, then the routed integral is
the sum over the tuples of the terms of the routed integrals with those terms as leaves. -/
theorem packet7C3NativeWickRoutedIntegral_hasSum_tuples (hz : ‖z j‖ < 1)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {ι : Fin r → Type u} [∀ v, Countable (ι v)]
    (a : ∀ v : Fin r, ι v → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (hcont : ∀ v ℓ β, Continuous (a v ℓ β))
    (hExp : ∀ v β p, mask v β →
      (∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) →
      (∑ i, infraredPhysicalMomenta D.shell.p β p i) = 0 →
      HasSum (fun ℓ => a v ℓ β p) (F v β p))
    (b : ∀ v : Fin r, ι v → ℝ) (hb0 : ∀ v ℓ, 0 ≤ b v ℓ) (hb : ∀ v, Summable (b v))
    (hbd : ∀ v ℓ β p, mask v β →
      (∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) → ‖a v ℓ β p‖ ≤ b v ℓ)
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hsupp : ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j) :
    HasSum (fun ℓ : (∀ v, ι v) =>
        packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd (fun v => a v (ℓ v)) mask)
      (packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F mask) := by
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  swap
  · simp only [packet7C3NativeWickRoutedIntegral, dite_eq_right hc]
    exact hasSum_zero
  simp only [packet7C3NativeWickRoutedIntegral_eq_of_connected D z j A σ hc w α u d hd _ mask]
  refine HasSum.mul_left _ (HasSum.mul_left _ ?_)
  by_cases hzero : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0
  swap
  · simp only [hzero, ite_false, integral_zero]
    exact hasSum_zero
  simp only [hzero, ite_true]
  let sl (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
  let φ : ∀ v : Fin r, ι v → NativeLoopSpace A σ hc → ℂ := fun v ℓ k =>
    if mask v (nativeWordLabels σ w α ∘ sl v) then
      a v ℓ (nativeWordLabels σ w α ∘ sl v) (nativeWordMomenta D A σ hc w α u k ∘ sl v) else 0
  let Φ : Fin r → NativeLoopSpace A σ hc → ℂ := fun v k =>
    if mask v (nativeWordLabels σ w α ∘ sl v) then
      F v (nativeWordLabels σ w α ∘ sl v) (nativeWordMomenta D A σ hc w α u k ∘ sl v) else 0
  have hmeas : ∀ v ℓ, AEStronglyMeasurable (φ v ℓ) volume := by
    intro v ℓ
    by_cases hm : mask v (nativeWordLabels σ w α ∘ sl v)
    · have : Continuous (φ v ℓ) := by
        simp only [φ, hm, ite_true]
        refine (hcont v ℓ _).comp (continuous_pi fun i => ?_)
        exact continuous_nativeWordMomenta_apply D A σ hc w α u _
      exact this.aestronglyMeasurable
    · simp only [φ, hm, ite_false]
      exact aestronglyMeasurable_const
  have hbd' : ∀ k, nativeRoutedWeight D z j A σ hc w α u k ≠ 0 → ∀ v ℓ, ‖φ v ℓ k‖ ≤ b v ℓ := by
    intro k hk v ℓ
    by_cases hm : mask v (nativeWordLabels σ w α ∘ sl v)
    · simp only [φ, hm, ite_true]
      exact hbd v ℓ _ _ hm
        (nativeWordMomenta_region D z j A σ hc w α u hzero hu hsupp d hd k hk v).1
    · simp only [φ, hm, ite_false, norm_zero]
      exact hb0 v ℓ
  have hsum' : ∀ k, nativeRoutedWeight D z j A σ hc w α u k ≠ 0 →
      ∀ v, HasSum (fun ℓ => φ v ℓ k) (Φ v k) := by
    intro k hk v
    by_cases hm : mask v (nativeWordLabels σ w α ∘ sl v)
    · simp only [φ, Φ, hm, ite_true]
      have hreg := nativeWordMomenta_region D z j A σ hc w α u hzero hu hsupp d hd k hk v
      exact hExp v _ _ hm hreg.1 hreg.2
    · simp only [φ, Φ, hm, ite_false]
      exact hasSum_zero
  have h := hasSum_integral_mul_prod_of_summable_bound (μ := volume)
    (nativeRoutedWeight D z j A σ hc w α u) (integrable_nativeRoutedWeight D z j A σ hc w α u hz)
    φ Φ b hb hmeas hbd' hsum'
  exact h

end Interchange

section Perm

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r q n : ℕ}
  (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1))) (σ : Equiv.Perm (Fin q))
  (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)

/-- A finite sum of leaves at each vertex expands the routed integral multilinearly: the routed
integral is the sum, over the tuples of summands, of the routed integrals of the summands. -/
theorem packet7C3NativeWickRoutedIntegral_perm_expand (hz : ‖z j‖ < 1)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (G : ∀ v : Fin r, Equiv.Perm (Fin (d v + 2)) → (Fin (d v + 2) → Fin 4) →
      (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (hGcont : ∀ v π β, Continuous (G v π β)) (B : Fin r → ℝ)
    (hGbd : ∀ v π β p, mask v β →
      (∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) → ‖G v π β p‖ ≤ B v)
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hsupp : ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j) :
    packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β p => ∑ π, G v π β p) mask =
      ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))),
        packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd (fun v => G v (π v)) mask := by
  have h := packet7C3NativeWickRoutedIntegral_hasSum_tuples D z j A σ w α u hz d hd mask
    (ι := fun v => Equiv.Perm (Fin (d v + 2))) G (fun v β p => ∑ π, G v π β p) hGcont
    (fun v β p _ _ _ => hasSum_fintype _) (fun v _ => |B v|) (fun v _ => abs_nonneg _)
    (fun v => (hasSum_fintype _).summable)
    (fun v π β p hm hn => (hGbd v π β p hm hn).trans (le_abs_self _)) hu hsupp
  exact ((hasSum_fintype _).unique h).symm

end Perm

end TiltedIsing.Impl.Reference.Packet7R1

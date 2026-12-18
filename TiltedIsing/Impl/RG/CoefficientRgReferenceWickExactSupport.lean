-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOccurrenceCharge
public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Exact momentum support of the incoming reference symbols -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The symbol vanishes on the part of its physical carrier with
nonzero reciprocal total momentum. This condition can be used on
inherited reference words with more than four legs. -/
@[expose] def JetKernel.ExactMomentumSupport
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (R : ℝ) : Prop :=
  ∀ n (α : Fin (n + 1) → Fin 4) q, JetPhysicalCarrier p R α q →
    K.symbol n α q ≠ 0 → ∑ i, infraredPhysicalMomenta p α q i = 0

/-- Exact momentum support is a property of the physical symbol class. -/
theorem JetKernel.SymbolEquivalent.exactMomentumSupport_iff
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {R : ℝ} (h : K.SymbolEquivalent R L) :
    K.ExactMomentumSupport R ↔ L.ExactMomentumSupport R := by
  constructor
  · intro hK n α q hc hL
    exact hK n α q hc (by rwa [h n α q hc])
  · intro hL n α q hc hK
    exact hL n α q hc (by rwa [← h n α q hc])

/-- Local quartic and Taylor kernels start the exact-momentum support
condition on the actual ball. This uses the at-most-four-leg
bound on each nonzero coefficient, including the quadratic jets
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.localize_exactMomentumSupport [JetSamplingKernel]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (s : ℝ) (l : JetLocalCoefficients) :
    (JetKernel.localize D.shell.p s l).ExactMomentumSupport (jetEnlargedSamplingRadius D k) := by
  intro n α q hcarrier hs
  by_contra hne
  apply hs
  have hz (m : Fin (n + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
      (JetKernel.localize D.shell.p s l).value (n + 1) (fun i => (α i, m i)) x.val = 0 := by
    by_contra h
    exact hne (JetKernel.localize_physicalMomentum_eq_zero_of_carrier D k s l (n + 1) _ x.val q h hcarrier)
  simp [JetKernel.symbol, hz]

/-- A reciprocal branch with a nonzero product of exact-momentum
incoming symbols is the ordinary route. This lifts the original
local-word criterion to higher-degree inherited words using the
physical symbol support of each incoming interaction. Exact conservation
at the root also forces the retained total charge to be zero. -/
theorem GaussianOccurrenceFamily.imageRoute_eq_of_nonzero_exactSymbols
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (a : Fin r → ReferenceSamplingPlane)
    (K : Fin r → JetKernel p) (hword : ∀ v, 1 ≤ (A.words v).length)
    {R : ℝ} (hK : ∀ v, (K v).ExactMomentumSupport R) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    ∀ (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
      (s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift),
      let t := referenceWickAngularMomentum ∘ G.imageRoute a k s
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∀ v, referenceWickAngularMomentum (a v) =
        jetWordMomentum p (fun j => (b ((A.words v).get j), JetMultiIndex.zero)) +
          ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0) →
      InfraredReciprocalMomentum (referenceWickAngularMomentum (∑ v, a v)) →
      (∀ e, momentumNorm (t e) ≤ R) → (∀ i, momentumNorm (u i) ≤ R) →
      (∀ v (d : ℕ) (h : (A.words v).length = d + 1),
        (K v).symbol d (b ∘ (A.words v).get ∘ Fin.cast h.symm)
          (ℓ ∘ (A.words v).get ∘ Fin.cast h.symm) ≠ 0) →
      (∑ v, a v = 0) ∧ G.imageRoute a k s = G.routeMomenta a k := by
  intro G b k s t ℓ hcharge ha ht hu hprod
  have hcarrier := A.wickWord_carrier_of_imageRoute root σ hc p w α u a k s hcharge ha ht hu
  have htotal (v : Fin r) :
      referenceWickAngularMomentum (a v) + G.momentumDivergence t v = 0 := by
    have h := A.wickWord_physicalMomentum_eq_charge_add_divergence root σ hc p w α u t v
    change (∑ j, infraredPhysicalMomenta p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) j) =
      ((jetWordMomentum p (fun j => (b ((A.words v).get j), JetMultiIndex.zero)) +
        ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0) +
        G.momentumDivergence t v) at h
    change referenceWickAngularMomentum (a v) + G.momentumDivergence t v = 0
    rw [hcharge v, ← h]
    let d := (A.words v).length - 1
    have hd : (A.words v).length = d + 1 := by
      dsimp [d]
      have := hword v
      omega
    let π : Fin (d + 1) ≃ Fin (A.words v).length := finCongr hd.symm
    have hc' : JetPhysicalCarrier p R (b ∘ (A.words v).get ∘ π) (ℓ ∘ (A.words v).get ∘ π) := by
      refine ⟨fun j => (hcarrier v).1 (π j), ?_⟩
      change InfraredReciprocalMomentum
        (∑ j, infraredPhysicalMomenta p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) (π j))
      rw [π.sum_comp]
      exact (hcarrier v).2
    have hzero := hK v d _ _ hc' (hprod v d hd)
    exact (π.sum_comp (infraredPhysicalMomenta p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get))).symm.trans hzero

  exact ⟨G.totalCharge_eq_zero_of_exactAngularConservation a t htotal,
    G.imageRoute_eq_of_exactAngularConservation a k s (fun v _ => htotal v)⟩

end TiltedIsing.Impl.RG

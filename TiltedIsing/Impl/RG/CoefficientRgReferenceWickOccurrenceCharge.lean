-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSymbols
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Physical carrier of complete words in a signed Wick matching -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Sum a complete child word by its occurrence fiber. -/
theorem GaussianOccurrenceFamily.sum_word_eq_ownerFiber
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    {X : Type*} [AddCommMonoid X] (f : Fin N → X) (v : Fin r) :
    (∑ j, f ((A.words v).get j)) = ∑ i, if A.owner i = v then f i else 0 := by
  let F (i : Fin N) := if A.owner i = v then f i else 0
  change _ = ∑ i, F i
  rw [← A.wordSlotsEquiv.sum_comp F, Fintype.sum_sigma]
  simp only [F, GaussianOccurrenceFamily.wordSlotsEquiv,
    Equiv.ofBijective_apply, A.support _ _ (List.get_mem _ _), Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single v]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The signed physical momentum sum of a child's complete incoming
word is its Fermi charge and retained quasi-particle charge plus the
black-to-white divergence of routed line momenta. The black index is
permuted by the actual Wick matching; the white index labels the line
(§5.4.1 [`sec:infrared-scales`]). -/
theorem GaussianOccurrenceFamily.wickWord_physicalMomentum_eq_charge_add_divergence
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (k : Fin q → ℝ × ℝ) (v : Fin r) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let ℓ := Fin.append (Fin.append (k ∘ σ.symm) k) u
    let c := b ∘ (A.words v).get
    let y := ℓ ∘ (A.words v).get
    (∑ j, infraredPhysicalMomenta p c y j) =
      (jetWordMomentum p (fun j => (c j, JetMultiIndex.zero)) +
        ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0) +
      G.momentumDivergence k v := by
  intro G b ℓ c y
  rw [jetPhysicalMomentum_sum, jetQuasiMomentum]
  change (jetWordMomentum p (fun j => (c j, JetMultiIndex.zero)) +
    ∑ j, jetLabelSign (b ((A.words v).get j)) • ℓ ((A.words v).get j)) = _
  rw [A.sum_word_eq_ownerFiber (fun j => jetLabelSign (b j) • ℓ j) v]
  have hb (e : Fin 2) : jetLabelSign (jetBlackLabel e) = 1 := by fin_cases e <;> rfl
  have hw (e : Fin 2) : jetLabelSign (jetWhiteLabel e) = -1 := by fin_cases e <;> rfl
  simp only [Fin.sum_univ_add, b, ℓ, Fin.append_left, Fin.append_right, hb, hw,
    Function.comp_apply, one_smul, neg_one_smul]
  rw [← Equiv.sum_comp σ (fun i => if A.owner (Fin.castAdd n (Fin.castAdd q i)) = v then k (σ.symm i) else 0)]
  simp only [Equiv.symm_apply_apply, G, DiracConnectedIncidence.momentumDivergence,
    diracWickConnectedIncidence, GaussianOccurrenceFamily.blackVertex,
    GaussianOccurrenceFamily.whiteVertex, Function.comp_apply, Finset.sum_sub_distrib]
  have h (e : Fin q) :
      (if A.owner (Fin.castAdd n (Fin.natAdd q e)) = v then -k e else 0) =
        -(if A.owner (Fin.castAdd n (Fin.natAdd q e)) = v then k e else 0) := by
    split <;> simp
  simp only [h, Finset.sum_neg_distrib]
  abel

/-- Every child word on a supported reciprocal branch lies on its
physical symbol carrier. The charge records the Fermi and retained
momenta at the same vertex. The root uses the total reciprocal charge
and no upper bound on the child degree is required. -/
theorem GaussianOccurrenceFamily.wickWord_carrier_of_imageRoute
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (a : Fin r → ReferenceSamplingPlane) {R : ℝ} :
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
      ∀ v, JetPhysicalCarrier p R (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) := by
  intro G b k s t ℓ hcharge ha ht hu v
  constructor
  · intro j
    change momentumNorm (ℓ ((A.words v).get j)) ≤ R
    have hℓ (i : Fin (q + q + n)) : momentumNorm (ℓ i) ≤ R := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [ℓ, Fin.append_left]
        refine Fin.addCases (fun e => ?_) (fun e => ?_) i
        · simpa only [Fin.append_left, Function.comp_apply] using ht (σ.symm e)
        · simpa only [Fin.append_right] using ht e
      · simpa only [ℓ, Fin.append_right] using hu i
    exact hℓ _
  · rw [A.wickWord_physicalMomentum_eq_charge_add_divergence root σ hc p w α u t v]
    change InfraredReciprocalMomentum
      ((jetWordMomentum p (fun j => (b ((A.words v).get j), JetMultiIndex.zero)) +
        ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0) +
        G.momentumDivergence t v)
    rw [← hcharge v]
    exact G.imageRoute_reciprocal_of_totalReciprocal a k s v (Or.inr ha)

end TiltedIsing.Impl.RG

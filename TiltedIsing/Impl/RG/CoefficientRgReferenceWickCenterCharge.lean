-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickImageSum
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import Mathlib.Tactic

/-! # Center charges determined by the retained physical word -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Convert a physical angular charge to the cycles-per-unit convention
of the routed Fourier integral. -/
@[expose] noncomputable def referenceWickCenterMomentum (q : ℝ × ℝ) : ReferenceSamplingPlane :=
  (-(2 * Real.pi)⁻¹) • referencePairCoordinates.symm q

/-- Center-charge conversion uses the same sign as the actual shell
spectrum, so their sum with the internal divergence is physical. -/
@[simp] theorem referenceWickAngularMomentum_center (q : ℝ × ℝ) :
    referenceWickAngularMomentum (referenceWickCenterMomentum q) = q := by
  rw [referenceWickAngularMomentum, referenceWickCenterMomentum, neg_smul, neg_neg,
    smul_smul, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul,
    referencePairCoordinates.apply_symm_apply]

/-- The charge used to sum a vertex center contains the Fermi momenta
of all original occurrences at that vertex and the quasi-particle
momenta of the retained occurrences at that vertex. -/
@[expose] noncomputable def GaussianOccurrenceFamily.wickCenterCharges
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (p : Fin 2 → ℝ × ℝ)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (v : Fin r) :
    ReferenceSamplingPlane :=
  let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
    (fun e => jetWhiteLabel (w e))) α
  referenceWickCenterMomentum
    (jetWordMomentum p (fun j => (b ((A.words v).get j), JetMultiIndex.zero)) +
      ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0)

/-- The total center charge is precisely the physical momentum of the
retained word. A black and a white leg on a Wick line have the same
flavor and opposite charges, even if their vertices or slots differ.
Thus the retained physical carrier supplies the root's reciprocal
condition in the routed integral (§5.4.1 [`sec:infrared-scales`]). -/
theorem GaussianOccurrenceFamily.wickCenterCharges_total
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2)
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) :
    referenceWickAngularMomentum (∑ v, A.wickCenterCharges σ p w α u v) =
      ∑ i, infraredPhysicalMomenta p α u i := by
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
  let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
    (fun e => jetWhiteLabel (w e))) α
  let k : Fin q → ℝ × ℝ := 0
  let ℓ := Fin.append (Fin.append (k ∘ σ.symm) k) u
  let a (v : Fin r) := A.wickCenterCharges σ p w α u v
  let F := referenceWickAngularMomentumHom
  have hv (v : Fin r) :
      (∑ j, infraredPhysicalMomenta p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) j) = F (a v) := by
    have h := A.wickWord_physicalMomentum_eq_charge_add_divergence root σ hc p w α u k v
    have hzero : G.momentumDivergence k v = 0 := by
      simp [DiracConnectedIncidence.momentumDivergence, k]
    change _ = _ + G.momentumDivergence k v at h
    rw [hzero, add_zero] at h
    change _ = referenceWickAngularMomentum (a v)
    simpa only [a, b, ℓ, wickCenterCharges, referenceWickAngularMomentum_center,
      Function.comp_apply] using h
  change F (∑ v, a v) = _
  rw [map_sum]
  suffices (∑ i, infraredPhysicalMomenta p b ℓ i) = ∑ i, infraredPhysicalMomenta p α u i by
    rw [← A.sum_vertexPhysicalMomenta p b ℓ] at this
    simpa only [hv] using this
  simp only [Fin.sum_univ_add, infraredPhysicalMomenta, b, ℓ, Fin.append_left, Fin.append_right,
    Function.comp_apply, k, Pi.zero_apply, add_zero]
  rw [← Equiv.sum_comp σ (fun e => infraredSignedMomentum (jetBlackLabel (w (σ.symm e)))
    (p (infraredLabelFlavor (jetBlackLabel (w (σ.symm e))))))]
  simp only [Equiv.symm_apply_apply, ← Finset.sum_add_distrib]
  have hpair (e : Fin q) :
      infraredSignedMomentum (jetBlackLabel (w e)) (p (infraredLabelFlavor (jetBlackLabel (w e)))) +
      infraredSignedMomentum (jetWhiteLabel (w e)) (p (infraredLabelFlavor (jetWhiteLabel (w e)))) = 0 := by
    generalize w e = t
    fin_cases t <;> exact add_neg_cancel _
  simp only [hpair, Finset.sum_const_zero, zero_add]

end TiltedIsing.Impl.RG

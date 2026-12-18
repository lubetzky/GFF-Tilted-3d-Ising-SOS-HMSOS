-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationCovarianceReality
public import TiltedIsing.Impl.RG.MovingFirstIntegrationCumulantReality
public import TiltedIsing.Impl.RG.MovingFirstIntegrationQuartic
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPairedJets
public import TiltedIsing.Impl.RG.MovingFirstIntegrationFermiPoints
import TiltedIsing.Impl.RG.RenormalizedTreePhysicalRemainders
import Mathlib.Tactic

/-! # Physical reality of the moving jets

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. Conjugation of the quartic phase interchanges the two
flavor pairs. Reordering and reanchoring by this even permutation
leaves the localized quartic coefficient unchanged.
-/

public section
open Classical
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG
open Lozenge Dimers
variable [LinearOrder FieldOccurrence]

private theorem quarticReal_of_positionMap
    (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (f : (ℤ × ℤ) → ℤ × ℤ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => f (x i))))
    (hK : ∀ S, conj (K S) = K S)
    (hp : W.fermiPoint 1 = -W.fermiPoint 0) :
    conj (rgOrderedKernelQuarticLocalValue W.localResonantKernel) =
      rgOrderedKernelQuarticLocalValue W.localResonantKernel := by
  let α := rgLocalQuarticLabels
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let q := fun i => infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i)))
  have hsum : (∑ i, q i) = 0 := by
    simp [q, α, Fin.sum_univ_succ, rgLocalQuarticLabels, infraredSignedMomentum, infraredLabelFlavor]
  have hr : InfraredReciprocalMomentum (∑ i, q i) := by
    rw [hsum]
    exact ⟨0, 0, by simp; rfl⟩
  have hq : q ∘ σ = fun i => -q i := by
    funext i
    fin_cases i <;> simp [q, α, σ, Equiv.swap_apply_def, rgLocalQuarticLabels,
      infraredSignedMomentum, infraredLabelFlavor, hp]
  have ha (x : Fin 4 → ℤ × ℤ) :
      W.lattice.coefficient 4 (α ∘ σ) x = W.lattice.coefficient 4 α x := by
    rw [hW, hW]
    congr 1
    funext i
    fin_cases i <;> simp [α, σ, Equiv.swap_apply_def, rgLocalQuarticLabels,
      initialEndpoint_originalTuple, initialEndpoint_originalColor]
  have hs : Equiv.Perm.sign σ = 1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
  have he := infraredPhysicalFourier_permute W.lattice 3 σ α q hr
  rw [hq, hs] at he
  norm_num at he
  have he' : rgOrderedKernelFourier W.lattice 3 (α ∘ σ) (fun i => -q i) =
      rgOrderedKernelFourier W.lattice 3 α (fun i => -q i) := by
    simp only [rgOrderedKernelFourier, ha]
  rw [he'] at he
  have ht : rgOrderedKernelQuarticLocalValue W.localResonantKernel =
      rgOrderedKernelFourier W.lattice 3 α q := by
    rw [movingFirstStep_quarticLocalValue_eq]
    rfl
  rw [ht, ← he]
  conv_lhs => rw [he]
  unfold rgOrderedKernelFourier
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro x
  have hcoeff : conj (W.lattice.coefficient 4 α x.val) = W.lattice.coefficient 4 α x.val := by
    rw [hW]
    let v := initialEndpoint_originalTuple α (fun i => f (x.val i))
    by_cases hv : Function.Injective v
    · obtain ⟨τ, hτ⟩ := initialEndpoint_orderingSign_isSign v hv
      change conj (initialEndpoint_orderedSupport K v) = initialEndpoint_orderedSupport K v
      unfold initialEndpoint_orderedSupport
      rw [map_mul, hK, hτ, map_intCast]
    · rw [initialEndpoint_orderedSupport_repeated K v hv, map_zero]
  rw [map_mul, hcoeff]
  congr 1
  unfold rgOrderedKernelFourierPhase
  rw [← Complex.exp_conj]
  have hphase : (∑ i, sourceMomentumDot (-q i) (((x.val i).1 : ℝ), ((x.val i).2 : ℝ))) =
      -(∑ i, sourceMomentumDot (q i) (((x.val i).1 : ℝ), ((x.val i).2 : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sourceMomentumDot, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hphase]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

/-- With real original signed coefficients the paired local quartic is
real, including the change of anchor under exchange of the two flavors. -/
theorem movingFirstStep_quarticReal_of_lattice
    (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α x))
    (hK : ∀ S, conj (K S) = K S)
    (hp : W.fermiPoint 1 = -W.fermiPoint 0) :
    conj (rgOrderedKernelQuarticLocalValue W.localResonantKernel) =
      rgOrderedKernelQuarticLocalValue W.localResonantKernel :=
  quarticReal_of_positionMap W K id hW hK hp

/-- The reflected physical lift retains the reality of the paired local quartic. -/
theorem movingFirstStep_quarticReal_of_reflectedLattice
    (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (hK : ∀ S, conj (K S) = K S)
    (hp : W.fermiPoint 1 = -W.fermiPoint 0) :
    conj (rgOrderedKernelQuarticLocalValue W.localResonantKernel) =
      rgOrderedKernelQuarticLocalValue W.localResonantKernel :=
  quarticReal_of_positionMap W K Neg.neg hW hK hp

/-- The quadratic symbol is the paired Fourier coefficient of the
reflected physical lattice interaction in the white-phase convention. -/
theorem movingFirstStepPhysicalPairSymbol_eq_lattice
    (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (ω : Fin 2) (p : ℝ × ℝ) :
    rgOrderedKernelFourier W.lattice 1 (rgLocalQuadraticLabels ω)
      (fun i => if i = 0 then p else -p) = movingFirstStepPhysicalPairSymbol K p := by
  let e : (ℤ × ℤ) ≃ RGAnchoredPositionTuple 1 :=
    ⟨fun x => ⟨![(0, 0), -x], rfl⟩, fun x => -x.val 1, neg_neg, by
      intro x
      apply Subtype.ext
      funext j
      fin_cases j
      · exact x.property.symm
      · exact neg_neg (x.val 1)⟩
  unfold rgOrderedKernelFourier movingFirstStepPhysicalPairSymbol pairedKernelFourierSymbol
  rw [← e.tsum_eq]
  apply tsum_congr
  intro x
  rw [hW]
  have hc : initialEndpoint_originalTuple (rgLocalQuadraticLabels ω)
      (fun i => -(e x).val i) = movingFirstStepPair x := by
    change initialEndpoint_originalTuple (rgLocalQuadraticLabels ω)
      (fun i => -(![(0, 0), -x] : Fin 2 → ℤ × ℤ) i) = movingFirstStepPair x
    have hx : (fun i => -(![(0, 0), -x] : Fin 2 → ℤ × ℤ) i) = ![(0, 0), x] := by
      funext i
      fin_cases i
      · rfl
      · exact neg_neg x
    rw [hx]
    funext i
    fin_cases i <;> fin_cases ω <;> rfl
  rw [hc]
  change _ * rgOrderedKernelFourierPhase (fun i => if i = 0 then p else -p)
    (⟨![(0, 0), -x], rfl⟩ : RGAnchoredPositionTuple 1) = _
  simp [movingFirstStepPairKernel, rgOrderedKernelFourierPhase, Fin.sum_univ_succ,
    sourceMomentumDot, momentumPairing]

end TiltedIsing.Impl.RG

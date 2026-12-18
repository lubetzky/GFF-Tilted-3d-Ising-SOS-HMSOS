-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBareSeedViaUV
public import TiltedIsing.Impl.Reference.W4B1OrdinarySector
public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter
public import TiltedIsing.Impl.Reference.W4MarkedSeedExactSupport
import TiltedIsing.Impl.Reference.W4MarkedReadSymbol
import TiltedIsing.Impl.Reference.W4MarkedLabelSum

/-! # The signed bare part of the selected marked Fourier symbol -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow

private theorem barePair_signed_sum (χ : Bool) (β : Fin 2 → Bool × Bool) (s : ℂ) :
    let K := nativePositionLocalPairColors χ
    let J := ![(χ, false), (χ, true)]
    (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * (if β ∘ π = K then s else 0)) =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        (s * (if β ∘ π = K then 1/2 else if β ∘ π = J then -(1/2) else 0)) := by
  classical
  intro K J
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hJ : K ∘ τ = J := by
    funext i
    fin_cases i <;> simp [K, J, τ, nativePositionLocalPairColors]
  have hK : J ∘ τ = K := by
    funext i
    fin_cases i <;> simp [K, J, τ, nativePositionLocalPairColors]
  have hrev : β ∘ τ = K ↔ β = J := by
    constructor
    · intro h
      have h' := congrArg (fun b => b ∘ τ) h
      rwa [hJ, Function.comp_assoc, show τ ∘ τ = id by
        funext i
        exact Equiv.swap_apply_self _ _ _] at h'
    · rintro rfl
      exact hK
  have hrev' : β ∘ τ = J ↔ β = K := by
    constructor
    · intro h
      have h' := congrArg (fun b => b ∘ τ) h
      rwa [hK, Function.comp_assoc, show τ ∘ τ = id by
        funext i
        exact Equiv.swap_apply_self _ _ _] at h'
    · rintro rfl
      exact hJ
  have hne : (Equiv.refl (Fin 2)) ∉ ({τ} : Finset _) := by
    simp only [Finset.mem_singleton]
    intro h
    have he := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    simp [τ] at he
  have hsign : (τ.sign : ℂ) = -1 := by
    rw [show τ = Equiv.swap 0 1 from rfl, Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hPerms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {Equiv.refl _, τ} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem hne, Finset.card_singleton, Fintype.card_perm,
      Fintype.card_fin, Nat.factorial_two]
  rw [hPerms]
  simp only [Finset.sum_insert hne, Finset.sum_singleton, Equiv.Perm.sign_refl,
    hsign, Equiv.coe_refl, Function.comp_id, hrev, hrev']
  have hKJ : K ≠ J := by
    intro h
    have he := congrFun h 0
    simp [K, J, nativePositionLocalPairColors] at he
  by_cases hb : β = K
  · simp [hb, hKJ]
    ring
  · by_cases hb' : β = J
    · simp [hb', hKJ.symm]
      ring
    · simp [hb, hb']

/-- The symmetrized bare atom and the ordered native contact have the same
signed Fourier symbol. The two opposite half coefficients both contribute
when the retained permutation is summed. -/
theorem routeB_bareSeedFourier_eq_markedBare_of_viaUV
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (w : ℤˣ)
    (n : ℕ) (a : Fin (n+1) → Fin 4) (q : Fin (n+1) → ℝ × ℝ)
    (hdegree : 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels a)
    (hcharge : jetWordMomentum D.shell.p (fun i => (a i, JetMultiIndex.zero)) = 0)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0) (hzero : jetQuasiMomentum a q = 0) :
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let width := packet7InitialRadius D / 2
    (∀ β E, MeasurableSet E → ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M 0 χ β (.inl ⟨0, by omega⟩) E) (V (n+1) 1 hdegree.1 χ β 0 E)) →
    (markedUVRead D (markedUVBare D w)).symbol n a q =
      (packet7C3SeedPhysicalFactor D (n+1) : ℂ) *
        ∑ π : Equiv.Perm (Fin (n+1)), (π.sign : ℂ) * (markedUVSeedSourceFactor D *
          ∫ᵛ x, planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict (n+1) 1 x)
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              V (n+1) 1 hdegree.1 χ
                (packet7C3SeedLabelEquiv D (n+1) (fun i => referenceTorus_jetToLabel (a (π i)))) 0]) := by
  classical
  intro χ width hVia
  rw [markedUVRead_symbol_eq_planeFourier D _ n a q
    (fun β => (markedUVBare_pinned D w _ β).1)
    (fun β => (markedUVBare_pinned D w _ β).2) hdegree hcharge hq hzero]
  congr 1
  have hLabel (π : Equiv.Perm (Fin (n+1))) : packet7C3SeedLabelEquiv D (n+1)
      (fun i => referenceTorus_jetToLabel (a (π i))) = (fun i => planeColourOfLabel D (a (π i))) :=
    seedLabelEquiv_jetToLabel_eq_planeColour D (a ∘ π)
  simp_rw [hLabel]
  by_cases hn : n = 1
  · subst n
    let β := fun i => planeColourOfLabel D (a i)
    have hV (b : Fin 2 → Bool × Bool) :=
      routeB_fieldPinnedBareOrder_eq_dirac_of_viaUV D V χ b (hVia b)
    have hPhase (π : Equiv.Perm (Fin 2)) :
        planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict 2 1 0) = 1 := by
      simp [planeOrdinaryPhase, fermionRestrict, o4WardSamplingPhase, momentumPairing]
    have hbare (π : Equiv.Perm (Fin 2)) :
        (∫ᵛ x, planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict 2 1 x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; markedUVBare D w 2 (β ∘ π)]) =
        if β ∘ π = nativePositionLocalPairColors (χ 0) then markedUVSeedSourceFactor D else 0 := by
      rw [markedUVBare_two]
      split <;> simp [hPhase]
    change (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
      (∫ᵛ x, planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict 2 1 x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; markedUVBare D w 2 (β ∘ π)])) =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * (markedUVSeedSourceFactor D *
        ∫ᵛ x, planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict 2 1 x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; V 2 1 _ χ (β ∘ π) 0])
    simp_rw [hbare, hV, VectorMeasure.integral_dirac, hPhase]
    simp only [ContinuousLinearMap.mul_apply', one_mul]
    convert barePair_signed_sum (χ 0) β (markedUVSeedSourceFactor D) using 1
    exact Finset.sum_congr rfl fun _ _ => by simp [nativePositionLocalPairColors]
  · have hgt : 2 < n+1 := by omega
    have hV (b : Fin (n+1) → Bool × Bool) :=
      routeB_fieldPinnedBareOrder_eq_zero_of_viaUV D V hgt χ b (hVia b)
    have hbare (b : Fin (n+1) → Bool × Bool) : markedUVBare D w (n+1) b = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
      rfl
    simp [hV, hbare]

end TiltedIsing.Impl.RG.Packet3

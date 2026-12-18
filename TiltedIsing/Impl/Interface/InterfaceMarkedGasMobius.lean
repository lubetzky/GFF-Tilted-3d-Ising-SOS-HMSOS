-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasChange

/-! # The localized Mobius budget of the interaction marks

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]: for a fixed label `X`
and compatible family `𝒳` let `R_X = {r ∈ 𝒳 : (I_{r} ∆ φ) ∩ N_X ≠ ∅}`.  Then `D_X(V) = 0` unless `V ⊆ R_X`, the
components of `R_X` have disjoint changes each meeting the carrier, so `|R_X| ≤ |N_X| ≤ C_0 m_X`, and
`∑_{∅ ≠ V ⊆ 𝒳} |D_X(V)| ≤ 3^{|R_X|} - 1 ≤ 3^{C_0 m_X}` (zero if `R_X = ∅`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The contact indicator of a label is Boolean. -/
theorem interfaceCompContact_bool (x : InterfaceContactLabelOf U hn M) (T : Finset (InterfaceGasComp M)) :
    interfaceCompContact U hn M x T = 0 ∨ interfaceCompContact U hn M x T = 1 := by
  unfold interfaceCompContact
  split_ifs <;> simp

/-- Adjoining a component that changes no plane of the carrier of `X` does not change the contact indicator
of `X` (the subset-pairing of the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]). -/
theorem interfaceCompContact_insert_of_disjoint (x : InterfaceContactLabelOf U hn M)
    (a : InterfaceGasComp M) (T : Finset (InterfaceGasComp M))
    (ha : Disjoint (interfaceCompChange U hn M a)
      (U.family.carrier (interfacePhysicalContactWorld U hn M.1) x)) :
    interfaceCompContact U hn M x (insert a T) = interfaceCompContact U hn M x T := by
  unfold interfaceCompContact
  have key : ∀ p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x,
      (p ∈ interfaceCompToggled U hn M (insert a T) ↔ p ∈ interfaceCompToggled U hn M T) := by
    intro p hp
    have hpa : p ∉ interfaceCompChange U hn M a := fun h => Finset.disjoint_left.mp ha h hp
    unfold interfaceCompToggled
    simp only [Finset.mem_symmDiff, Finset.biUnion_insert, Finset.mem_union, hpa, false_or]
  have hiff : (∃ p ∈ interfaceCompToggled U hn M (insert a T),
      p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x) ↔
      (∃ p ∈ interfaceCompToggled U hn M T,
      p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x) := by
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨p, (key p hc).mp hp, hc⟩
    · rintro ⟨p, hp, hc⟩
      exact ⟨p, (key p hc).mpr hp, hc⟩
  simp only [hiff]

/-- **The localized Mobius budget** (§3.3.8 [`sec:interface-perturbed-absolute-history`]): for a compatible family `𝒳` and a label `X`,
`∑_{∅ ≠ V ⊆ 𝒳} |D_X(V)| ≤ 3^{C_0 m_X}` if the carrier of `X` meets a plane changed by a component of `𝒳`, and
the sum vanishes otherwise. -/
theorem interfaceCompMobius_absSum_le (𝒳 : Finset (InterfaceGasComp M))
    (h : InterfaceGasCompatible M 𝒳) (x : InterfaceContactLabelOf U hn M) :
    (∑ V ∈ 𝒳.powerset.erase ∅, Int.natAbs (interfaceCompMobius U hn M x V)) ≤
      if ∃ B ∈ 𝒳, ¬ Disjoint (interfaceCompChange U hn M B)
          (U.family.carrier (interfacePhysicalContactWorld U hn M.1) x)
        then 3 ^ (C₀ * interfaceContactLabelMass U hn M x) else 0 := by
  classical
  set carrier := U.family.carrier (interfacePhysicalContactWorld U hn M.1) x with hcar
  let R : Finset (InterfaceGasComp M) :=
    𝒳.filter fun B => ¬ Disjoint (interfaceCompChange U hn M B) carrier
  have hRX : R ⊆ 𝒳 := Finset.filter_subset _ _
  have hinv : ∀ a ∈ 𝒳, a ∉ R → ∀ T ⊆ 𝒳.erase a,
      interfaceCompContact U hn M x (insert a T) = interfaceCompContact U hn M x T := by
    intro a ha haR T _
    apply interfaceCompContact_insert_of_disjoint
    by_contra hnd
    exact haR (Finset.mem_filter.mpr ⟨ha, hnd⟩)
  have hsum := interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_irrelevantOutside R 𝒳
    (interfaceCompContact U hn M x) hRX (interfaceCompContact_bool U hn M x) hinv
  have hcard : R.card ≤ C₀ * interfaceContactLabelMass U hn M x := by
    have hne : Nonempty (U.family.Plaquette (interfacePhysicalContactWorld U hn M.1)) := by
      obtain ⟨p, _⟩ := U.family.carrier_nonempty (interfacePhysicalContactWorld U hn M.1) x
      exact ⟨p⟩
    have h1 := interfacePerturbedContactingComponents_card_le_contactCarrier R
      (interfaceCompChange U hn M) carrier
      (fun i hi j hj hij => interfaceCompChange_disjoint U hn M 𝒳 h i (hRX hi) j (hRX hj) hij)
      (fun i hi => by
        have := (Finset.mem_filter.mp hi).2
        rw [Finset.not_disjoint_iff_nonempty_inter] at this
        exact this)
    exact h1.trans (U.family.carrier_size_le _ x)
  by_cases hex : ∃ B ∈ 𝒳, ¬ Disjoint (interfaceCompChange U hn M B) carrier
  · rw [if_pos hex]
    refine hsum.trans ?_
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) hcard)
  · rw [if_neg hex]
    have hR : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro B hB
      exact hex ⟨B, (Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2⟩
    calc _ ≤ 3 ^ R.card - 1 := hsum
      _ = 0 := by rw [hR]; simp

end

end TiltedIsing.Impl.Interface

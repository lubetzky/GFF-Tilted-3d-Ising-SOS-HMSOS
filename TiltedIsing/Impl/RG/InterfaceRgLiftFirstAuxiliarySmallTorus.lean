-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFatEnvelopeSupport
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleMarkedInsertion
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSmallTorus
import TiltedIsing.Impl.Lozenge.TorusCardinality

/-! # Vanishing fat and marked envelopes below the witness size cutoff -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem periodicTile_finset_card_le {n a b : ℕ+}
    (W : Finset (PeriodicTile n a b)) :
    (W.card : ℝ) ≤ Nat.card (PeriodicTile n a b) := by
  letI : Fintype (DiagonalTorus n a b) := Fintype.ofFinite _
  have h : W.card ≤ Nat.card (PeriodicTile n a b) := by
    simpa only [Nat.card_eq_fintype_card] using Finset.card_le_univ W
  exact_mod_cast h

/-- Below the doubled witness cutoff in total torus tile capacity, the
actual lift-first fat envelope vanishes for every exact window. -/
theorem auxiliaryLiftFirstFatEnvelope_eq_zero_of_smallTorus {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (t β : ℝ) (hβ : 1 < β) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (hsmall : (Nat.card (PeriodicTile (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁
      (U.sectorEquiv s).Θ₂) : ℝ) ≤ interfaceHistoryBudget β)
    (P : Finset (U.family.Plaquette (some s))) :
    auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR P = 0 := by
  by_contra h
  have hsize := (auxiliaryLiftFirstFatEnvelope_sixClass U s hS t β hβ L hL R hR P h).1
  exact hsize.not_ge ((periodicTile_finset_card_le _).trans hsmall)

/-- A diagonal torus with fewer tile codes than the doubled witness
cutoff has an empty actual marked family. -/
theorem interfaceRgMarkedFamily_eq_empty_of_smallTorus {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n a b : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (hsmall : (Nat.card (PeriodicTile n a b) : ℝ) < interfaceHistoryBudget β) :
    interfaceRgMarkedFamily U β T hL = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  have hsize := interfaceRgMarkedFamily_size U β T hL hP
  have hcard := periodicTile_finset_card_le (hmsosRgPattern T n a b hL P.val)
  rw [hmsosRgPattern_card] at hcard
  exact hsmall.not_ge (hsize.trans hcard)

/-- At large inverse temperature, every diagonal torus in the fixed compact
slope range either fits the witness radius or has an empty marked family. -/
theorem interfaceRgMarkedFamily_radius_or_empty {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∀ n a b : ℕ+,
      ((a : ℝ) / n, (b : ℝ) / n) ∈ K →
      ∀ (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n a b),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b ∨
          interfaceRgMarkedFamily U β T hL = ∅ := by
  filter_upwards [interfaceRgWitnessScaleOrSmall_eventually K hK] with β hβ
  intro n a b hs T hL
  rcases hβ n a b hs with hr | hsmall
  · exact Or.inl hr
  · exact Or.inr (interfaceRgMarkedFamily_eq_empty_of_smallTorus U β T hL hsmall)

end
end TiltedIsing.Impl.RG
